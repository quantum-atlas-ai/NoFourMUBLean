import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_03.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_1_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_4.l suffix3166 = some suffix3166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3166
  | decide +kernel

theorem ok_root_4_1_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_4.r suffix3166 = some suffix3169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_4.r ([0, 5, 4402323949745083054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3169
  | decide +kernel

theorem ok_root_4_1_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_4.l suffix3169 = some suffix3170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_4.l ([3870810905633626298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3170
  | decide +kernel

theorem ok_root_4_1_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_4.r suffix3170 = some suffix3242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_4.r ([0, 4465417963691840906, 4609472137512866334, 4609216320620590418, 4609137679719477846, 4609268831305651666, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 4608881622832985530, 0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 4256911381645967366, 4607901348943381118, 4310532235936219142, 4609515164902126534, 4609207121241420734, 4608297190309404790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3242
  | decide +kernel

theorem ok_root_4_1_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.l suffix3242 = some suffix3344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.l ([0, 5, 2733128080783580846, 3475799081551404582, 0, 3093969315087859702, 2472446654646386622, 1, 51, 3620371408288226990, 1083, 51, 51, 2904818293821382638, 2877796661663973342, 5, 3485544911283953510, 3818459208584535638, 51, 475, 475, 3647463185834843910, 1083, 1, 51, 2886803800881405918, 475, 3503647064565227462, 475, 5, 0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 5, 1083, 1083, 1083, 5, 1083, 1083, 3799069017411427202, 0, 1083, 1083, 51, 51, 1083, 1083, 51, 51, 5, 1083, 51, 51, 5, 1083, 51, 51, 4042799395920419918, 1083, 51, 51, 1083, 1083, 51, 51, 5, 1083, 4204981527177600070, 51, 1083, 4555426867724687874, 51, 3183276611294207350, 3372594521769516654, 5, 3745404027886639946, 2580119488825409534, 2760052015450464254, 1456568592404381694, 0, 1083, 1083, 1083, 1083, 3971062627114687774, 4088156011267890550, 4438368478981790242, 4609373134569617978, 4608695758701599282, 4492358691923696234, 4609302594152634994, 3210394412223831638, 3453755333611102094, 3529248705074961282, 3862400221610777630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3344
  | decide +kernel

theorem ok_root_4_1_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix3345 = some suffix3378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l ([0, 583, 583, 1083, 475, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 1778646588362936046, 583, 475, 475, 583, 583, 1083, 475, 583, 583, 2310273190675267502, 475, 583, 583, 583, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3378
  | decide +kernel

theorem ok_root_4_1_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix3378 = some suffix3410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 475, 583, 583, 583, 475, 583, 583, 583, 475, 583, 583, 583, 475, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3410
  | decide +kernel

theorem ok_root_4_1_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix3410 = some suffix3443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l ([0, 475, 475, 475, 475, 475, 475, 51, 51, 475, 475, 475, 475, 475, 475, 51, 27, 475, 475, 475, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3443
  | decide +kernel

theorem ok_root_4_1_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix3443 = some suffix3476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 27, 27, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3476
  | decide +kernel

theorem ok_root_4_1_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix3476 = some suffix3509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l ([0, 583, 583, 583, 583, 583, 583, 1083, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 1083, 583, 1083, 583, 1083, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3509
  | decide +kernel

theorem ok_root_4_1_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix3509 = some suffix3542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3542
  | decide +kernel

theorem ok_root_4_1_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix3542 = some suffix3575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l ([0, 1083, 475, 51, 51, 1083, 583, 51, 51, 1083, 475, 51, 27, 1083, 583, 51, 27, 475, 475, 51, 51, 1083, 1083, 51, 51, 475, 475, 51, 51, 1083, 475, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix3575
  | decide +kernel

theorem ok_root_4_1_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix3575 = some suffix3608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r ([0, 475, 583, 475, 475, 583, 583, 51, 583, 475, 475, 27, 27, 583, 583, 27, 27, 475, 475, 475, 475, 475, 583, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3608
  | decide +kernel

theorem ok_root_4_1_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix3608 = some suffix3629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 2778699972173422590, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3629
  | decide +kernel

theorem ok_root_4_1_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix3629 = some suffix3656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3656
  | decide +kernel

theorem ok_root_4_1_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix3656 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l ([0, 2778717624405131254, 475, 475, 475, 3382182047664578550, 475, 475, 27, 3157010913786363902, 583, 3120990878458839022, 2688628095414124526, 3620538490967563974, 583, 3656681499647811366, 27, 475, 475, 475, 475, 475, 475, 475, 475, 3166017992824020990, 2697626425636872190, 3139005148186468334, 475, 3665644658425339670, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_4_1_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix3689 = some suffix3722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r ([0, 475, 583, 475, 475, 475, 475, 27, 27, 583, 583, 475, 583, 583, 583, 27, 27, 475, 475, 475, 475, 475, 475, 475, 475, 475, 583, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3722
  | decide +kernel

theorem ok_root_4_1_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix3722 = some suffix3748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3748
  | decide +kernel

theorem ok_root_4_1_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix3748 = some suffix3780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3780
  | decide +kernel

theorem ok_root_4_1_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix3780 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l ([0, 583, 583, 3908232383362506014, 27, 1083, 583, 51, 27, 5, 583, 4043217141233622142, 27, 5, 583, 4456752424706644418, 27, 3854180331712159022, 475, 475, 475, 1083, 583, 1083, 475, 4016186687322332302, 583, 4097295306436123854, 475, 5, 583, 4510786609477589514, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_4_1_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix3813 = some suffix3846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 475, 475, 475, 475, 475, 475, 475, 27, 475, 475, 475, 27, 583, 583, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix3846
  | decide +kernel

theorem ok_root_4_1_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix3846 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l ([0, 1787697639233842926, 475, 1760869469649924094, 583, 1083, 475, 2274288279632183238, 475, 2616517677942308862, 583, 2670578371142393854, 475, 1778874865966804990, 864319467761381030, 2598511886589386750, 1625699865194737606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_4_1_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix3863 = some suffix3880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r ([0, 475, 583, 475, 583, 583, 475, 583, 583, 583, 475, 475, 21, 21, 583, 475, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3880
  | decide +kernel

theorem ok_root_4_1_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix3880 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_4_1_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix3908 = some suffix3940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix3940
  | decide +kernel

theorem ok_root_4_1_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix3940 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l ([0, 1083, 583, 1083, 583, 1083, 583, 1083, 1083, 764166808478424530, 583, 1083, 583, 5, 583, 1083, 583, 21, 727069307200946174, 6717967904497626, 6736067500338410, 573459063846129662, 1083, 7641261779906050, 3390652411335941934, 56780433530544126, 2461289132484205194, 4123125335698971242, 294961500433788418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_4_1_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix3969 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 475, 583, 583, 583, 583, 583, 21, 21, 583, 21, 1083, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_4_1_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix3999 = some suffix4032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l ([0, 475, 475, 475, 475, 1083, 475, 51, 475, 475, 475, 475, 475, 1083, 475, 475, 475, 1127577322209300478, 475, 475, 475, 1083, 1083, 1083, 475, 475, 475, 475, 475, 1303041619242971134, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4032
  | decide +kernel

theorem ok_root_4_1_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix4032 = some suffix4065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4065
  | decide +kernel

theorem ok_root_4_1_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix4065 = some suffix4066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l ([2409281752637087742] ++ tail) = some tail from by
      intro tail
      rfl) suffix4066
  | decide +kernel

theorem ok_root_4_1_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix4066 = some suffix4083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 475, 583, 583, 583, 583, 583, 1634425847171075790, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix4083
  | decide +kernel

theorem ok_root_4_1_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix4083 = some suffix4107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 3701743618038439782, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4107
  | decide +kernel

theorem ok_root_4_1_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix4107 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_4_1_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix4140 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l ([0, 583, 583, 3809153062879108438, 583, 5, 583, 5, 583, 583, 5, 583, 583, 5, 583, 583, 3827220014650367422, 583, 583, 4321556234688797298, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_4_1_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix4163 = some suffix4196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r ([0, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix4196
  | decide +kernel

theorem ok_root_4_1_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix4196 = some suffix4229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l ([0, 475, 475, 475, 475, 4411593111533263418, 475, 475, 475, 4061257661851639006, 475, 475, 475, 5, 583, 4573819188820318810, 475, 3926325414342958590, 475, 475, 475, 4465600873715735186, 475, 475, 475, 4115335827045752102, 475, 475, 475, 4510812731569347210, 583, 4609821400084019866, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4229
  | decide +kernel

theorem ok_root_4_1_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix4229 = some suffix4262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4262
  | decide +kernel

theorem ok_root_4_1_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.r suffix3344 = some suffix4262 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.r suffix3345 = some suffix4262
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_4_1_4_b17_b0
            · exact ok_root_4_1_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
            · exact ok_root_4_1_4_b17_b2
            · exact ok_root_4_1_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_4_1_4_b17_b4
            · exact ok_root_4_1_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
            · exact ok_root_4_1_4_b17_b6
            · exact ok_root_4_1_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
            · exact ok_root_4_1_4_b17_b8
            · exact ok_root_4_1_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
            · exact ok_root_4_1_4_b17_b10
            · exact ok_root_4_1_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
            · exact ok_root_4_1_4_b17_b12
            · exact ok_root_4_1_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_4_1_4_b17_b14
            · exact ok_root_4_1_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
            · exact ok_root_4_1_4_b17_b16
            · exact ok_root_4_1_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_4_1_4_b17_b18
            · exact ok_root_4_1_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_4_1_4_b17_b20
            · exact ok_root_4_1_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
            · exact ok_root_4_1_4_b17_b22
            · exact ok_root_4_1_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
            · exact ok_root_4_1_4_b17_b24
            · exact ok_root_4_1_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
            · exact ok_root_4_1_4_b17_b26
            · exact ok_root_4_1_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_4_1_4_b17_b28
            · exact ok_root_4_1_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_4_1_4_b17_b30
            · exact ok_root_4_1_4_b17_b31

theorem ok_root_4_1_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_1.r T5_4.l suffix4262 = some suffix4333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_1.r T5_4.l ([0, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 51, 51, 3183117606384041982, 4294094986649017446, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 3674554980355809278, 3737376384587653118, 4186589128814500870, 4609566252736978110, 2930898169427247102, 4104415341424508494, 4022791996154572094, 3462454480665616142, 4195340554655227038, 4050803154089868290] ++ tail) = some tail from by
      intro tail
      rfl) suffix4333
  | decide +kernel

theorem ok_root_4_1_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix4334 = some suffix4367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 51, 51, 51, 27, 51, 27, 51, 475, 51, 51, 51, 51, 51, 51, 475, 475, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4367
  | decide +kernel

theorem ok_root_4_1_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix4367 = some suffix4400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r ([0, 475, 475, 475, 475, 51, 475, 51, 475, 475, 475, 475, 475, 27, 27, 27, 27, 475, 475, 475, 475, 51, 475, 51, 475, 475, 475, 475, 475, 475, 475, 51, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4400
  | decide +kernel

theorem ok_root_4_1_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix4400 = some suffix4429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4429
  | decide +kernel

theorem ok_root_4_1_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix4429 = some suffix4462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r ([0, 51, 1152084028940381350, 1489959244871601390, 9, 51, 51, 51, 51, 475, 475, 1724234171676511582, 903, 27, 27, 51, 51, 475, 475, 1444958372840467726, 1165612342699158694, 51, 51, 51, 51, 475, 475, 475, 475, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4462
  | decide +kernel

theorem ok_root_4_1_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix4462 = some suffix4495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 27, 51, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4495
  | decide +kernel

theorem ok_root_4_1_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix4495 = some suffix4528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 475, 51, 51, 51, 51, 51, 51, 51, 475, 51, 27, 51, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix4528
  | decide +kernel

theorem ok_root_4_1_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix4528 = some suffix4561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 51, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4561
  | decide +kernel

theorem ok_root_4_1_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix4561 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r ([0, 51, 51, 51, 51, 51, 27, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_4_1_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix4594 = some suffix4627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l ([0, 475, 475, 2733681507780362182, 475, 51, 27, 51, 27, 3093969237719891934, 475, 3075954804808835030, 2652546483182534550, 3710856473228615582, 27, 3746973085031522302, 27, 475, 475, 475, 475, 51, 475, 51, 51, 475, 475, 3111983447292886998, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4627
  | decide +kernel

theorem ok_root_4_1_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix4627 = some suffix4660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 475, 475, 475, 475, 475, 475, 51, 27, 475, 475, 475, 475, 475, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix4660
  | decide +kernel

theorem ok_root_4_1_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix4660 = some suffix4689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l ([0, 51, 2301037353131921070, 2733584707807661942, 2328023732164382350, 51, 27, 51, 51, 3066947553972641742, 2652511273040740198, 2661483262153682750, 51, 27, 51, 51, 2778717306536009670, 475, 2355124331557031638, 51, 51, 51, 51, 475, 2733637381286588318, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4689
  | decide +kernel

theorem ok_root_4_1_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix4689 = some suffix4722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r ([0, 475, 475, 903, 903, 27, 27, 27, 27, 903, 27, 903, 903, 27, 27, 27, 27, 475, 475, 475, 475, 51, 475, 51, 51, 475, 475, 2319051648562253494, 475, 475, 27, 51, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4722
  | decide +kernel

theorem ok_root_4_1_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix4722 = some suffix4755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 51, 51, 51, 51, 51, 51, 27, 475, 475, 51, 27, 51, 27, 51, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix4755
  | decide +kernel

theorem ok_root_4_1_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix4755 = some suffix4788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix4788
  | decide +kernel

theorem ok_root_4_1_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix4788 = some suffix4821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l ([0, 51, 27, 51, 27, 51, 27, 51, 27, 51, 27, 51, 27, 27, 27, 51, 27, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 27, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4821
  | decide +kernel

theorem ok_root_4_1_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix4821 = some suffix4854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix4854
  | decide +kernel

theorem ok_root_4_1_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix4854 = some suffix4874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l ([0, 475, 475, 51, 51, 51, 51, 475, 475, 475, 51, 475, 51, 51, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4874
  | decide +kernel

theorem ok_root_4_1_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix4874 = some suffix4907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4907
  | decide +kernel

theorem ok_root_4_1_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix4907 = some suffix4917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l ([0, 475, 51, 51, 51, 475, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4917
  | decide +kernel

theorem ok_root_4_1_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix4917 = some suffix4940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r ([0, 475, 475, 51, 475, 51, 475, 475, 475, 475, 475, 51, 475, 51, 51, 475, 475, 475, 475, 475, 475, 51, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix4940
  | decide +kernel

theorem ok_root_4_1_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix4940 = some suffix4973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 475, 51, 51, 51, 51, 51, 51, 475, 475, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix4973
  | decide +kernel

theorem ok_root_4_1_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix4973 = some suffix5006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r ([0, 51, 475, 51, 51, 51, 475, 51, 51, 51, 475, 51, 51, 51, 475, 51, 51, 475, 475, 51, 475, 475, 475, 51, 51, 475, 475, 51, 475, 475, 475, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix5006
  | decide +kernel

theorem ok_root_4_1_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix5006 = some suffix5030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix5030
  | decide +kernel

theorem ok_root_4_1_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix5030 = some suffix5063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r ([0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix5063
  | decide +kernel

theorem ok_root_4_1_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix5063 = some suffix5087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l ([0, 475, 475, 475, 475, 475, 475, 51, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix5087
  | decide +kernel

theorem ok_root_4_1_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix5087 = some suffix5120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix5120
  | decide +kernel

theorem ok_root_4_1_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix5120 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l ([2931144158969393150] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
