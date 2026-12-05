import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_10.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.l T4_8.l T5_1.r suffix6252 = some suffix6261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.l T4_8.l T5_1.r ([0, 1, 0, 507, 523, 523, 507, 963, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix6261
  | decide +kernel

theorem ok_root_7_8_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_1.l suffix6261 = some suffix6410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_1.l ([0, 1396915323691814918, 5730155749847374, 654574292112191494, 5985026990118018, 6082256266834710, 6169831383822886, 2144292611851763878, 2495890222213398534, 1225180584149856462, 1639828546361774086, 0, 523, 507, 523, 523, 507, 507, 523, 507, 523, 523, 735, 523, 523, 507, 735, 523, 523, 523, 523, 523, 523, 507, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 0, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 507, 507, 507, 507, 523, 523, 523, 523, 507, 507, 507, 507, 523, 523, 523, 523, 507, 507, 523, 507, 0, 735, 500119297327026182, 21, 212126432514535718, 735, 735, 735, 21, 735, 735, 735, 735, 735, 523, 523, 517922460880785590, 553951386740396046, 523, 523, 5365254712062854, 5391771764658982, 735, 523, 21, 346944236567883782, 523, 523, 735, 735, 0, 716450348868063238, 923756600386777094, 507, 507, 5783145978541030, 5792045108859782, 608495942105821190, 735, 507, 21, 523, 523, 725255263853809670, 13, 523, 507, 523, 523, 523, 523, 572282478756950022, 523, 523, 523, 523, 1856396659033464918, 0, 735, 735, 735, 735, 735, 523, 523, 735, 523, 523, 523, 523, 523, 575774656377282662, 5985087484228658, 78148887343268422] ++ tail) = some tail from by
      intro tail
      rfl) suffix6410
  | decide +kernel

theorem ok_root_7_8_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_1.r suffix6410 = some suffix6425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_1.r ([0, 1461105584302104582, 0, 507, 507, 523, 523, 507, 507, 507, 507, 507, 507, 1059924809538625950, 2127840588120842246] ++ tail) = some tail from by
      intro tail
      rfl) suffix6425
  | decide +kernel

theorem ok_root_7_8_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.l suffix6426 = some suffix6437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.l ([0, 507, 507, 507, 507, 735, 507, 507, 507, 507, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6437
  | decide +kernel

theorem ok_root_7_8_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.r suffix6437 = some suffix6440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.r ([0, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6440
  | decide +kernel

theorem ok_root_7_8_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.l suffix6440 = some suffix6470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 507, 735, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6470
  | decide +kernel

theorem ok_root_7_8_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.r suffix6470 = some suffix6491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6491
  | decide +kernel

theorem ok_root_7_8_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.l suffix6491 = some suffix6492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6492
  | decide +kernel

theorem ok_root_7_8_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.r suffix6492 = some suffix6493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6493
  | decide +kernel

theorem ok_root_7_8_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.l suffix6493 = some suffix6507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 735, 735, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6507
  | decide +kernel

theorem ok_root_7_8_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.r suffix6507 = some suffix6515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6515
  | decide +kernel

theorem ok_root_7_8_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.l suffix6515 = some suffix6515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6515
  | decide +kernel

theorem ok_root_7_8_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.r suffix6515 = some suffix6515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6515
  | decide +kernel

theorem ok_root_7_8_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.l suffix6515 = some suffix6516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6516
  | decide +kernel

theorem ok_root_7_8_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.r suffix6516 = some suffix6517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.r ([233782557645013894] ++ tail) = some tail from by
      intro tail
      rfl) suffix6517
  | decide +kernel

theorem ok_root_7_8_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix6517 = some suffix6517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6517
  | decide +kernel

theorem ok_root_7_8_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix6517 = some suffix6517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6517
  | decide +kernel

theorem ok_root_7_8_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix6517 = some suffix6518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.l ([990789437814023646] ++ tail) = some tail from by
      intro tail
      rfl) suffix6518
  | decide +kernel

theorem ok_root_7_8_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix6518 = some suffix6518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6518
  | decide +kernel

theorem ok_root_7_8_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.l suffix6518 = some suffix6534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.l ([0, 735, 4609760205679924826, 735, 507, 735, 507, 735, 735, 735, 735, 523, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6534
  | decide +kernel

theorem ok_root_7_8_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.r suffix6534 = some suffix6543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.r ([0, 507, 507, 507, 507, 523, 4610015687065401122, 871, 4088640259686931486] ++ tail) = some tail from by
      intro tail
      rfl) suffix6543
  | decide +kernel

theorem ok_root_7_8_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.l suffix6543 = some suffix6576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 523, 507, 523, 507, 735, 507, 523, 507, 523, 523, 523, 523, 735, 735, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6576
  | decide +kernel

theorem ok_root_7_8_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.r suffix6576 = some suffix6609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6609
  | decide +kernel

theorem ok_root_7_8_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.l suffix6609 = some suffix6610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.l ([2841767444426219118] ++ tail) = some tail from by
      intro tail
      rfl) suffix6610
  | decide +kernel

theorem ok_root_7_8_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.r suffix6610 = some suffix6612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6612
  | decide +kernel

theorem ok_root_7_8_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.l suffix6612 = some suffix6640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.l ([0, 735, 507, 507, 507, 735, 735, 735, 507, 735, 735, 507, 735, 735, 735, 735, 735, 507, 735, 735, 735, 735, 735, 735, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6640
  | decide +kernel

theorem ok_root_7_8_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.r suffix6640 = some suffix6660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 735, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6660
  | decide +kernel

theorem ok_root_7_8_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.l suffix6660 = some suffix6661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.l ([3737394314263664482] ++ tail) = some tail from by
      intro tail
      rfl) suffix6661
  | decide +kernel

theorem ok_root_7_8_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.r suffix6661 = some suffix6661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6661
  | decide +kernel

theorem ok_root_7_8_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.l suffix6661 = some suffix6672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.l ([0, 735, 735, 735, 735, 735, 735, 735, 523, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6672
  | decide +kernel

theorem ok_root_7_8_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.r suffix6672 = some suffix6679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.r ([0, 507, 507, 523, 523, 523, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6679
  | decide +kernel

theorem ok_root_7_8_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix6679 = some suffix6679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6679
  | decide +kernel

theorem ok_root_7_8_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix6679 = some suffix6679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6679
  | decide +kernel

theorem ok_root_7_8_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix6679 = some suffix6682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.l ([0, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6682
  | decide +kernel

theorem ok_root_7_8_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix6682 = some suffix6683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6683
  | decide +kernel

theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.l suffix6425 = some suffix6683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.l suffix6426 = some suffix6683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6437)
            · exact ok_root_7_8_1_b28_b0
            · exact ok_root_7_8_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6470)
            · exact ok_root_7_8_1_b28_b2
            · exact ok_root_7_8_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_7_8_1_b28_b4
            · exact ok_root_7_8_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
            · exact ok_root_7_8_1_b28_b6
            · exact ok_root_7_8_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
            · exact ok_root_7_8_1_b28_b8
            · exact ok_root_7_8_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
            · exact ok_root_7_8_1_b28_b10
            · exact ok_root_7_8_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
            · exact ok_root_7_8_1_b28_b12
            · exact ok_root_7_8_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
            · exact ok_root_7_8_1_b28_b14
            · exact ok_root_7_8_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6609)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
            · exact ok_root_7_8_1_b28_b16
            · exact ok_root_7_8_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6576)
            · exact ok_root_7_8_1_b28_b18
            · exact ok_root_7_8_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6610)
            · exact ok_root_7_8_1_b28_b20
            · exact ok_root_7_8_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6640)
            · exact ok_root_7_8_1_b28_b22
            · exact ok_root_7_8_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
            · exact ok_root_7_8_1_b28_b24
            · exact ok_root_7_8_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
            · exact ok_root_7_8_1_b28_b26
            · exact ok_root_7_8_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
            · exact ok_root_7_8_1_b28_b28
            · exact ok_root_7_8_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_7_8_1_b28_b30
            · exact ok_root_7_8_1_b28_b31

theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.r suffix6683 = some suffix6718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.r ([0, 1823658778052322310, 0, 507, 3962373766389962362, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 3417932170084226666, 0, 507, 507, 507, 507, 507, 507, 507, 507, 2390881970110274538, 2859336146054289010, 2102933077524946142] ++ tail) = some tail from by
      intro tail
      rfl) suffix6718
  | decide +kernel

theorem ok_root_7_8_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l suffix6719 = some suffix6748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6748
  | decide +kernel

theorem ok_root_7_8_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r suffix6748 = some suffix6771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6771
  | decide +kernel

theorem ok_root_7_8_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l suffix6771 = some suffix6772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l ([6855521289173042] ++ tail) = some tail from by
      intro tail
      rfl) suffix6772
  | decide +kernel

theorem ok_root_7_8_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r suffix6772 = some suffix6773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r ([7102155046504474] ++ tail) = some tail from by
      intro tail
      rfl) suffix6773
  | decide +kernel

theorem ok_root_7_8_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l suffix6773 = some suffix6774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l ([8011909721336942] ++ tail) = some tail from by
      intro tail
      rfl) suffix6774
  | decide +kernel

theorem ok_root_7_8_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r suffix6774 = some suffix6775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r ([485551979874249822] ++ tail) = some tail from by
      intro tail
      rfl) suffix6775
  | decide +kernel

theorem ok_root_7_8_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l suffix6775 = some suffix6776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6776
  | decide +kernel

theorem ok_root_7_8_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r suffix6776 = some suffix6777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r ([7858394562735042] ++ tail) = some tail from by
      intro tail
      rfl) suffix6777
  | decide +kernel

theorem ok_root_7_8_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l suffix6777 = some suffix6778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l ([7128140202477498] ++ tail) = some tail from by
      intro tail
      rfl) suffix6778
  | decide +kernel

theorem ok_root_7_8_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r suffix6778 = some suffix6779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r ([7471771442349866] ++ tail) = some tail from by
      intro tail
      rfl) suffix6779
  | decide +kernel

theorem ok_root_7_8_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l suffix6779 = some suffix6780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6780
  | decide +kernel

theorem ok_root_7_8_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r suffix6780 = some suffix6781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6781
  | decide +kernel

theorem ok_root_7_8_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l suffix6781 = some suffix6782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6782
  | decide +kernel

theorem ok_root_7_8_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r suffix6782 = some suffix6783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r ([8285030608833678] ++ tail) = some tail from by
      intro tail
      rfl) suffix6783
  | decide +kernel

theorem ok_root_7_8_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l suffix6783 = some suffix6783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6783
  | decide +kernel

theorem ok_root_7_8_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r suffix6783 = some suffix6784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6784
  | decide +kernel

theorem ok_root_7_8_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l suffix6784 = some suffix6817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l ([0, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 523, 507, 523, 507, 523, 507, 523, 507, 523, 507, 523, 523, 523, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6817
  | decide +kernel

theorem ok_root_7_8_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r suffix6817 = some suffix6850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6850
  | decide +kernel

theorem ok_root_7_8_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l suffix6850 = some suffix6877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l ([0, 735, 507, 735, 735, 735, 507, 735, 735, 735, 735, 507, 523, 523, 735, 735, 735, 507, 735, 735, 735, 523, 735, 735, 735, 523, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6877
  | decide +kernel

theorem ok_root_7_8_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r suffix6877 = some suffix6910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 507, 507, 507, 507, 507, 523, 507, 507, 507, 507, 507, 507, 507, 523, 523, 507, 507, 735, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6910
  | decide +kernel

theorem ok_root_7_8_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l suffix6910 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l ([0, 507, 507, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 507, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_7_8_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r suffix6942 = some suffix6975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix6975
  | decide +kernel

theorem ok_root_7_8_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l suffix6975 = some suffix6976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l ([7866757166017614] ++ tail) = some tail from by
      intro tail
      rfl) suffix6976
  | decide +kernel

theorem ok_root_7_8_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r suffix6976 = some suffix6977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r ([233324064002157750] ++ tail) = some tail from by
      intro tail
      rfl) suffix6977
  | decide +kernel

theorem ok_root_7_8_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l suffix6977 = some suffix7001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l ([0, 735, 735, 735, 735, 735, 735, 735, 735, 523, 523, 735, 523, 735, 523, 735, 523, 735, 735, 735, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix7001
  | decide +kernel

theorem ok_root_7_8_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r suffix7001 = some suffix7022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 523, 507, 523, 507, 507, 507, 507, 507, 523, 735, 735, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix7022
  | decide +kernel

theorem ok_root_7_8_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l suffix7022 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l ([0, 735, 735, 523, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_7_8_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r suffix7029 = some suffix7044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r ([0, 735, 507, 507, 523, 523, 735, 523, 523, 507, 735, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix7044
  | decide +kernel

theorem ok_root_7_8_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l suffix7044 = some suffix7054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l ([0, 735, 735, 735, 735, 735, 735, 735, 735, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix7054
  | decide +kernel

theorem ok_root_7_8_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r suffix7054 = some suffix7067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 507, 507, 507, 507, 735, 507, 507, 735] ++ tail) = some tail from by
      intro tail
      rfl) suffix7067
  | decide +kernel

theorem ok_root_7_8_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l suffix7067 = some suffix7068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7068
  | decide +kernel

theorem ok_root_7_8_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r suffix7068 = some suffix7069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r ([8109031673900134] ++ tail) = some tail from by
      intro tail
      rfl) suffix7069
  | decide +kernel

theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.l suffix6718 = some suffix7069 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.l suffix6719 = some suffix7069
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6748)
            · exact ok_root_7_8_1_b30_b0
            · exact ok_root_7_8_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6772)
            · exact ok_root_7_8_1_b30_b2
            · exact ok_root_7_8_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6774)
            · exact ok_root_7_8_1_b30_b4
            · exact ok_root_7_8_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
            · exact ok_root_7_8_1_b30_b6
            · exact ok_root_7_8_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
            · exact ok_root_7_8_1_b30_b8
            · exact ok_root_7_8_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6780)
            · exact ok_root_7_8_1_b30_b10
            · exact ok_root_7_8_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6782)
            · exact ok_root_7_8_1_b30_b12
            · exact ok_root_7_8_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
            · exact ok_root_7_8_1_b30_b14
            · exact ok_root_7_8_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
            · exact ok_root_7_8_1_b30_b16
            · exact ok_root_7_8_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6877)
            · exact ok_root_7_8_1_b30_b18
            · exact ok_root_7_8_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
            · exact ok_root_7_8_1_b30_b20
            · exact ok_root_7_8_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
            · exact ok_root_7_8_1_b30_b22
            · exact ok_root_7_8_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7001)
            · exact ok_root_7_8_1_b30_b24
            · exact ok_root_7_8_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
            · exact ok_root_7_8_1_b30_b26
            · exact ok_root_7_8_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7054)
            · exact ok_root_7_8_1_b30_b28
            · exact ok_root_7_8_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_7_8_1_b30_b30
            · exact ok_root_7_8_1_b30_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
