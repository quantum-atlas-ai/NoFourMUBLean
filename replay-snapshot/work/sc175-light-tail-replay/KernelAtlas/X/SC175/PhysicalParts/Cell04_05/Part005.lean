import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_05.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_1.r suffix5501 = some suffix5501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5501
  | decide +kernel

theorem ok_root_2_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_1.l suffix5501 = some suffix5627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_1.l ([0, 3363054231988649238, 2769058467742567854, 2535346816288808958, 2912953753400855878, 2715464223916519422, 3898498803199925510, 3601675175969431182, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 3817205311354944718, 3889975388071305214, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 3345220153378007922, 13, 3790799440102251218, 3818458848277044718, 3727564327231728338, 3791296418376228318] ++ tail) = some tail from by
      intro tail
      rfl) suffix5627
  | decide +kernel

theorem ok_root_2_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_1.r suffix5627 = some suffix5628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_1.r ([2849878468840153086] ++ tail) = some tail from by
      intro tail
      rfl) suffix5628
  | decide +kernel

theorem ok_root_2_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_1.l suffix5628 = some suffix5629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_1.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5629
  | decide +kernel

theorem ok_root_2_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_1.r suffix5629 = some suffix5629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5629
  | decide +kernel

theorem ok_root_2_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_1.l suffix5629 = some suffix5706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_1.l ([0, 5, 1242243282327656282, 5, 3852865729711839866, 5, 0, 351, 351, 351, 351, 351, 351, 63, 63, 9, 5, 1451, 1120167121930688582, 351, 351, 63, 63, 1451, 1451, 4294974372487109274, 351, 351, 351, 351, 9, 1451, 5, 351, 351, 351, 351, 0, 351, 351, 351, 351, 5, 351, 351, 351, 351, 351, 351, 3582175841972393434, 3924360979705501906, 0, 9, 9, 4284209154538919242, 9, 351, 3986650650586915874, 351, 9, 9, 9, 5, 9, 4608933953301296794, 9, 0, 5, 351, 351, 351, 5, 351, 4186703341494999218, 5, 4222055634280912562, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5706
  | decide +kernel

theorem ok_root_2_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_1.r suffix5706 = some suffix5708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_1.r ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5708
  | decide +kernel

theorem ok_root_2_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_1.l suffix5708 = some suffix5709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_1.l ([3451570644443995278] ++ tail) = some tail from by
      intro tail
      rfl) suffix5709
  | decide +kernel

theorem ok_root_2_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_1.r suffix5709 = some suffix5709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5709
  | decide +kernel

theorem ok_root_2_5_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5710 = some suffix5711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l ([4140849454590729026] ++ tail) = some tail from by
      intro tail
      rfl) suffix5711
  | decide +kernel

theorem ok_root_2_5_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5711 = some suffix5712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r ([3654936202756234310] ++ tail) = some tail from by
      intro tail
      rfl) suffix5712
  | decide +kernel

theorem ok_root_2_5_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5712 = some suffix5745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 63, 63, 351, 351, 351, 351, 351, 351, 63, 63, 351, 351, 351, 63, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5745
  | decide +kernel

theorem ok_root_2_5_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5745 = some suffix5776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5776
  | decide +kernel

theorem ok_root_2_5_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5776 = some suffix5777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l ([4599811429577530462] ++ tail) = some tail from by
      intro tail
      rfl) suffix5777
  | decide +kernel

theorem ok_root_2_5_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5777 = some suffix5778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r ([3925002290292858198] ++ tail) = some tail from by
      intro tail
      rfl) suffix5778
  | decide +kernel

theorem ok_root_2_5_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5778 = some suffix5811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5811
  | decide +kernel

theorem ok_root_2_5_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5811 = some suffix5844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5844
  | decide +kernel

theorem ok_root_2_5_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5844 = some suffix5845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l ([4203179313194867034] ++ tail) = some tail from by
      intro tail
      rfl) suffix5845
  | decide +kernel

theorem ok_root_2_5_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5845 = some suffix5846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r ([3735412173657086610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5846
  | decide +kernel

theorem ok_root_2_5_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5846 = some suffix5877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 63, 351, 351, 351, 351, 9, 4608138293824255482, 9, 351, 4265592215068136706, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 9, 4608353746538624290, 9, 351, 4292807266749379634, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5877
  | decide +kernel

theorem ok_root_2_5_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5877 = some suffix5902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5902
  | decide +kernel

theorem ok_root_2_5_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5902 = some suffix5903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l ([4607874041498335754] ++ tail) = some tail from by
      intro tail
      rfl) suffix5903
  | decide +kernel

theorem ok_root_2_5_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5903 = some suffix5904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r ([3987296870195010386] ++ tail) = some tail from by
      intro tail
      rfl) suffix5904
  | decide +kernel

theorem ok_root_2_5_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5904 = some suffix5937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 4202313113276671282, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 4590062090744206706, 351, 351, 351, 4535904546006603138, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5937
  | decide +kernel

theorem ok_root_2_5_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5937 = some suffix5970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5970
  | decide +kernel

theorem ok_root_2_5_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5970 = some suffix5971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l ([4321512065459034746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5971
  | decide +kernel

theorem ok_root_2_5_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5971 = some suffix5971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5971
  | decide +kernel

theorem ok_root_2_5_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5971 = some suffix5972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l ([4510821347747699034] ++ tail) = some tail from by
      intro tail
      rfl) suffix5972
  | decide +kernel

theorem ok_root_2_5_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5972 = some suffix5973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r ([3835590056203000674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5973
  | decide +kernel

theorem ok_root_2_5_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5973 = some suffix5974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l ([4483465378038741746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5974
  | decide +kernel

theorem ok_root_2_5_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5974 = some suffix5974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5974
  | decide +kernel

theorem ok_root_2_5_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5974 = some suffix5975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l ([4465521348282079674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5975
  | decide +kernel

theorem ok_root_2_5_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5975 = some suffix5976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r ([4114795228496403534] ++ tail) = some tail from by
      intro tail
      rfl) suffix5976
  | decide +kernel

theorem ok_root_2_5_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5976 = some suffix5976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5976
  | decide +kernel

theorem ok_root_2_5_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5976 = some suffix5976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5976
  | decide +kernel

theorem ok_root_2_5_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5976 = some suffix5977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l ([4519002668202465050] ++ tail) = some tail from by
      intro tail
      rfl) suffix5977
  | decide +kernel

theorem ok_root_2_5_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5977 = some suffix5978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r ([3888974159438420330] ++ tail) = some tail from by
      intro tail
      rfl) suffix5978
  | decide +kernel

theorem ok_root_2_5_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5978 = some suffix5978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5978
  | decide +kernel

theorem ok_root_2_5_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5978 = some suffix5978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5978
  | decide +kernel

theorem ok_root_2_5_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5978 = some suffix5979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l ([4608722619477579650] ++ tail) = some tail from by
      intro tail
      rfl) suffix5979
  | decide +kernel

theorem ok_root_2_5_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5979 = some suffix5980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r ([4149980370030303746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5980
  | decide +kernel

theorem ok_root_2_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.l suffix5709 = some suffix5980 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.l suffix5710 = some suffix5980
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
            · exact ok_root_2_5_1_b30_b0
            · exact ok_root_2_5_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
            · exact ok_root_2_5_1_b30_b2
            · exact ok_root_2_5_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5777)
            · exact ok_root_2_5_1_b30_b4
            · exact ok_root_2_5_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
            · exact ok_root_2_5_1_b30_b6
            · exact ok_root_2_5_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_2_5_1_b30_b8
            · exact ok_root_2_5_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
            · exact ok_root_2_5_1_b30_b10
            · exact ok_root_2_5_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5903)
            · exact ok_root_2_5_1_b30_b12
            · exact ok_root_2_5_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
            · exact ok_root_2_5_1_b30_b14
            · exact ok_root_2_5_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
            · exact ok_root_2_5_1_b30_b16
            · exact ok_root_2_5_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5972)
            · exact ok_root_2_5_1_b30_b18
            · exact ok_root_2_5_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
            · exact ok_root_2_5_1_b30_b20
            · exact ok_root_2_5_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5975)
            · exact ok_root_2_5_1_b30_b22
            · exact ok_root_2_5_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
            · exact ok_root_2_5_1_b30_b24
            · exact ok_root_2_5_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
            · exact ok_root_2_5_1_b30_b26
            · exact ok_root_2_5_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
            · exact ok_root_2_5_1_b30_b28
            · exact ok_root_2_5_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_2_5_1_b30_b30
            · exact ok_root_2_5_1_b30_b31

theorem ok_root_2_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.r suffix5980 = some suffix5992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.r ([0, 2966475381126733350, 3547087391464365542, 3173675898872274854, 2903662574568521726, 3199906519445412762, 5, 3388872856849882254, 5, 5, 3628644576752835958, 3691000604827589474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5992
  | decide +kernel

theorem ok_root_2_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_5.v).add T5_1.v) T1_4 T2_5 T3_2 T4_5 T5_1 suffix4372 = some suffix5992 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_5 T5_1 suffix4373 = some suffix5992
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_2_5_1_b0
            · exact ok_root_2_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4535)
            · exact ok_root_2_5_1_b2
            · exact ok_root_2_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
            · exact ok_root_2_5_1_b4
            · exact ok_root_2_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4832)
            · exact ok_root_2_5_1_b6
            · exact ok_root_2_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4838)
            · exact ok_root_2_5_1_b8
            · exact ok_root_2_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
            · exact ok_root_2_5_1_b10
            · exact ok_root_2_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
            · exact ok_root_2_5_1_b12
            · exact ok_root_2_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5426)
            · exact ok_root_2_5_1_b14
            · exact ok_root_2_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5628)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
            · exact ok_root_2_5_1_b16
            · exact ok_root_2_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
            · exact ok_root_2_5_1_b18
            · exact ok_root_2_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
            · exact ok_root_2_5_1_b20
            · exact ok_root_2_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
            · exact ok_root_2_5_1_b22
            · exact ok_root_2_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5629)
            · exact ok_root_2_5_1_b24
            · exact ok_root_2_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
            · exact ok_root_2_5_1_b26
            · exact ok_root_2_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
            · exact ok_root_2_5_1_b28
            · exact ok_root_2_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_2_5_1_b30
            · exact ok_root_2_5_1_b31

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix5992 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([0, 2164088693038521886] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_4 : run_root_2_5 T5_4 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix5994 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix5994 = some suffix5995 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5995
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix3004 = some suffix5995 := by
  have h12 : allH [] run_root_2_5 suffix5995 = some suffix5995 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_6.v).add v.v) T1_4 T2_5 T3_2 T4_6 v

theorem ok_root_2_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_0.l suffix5996 = some suffix6005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_0.l ([0, 6212561887958450, 5781579292833186, 266080521002414854, 411808031328694982, 834759247966196534, 294644776001598286, 1190359750978105630, 1532241844979118518] ++ tail) = some tail from by
      intro tail
      rfl) suffix6005
  | decide +kernel

theorem ok_root_2_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_0.r suffix6005 = some suffix6208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_0.r ([0, 21, 21, 6432583838988258, 6925258874476946, 21, 21, 6116311507015130, 21, 5659026469221858, 0, 555, 555, 555, 555, 21, 21, 21, 21, 21, 21, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 21, 21, 7056127782639146, 0, 555, 555, 555, 555, 555, 555, 555, 555, 21, 21, 7345385718245138, 0, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 6880806760535554, 7250422325893186, 69297867096625750, 0, 21, 555, 555, 555, 21, 21, 1451, 21, 21, 21, 1451, 555, 555, 555, 555, 1451, 21, 1451, 1451, 1451, 555, 6599727411639126, 21, 0, 555, 555, 555, 555, 555, 555, 555, 555, 9, 555, 555, 1603412167493054694, 555, 788182015487750150, 555, 555, 555, 555, 555, 555, 555, 555, 555, 1451, 555, 9, 555, 2441511976597045598, 555, 1738818991548682302, 555, 0, 555, 555, 555, 555, 555, 351, 555, 555, 555, 63, 555, 63, 555, 63, 555, 63, 555, 555, 555, 555, 555, 351, 555, 63, 555, 63, 555, 63, 555, 63, 63, 63, 6283154071433990, 0, 555, 555, 555, 555, 555, 63, 555, 63, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 63, 555, 555, 555, 63, 555, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix6208
  | decide +kernel

theorem ok_root_2_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_0.l suffix6208 = some suffix6209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_0.l ([7214861125235818] ++ tail) = some tail from by
      intro tail
      rfl) suffix6209
  | decide +kernel

theorem ok_root_2_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_0.r suffix6209 = some suffix6210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_0.r ([7206236440385274] ++ tail) = some tail from by
      intro tail
      rfl) suffix6210
  | decide +kernel

theorem ok_root_2_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_6.l T5_0.l suffix6210 = some suffix6215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_6.l T5_0.l ([0, 158398165681173938, 1262205255236383670, 573568851392852854, 1847097925989560918] ++ tail) = some tail from by
      intro tail
      rfl) suffix6215
  | decide +kernel

theorem ok_root_2_6_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.l suffix6216 = some suffix6217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.l ([6115924532328482] ++ tail) = some tail from by
      intro tail
      rfl) suffix6217
  | decide +kernel

theorem ok_root_2_6_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.r suffix6217 = some suffix6218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.r ([6802130609560066] ++ tail) = some tail from by
      intro tail
      rfl) suffix6218
  | decide +kernel

theorem ok_root_2_6_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.l suffix6218 = some suffix6219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.l ([6441628813703042] ++ tail) = some tail from by
      intro tail
      rfl) suffix6219
  | decide +kernel

theorem ok_root_2_6_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.r suffix6219 = some suffix6220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6220
  | decide +kernel

theorem ok_root_2_6_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.l suffix6220 = some suffix6221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.l ([5676085605652586] ++ tail) = some tail from by
      intro tail
      rfl) suffix6221
  | decide +kernel

theorem ok_root_2_6_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.r suffix6221 = some suffix6222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.r ([6634978896370322] ++ tail) = some tail from by
      intro tail
      rfl) suffix6222
  | decide +kernel

theorem ok_root_2_6_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.l suffix6222 = some suffix6222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6222
  | decide +kernel

theorem ok_root_2_6_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.r suffix6222 = some suffix6223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.r ([6775999902832922] ++ tail) = some tail from by
      intro tail
      rfl) suffix6223
  | decide +kernel

theorem ok_root_2_6_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.l suffix6223 = some suffix6224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.l ([5003829418210794] ++ tail) = some tail from by
      intro tail
      rfl) suffix6224
  | decide +kernel

theorem ok_root_2_6_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.r suffix6224 = some suffix6257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.r ([0, 555, 555, 555, 555, 555, 555, 555, 555, 5426878558672170, 6055583865542378, 21, 555, 5189487235429610, 5914923720201946, 5642339669915002, 21, 555, 351, 555, 555, 555, 351, 555, 555, 555, 351, 555, 555, 555, 351, 555, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix6257
  | decide +kernel

theorem ok_root_2_6_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.l suffix6257 = some suffix6258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.l ([5843898626373066] ++ tail) = some tail from by
      intro tail
      rfl) suffix6258
  | decide +kernel

theorem ok_root_2_6_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.r suffix6258 = some suffix6259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.r ([6406805009004466] ++ tail) = some tail from by
      intro tail
      rfl) suffix6259
  | decide +kernel

theorem ok_root_2_6_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.l suffix6259 = some suffix6260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.l ([391820738903782994] ++ tail) = some tail from by
      intro tail
      rfl) suffix6260
  | decide +kernel

theorem ok_root_2_6_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.r suffix6260 = some suffix6282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.r ([0, 5738976232683154, 6416085753878602, 4908124062184610, 5747875304199866, 6046864998110914, 5558845262362266, 555, 555, 555, 555, 695, 695, 555, 112624993744974758, 351, 555, 555, 695, 695, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix6282
  | decide +kernel

theorem ok_root_2_6_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.l suffix6282 = some suffix6282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6282
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
