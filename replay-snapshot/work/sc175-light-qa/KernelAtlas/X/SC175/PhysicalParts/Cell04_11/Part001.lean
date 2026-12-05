import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_11.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.l suffix1609 = some suffix1626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.l ([0, 17, 17, 17, 17, 4093779563071317130, 17, 17, 4201865782597690562, 17, 17, 17, 17, 3697462997717346010, 3823563594177759050, 3859592408493942530, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1626
  | decide +kernel

theorem ok_root_8_7_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.l suffix1627 = some suffix1645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.l ([0, 915, 915, 915, 915, 915, 17, 915, 915, 915, 17, 915, 17, 915, 915, 17, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1645
  | decide +kernel

theorem ok_root_8_7_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.r suffix1645 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_8_7_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.l suffix1673 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_8_7_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.r suffix1674 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_8_7_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.l suffix1680 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.l ([4210872733209560370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_8_7_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.r suffix1681 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 9, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_8_7_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.l suffix1714 = some suffix1715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1715
  | decide +kernel

theorem ok_root_8_7_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.r suffix1715 = some suffix1735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 17, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1735
  | decide +kernel

theorem ok_root_8_7_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.l suffix1735 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.l ([0, 17, 915, 915, 17, 915, 17, 915, 4607304312222654918, 915, 915, 4607400803301614102, 915, 17, 915, 17, 915, 915, 17, 915, 17, 915, 4318959814435873734, 855, 17, 915, 855, 855, 17, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_8_7_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.r suffix1765 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 855, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_8_7_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.l suffix1798 = some suffix1799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1799
  | decide +kernel

theorem ok_root_8_7_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.r suffix1799 = some suffix1821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1821
  | decide +kernel

theorem ok_root_8_7_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.l suffix1821 = some suffix1854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.l ([0, 4607339016396505902, 511, 17, 915, 511, 511, 17, 511, 511, 511, 17, 511, 511, 511, 511, 511, 4472081657277891770, 915, 17, 915, 4580167885373293770, 511, 17, 4481088805114479898, 4589175307501298606, 511, 17, 915, 511, 511, 4409031373929129170, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1854
  | decide +kernel

theorem ok_root_8_7_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.r suffix1854 = some suffix1887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 915, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 915, 915, 915, 915, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1887
  | decide +kernel

theorem ok_root_8_7_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.l suffix1887 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.l ([3967678799148885370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_8_7_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.r suffix1888 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 511, 511, 915, 915, 511, 511, 915, 915, 511, 511, 511, 511, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 511, 915, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_8_7_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.l suffix1921 = some suffix1922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.l ([3422743356521875466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1922
  | decide +kernel

theorem ok_root_8_7_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.r suffix1922 = some suffix1932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.l T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 2270771684099234990, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1932
  | decide +kernel

theorem ok_root_8_7_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.l suffix1932 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_8_7_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.r suffix1933 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.l T4_7.r.r T5_8.r.r ([549446983067892510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_8_7_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.l suffix1934 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.l ([3688455485780523090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_8_7_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.r suffix1935 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.l T5_8.r.r ([0, 9, 915, 915, 915, 9, 9, 17, 915, 915, 915, 915, 915, 3905260685319378946, 915, 915, 915, 2667193558015941522, 915, 2531751892757781678, 915, 9, 9, 2811141783356971962, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_8_7_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.l suffix1960 = some suffix1961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1961
  | decide +kernel

theorem ok_root_8_7_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.r suffix1961 = some suffix1973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.l.r T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 17, 915, 17, 915, 17, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix1973
  | decide +kernel

theorem ok_root_8_7_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.l suffix1973 = some suffix1999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.l ([0, 17, 855, 17, 855, 855, 17, 915, 855, 855, 3404729939619096410, 855, 855, 17, 855, 855, 855, 855, 17, 17, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1999
  | decide +kernel

theorem ok_root_8_7_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.r suffix1999 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.l T5_8.r.r ([0, 915, 915, 915, 915, 855, 915, 915, 915, 855, 855, 915, 915, 855, 855, 855, 915, 855, 915, 855, 855, 915, 915, 855, 855, 855, 915, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_8_7_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.l suffix2030 = some suffix2031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.l ([3080470363467704474] ++ tail) = some tail from by
      intro tail
      rfl) suffix2031
  | decide +kernel

theorem ok_root_8_7_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.r suffix2031 = some suffix2042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.l T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix2042
  | decide +kernel

theorem ok_root_8_7_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.l suffix2042 = some suffix2075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.l ([0, 4165837045850228386, 855, 17, 3904628507746011026, 4282930464610440866, 4436052646168229482, 17, 4093779434770569074, 855, 855, 3985693360833103538, 855, 855, 855, 4120801143805961882, 4165837105837287018, 855, 855, 17, 3404729236928821850, 3976685861806209162, 855, 17, 3643419729814845962, 855, 855, 855, 855, 855, 855, 3796542159630235770, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2075
  | decide +kernel

theorem ok_root_8_7_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.r suffix2075 = some suffix2108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.l T5_8.r.r ([0, 855, 915, 915, 915, 915, 915, 915, 915, 855, 855, 855, 855, 511, 511, 511, 511, 855, 855, 915, 915, 855, 855, 2882918151467572178, 915, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix2108
  | decide +kernel

theorem ok_root_8_7_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.l suffix2108 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.l ([3440757930517145698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_8_7_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.r suffix2109 = some suffix2142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.l.r T4_7.r.r T5_8.r.r ([0, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 915, 511, 915, 915, 915, 915, 17, 915, 2765394209245502750, 915, 17, 915, 915, 915, 915, 915, 915, 915, 2540038983489715510, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix2142
  | decide +kernel

theorem ok_root_8_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.r suffix1626 = some suffix2142 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.l T4_7.r T5_8.r suffix1627 = some suffix2142
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
            · exact ok_root_8_7_8_b19_b0
            · exact ok_root_8_7_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1674)
            · exact ok_root_8_7_8_b19_b2
            · exact ok_root_8_7_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
            · exact ok_root_8_7_8_b19_b4
            · exact ok_root_8_7_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
            · exact ok_root_8_7_8_b19_b6
            · exact ok_root_8_7_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_8_7_8_b19_b8
            · exact ok_root_8_7_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_7_8_b19_b10
            · exact ok_root_8_7_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_8_7_8_b19_b12
            · exact ok_root_8_7_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_8_7_8_b19_b14
            · exact ok_root_8_7_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_8_7_8_b19_b16
            · exact ok_root_8_7_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_7_8_b19_b18
            · exact ok_root_8_7_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_8_7_8_b19_b20
            · exact ok_root_8_7_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_8_7_8_b19_b22
            · exact ok_root_8_7_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_8_7_8_b19_b24
            · exact ok_root_8_7_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_8_7_8_b19_b26
            · exact ok_root_8_7_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_8_7_8_b19_b28
            · exact ok_root_8_7_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_8_7_8_b19_b30
            · exact ok_root_8_7_8_b19_b31

theorem ok_root_8_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_8.l suffix2142 = some suffix2158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_8.l ([0, 9, 4129808077254862474, 4463074149443474810, 4580167859855156198, 4607707834662355638, 4300944837258347794, 4607294821790729126, 4607452902541280354, 9, 4120800852674164706, 4201865783146174058, 4535193308011820394, 4030729057167406858, 4246901642123474546, 4436052620649674530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2158
  | decide +kernel

theorem ok_root_8_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_8.r suffix2158 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_7.l T5_8.r ([0, 9, 9, 4580598044408329298, 3906231429533844586, 9, 9, 4554406998830522742, 3933947282992275918, 4607892243470598734, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 9, 9, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 9, 4608120572731392838, 4113792338362942238, 9, 3923152093145323514, 9, 3815817158157079954, 9, 0, 9, 9, 4607241968241137170, 9, 9, 9, 9, 4607602247244633274, 855, 4607338699268470050, 855, 9, 9, 4607444055000610170, 4562829747524670746, 9, 9, 4318959021798225970, 9, 9, 9, 855, 855, 855, 855, 9, 9, 4517117216541456266, 4031475626526545882, 0, 9, 9, 9, 9, 9, 855, 9, 511, 511, 9, 9, 511, 511, 9, 9, 9, 855, 855, 855, 855, 9, 9, 9, 9, 4058629079786911490, 3271725242196350834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_8_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.l suffix2263 = some suffix2282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.l ([0, 4111793644368897698, 17, 4201865534046459722, 17, 4075764975893128730, 4309952010693010714, 17, 4138815284948690562, 4427045438055605658, 4084772106512066266, 3886613843455613050, 17, 3886613911827449754, 3985693043697039194, 3778527589372610594, 3949664246644398098, 4102786496829388770, 3877606678321731714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2282
  | decide +kernel

theorem ok_root_8_7_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix2283 = some suffix2284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.l ([4400023668794529210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2284
  | decide +kernel

theorem ok_root_8_7_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix2284 = some suffix2311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 9, 9, 17, 1043, 9, 1043, 511, 915, 1043, 915, 9, 1043, 1043, 1043, 9, 9, 17, 9, 9, 915, 1503, 915, 9, 9, 1503, 1043] ++ tail) = some tail from by
      intro tail
      rfl) suffix2311
  | decide +kernel

theorem ok_root_8_7_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix2311 = some suffix2312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2312
  | decide +kernel

theorem ok_root_8_7_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix2312 = some suffix2338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 1043, 1043, 1043, 1043, 1043, 1043, 915, 1043, 915, 1043, 1043, 1043, 1043, 17, 1043, 1043, 1043, 1503, 915, 17, 915, 1503, 1043, 17, 1043] ++ tail) = some tail from by
      intro tail
      rfl) suffix2338
  | decide +kernel

theorem ok_root_8_7_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix2338 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.l ([4607197773262435970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_8_7_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix2339 = some suffix2340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.r ([4013878329471702650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2340
  | decide +kernel

theorem ok_root_8_7_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix2340 = some suffix2341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2341
  | decide +kernel

theorem ok_root_8_7_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix2341 = some suffix2342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.r ([4273957660308887642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2342
  | decide +kernel

theorem ok_root_8_7_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix2342 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.l ([0, 511, 511, 511, 511, 511, 511, 17, 511, 511, 511, 511, 511, 511, 511, 511, 511, 4607250884191126778, 511, 17, 511, 4607338682088576330, 511, 4481088659370432010, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_8_7_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix2375 = some suffix2408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2408
  | decide +kernel

theorem ok_root_8_7_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix2408 = some suffix2409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.l ([4147822518366389690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2409
  | decide +kernel

theorem ok_root_8_7_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix2409 = some suffix2442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.r ([0, 511, 511, 1043, 915, 511, 511, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 17, 915, 511, 511, 17, 1043, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2442
  | decide +kernel

theorem ok_root_8_7_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix2442 = some suffix2443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.l ([4607514312034059378] ++ tail) = some tail from by
      intro tail
      rfl) suffix2443
  | decide +kernel

theorem ok_root_8_7_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix2443 = some suffix2473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.r ([0, 511, 511, 511, 511, 4608217252436657134, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 9, 9, 9, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2473
  | decide +kernel

theorem ok_root_8_7_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix2473 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.l ([4318959064052794922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_8_7_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix2474 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.r ([0, 511, 511, 1043, 1043, 4607804325531342026, 1043, 17, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 17, 1043, 4472538153298933498, 1043, 4427045309717239850, 1043, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_8_7_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix2507 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.l ([3913635252760901866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_8_7_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix2508 = some suffix2527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 9, 9, 9, 9, 9, 1503, 915, 9, 9, 1503, 1503, 9, 9, 2964413420943711018, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2527
  | decide +kernel

theorem ok_root_8_7_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix2527 = some suffix2528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2528
  | decide +kernel

theorem ok_root_8_7_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix2528 = some suffix2545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 1503, 915, 17, 915, 1503, 1503, 17, 17, 17, 1974162599696145822, 17, 17, 2982340004392475522, 2298465461467094182, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2545
  | decide +kernel

theorem ok_root_8_7_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix2545 = some suffix2546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.l ([3814969185256085882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2546
  | decide +kernel

theorem ok_root_8_7_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix2546 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.l T5_8.r.r ([3180906427749243474] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_8_7_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix2547 = some suffix2548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.l ([3760513019730287186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2548
  | decide +kernel

theorem ok_root_8_7_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix2548 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.l T3_8.r.r T4_7.r.r T5_8.r.r ([3099283812283063178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_8_7_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix2549 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.l ([0, 4391016692710012610, 4607197970763708026, 4156829743704717170, 4255908806942816122, 4490095738726299386, 4517372028411688666, 4246901607620990882, 4400023789187094434, 4481088702269838802, 511, 4228887363332392610, 511, 4589174904616367610, 511, 4327966392173041338, 511, 4093779297750456482, 3859926094027168050, 3904628310659184914, 3814609034825177570, 4183877524184373466, 3815144952564816178, 4003707373830191418, 3769845434059594178, 4138815328182900706, 855, 3940657150418409578, 3886613929379854610, 4264915937637226498, 4175116272163362914, 4057750577772730490, 4093779246336506122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_8_7_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix2582 = some suffix2615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.l T5_8.r.r ([0, 4094561111192803026, 915, 1503, 915, 9, 9, 1503, 511, 511, 511, 511, 511, 511, 511, 511, 511, 3207695341231020570, 9, 3117298416883866354, 915, 9, 9, 3234567628542450306, 2451789635370621890, 855, 855, 855, 855, 3527463774141339922, 2578311868997417530, 3491026542585190898, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix2615
  | decide +kernel

theorem ok_root_8_7_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix2615 = some suffix2616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.l ([3706470021230147714] ++ tail) = some tail from by
      intro tail
      rfl) suffix2616
  | decide +kernel

theorem ok_root_8_7_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix2616 = some suffix2649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.l T4_7.r.r T5_8.r.r ([0, 1503, 915, 17, 915, 1503, 1503, 17, 1043, 511, 511, 3607391185373530370, 511, 511, 511, 511, 511, 3026892687828589546, 915, 17, 915, 3162229005902420802, 1503, 3098871177066585110, 1503, 3224585252047436778, 915, 2981391215125494878, 915, 3414078904556591850, 511, 3323664392238726114, 1503] ++ tail) = some tail from by
      intro tail
      rfl) suffix2649
  | decide +kernel

theorem ok_root_8_7_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix2649 = some suffix2650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.l ([4373002088628656098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2650
  | decide +kernel

theorem ok_root_8_7_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix2650 = some suffix2679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.l T5_8.r.r ([0, 9, 9, 4022503577284073514, 3424373074295011498, 9, 9, 511, 511, 511, 511, 9, 511, 511, 511, 9, 9, 3279774933940443722, 9, 9, 9, 3536655485191158010, 9, 3545289339900533162, 511, 9, 9, 3536479838032370074, 3010296978077653578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2679
  | decide +kernel

theorem ok_root_8_7_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix2679 = some suffix2680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.l ([3913635372542179562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2680
  | decide +kernel

theorem ok_root_8_7_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix2680 = some suffix2713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.l.r T3_8.r.r T4_7.r.r T5_8.r.r ([0, 3959084261729900834, 1503, 3832684902873045538, 1043, 3824292700346128706, 3406103941165881794, 3715934068198611482, 3252669859091192506, 511, 511, 511, 511, 511, 511, 1407, 511, 3216465449306823402, 1503, 3162158748693175186, 1503, 3225657169005255354, 2748860179373103986, 3180384013017684810, 2676539123182869518, 3481905191488330346, 511, 3432031816180046658, 1503, 3482142419804232242, 2928898499841891074, 3441320172734913250, 2847508783347801034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2713
  | decide +kernel

theorem ok_root_8_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.r suffix2282 = some suffix2713 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.l T3_8.r T4_7.r T5_8.r suffix2283 = some suffix2713
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_8_7_8_b23_b0
            · exact ok_root_8_7_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2312)
            · exact ok_root_8_7_8_b23_b2
            · exact ok_root_8_7_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_8_7_8_b23_b4
            · exact ok_root_8_7_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_8_7_8_b23_b6
            · exact ok_root_8_7_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_8_7_8_b23_b8
            · exact ok_root_8_7_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
            · exact ok_root_8_7_8_b23_b10
            · exact ok_root_8_7_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2443)
            · exact ok_root_8_7_8_b23_b12
            · exact ok_root_8_7_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_8_7_8_b23_b14
            · exact ok_root_8_7_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_8_7_8_b23_b16
            · exact ok_root_8_7_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_8_7_8_b23_b18
            · exact ok_root_8_7_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2546)
            · exact ok_root_8_7_8_b23_b20
            · exact ok_root_8_7_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_8_7_8_b23_b22
            · exact ok_root_8_7_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_8_7_8_b23_b24
            · exact ok_root_8_7_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_8_7_8_b23_b26
            · exact ok_root_8_7_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_8_7_8_b23_b28
            · exact ok_root_8_7_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
            · exact ok_root_8_7_8_b23_b30
            · exact ok_root_8_7_8_b23_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
