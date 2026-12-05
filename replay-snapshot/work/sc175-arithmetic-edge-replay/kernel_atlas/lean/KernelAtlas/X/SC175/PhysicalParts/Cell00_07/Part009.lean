import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_07.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix11542 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_4 ([0, 3565401297282667406, 2290488092039059322] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_5 : run_root_10_9 T5_5 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix891 = some suffix11545 := by
  have h12 : allH [] run_root_10_9 suffix11545 = some suffix11545 := rfl
  have h11 := prepend (f := run_root_10_9) ok_root_10_9_11 h12
  have h10 := prepend (f := run_root_10_9) ok_root_10_9_10 h11
  have h9 := prepend (f := run_root_10_9) ok_root_10_9_9 h10
  have h8 := prepend (f := run_root_10_9) ok_root_10_9_8 h9
  have h7 := prepend (f := run_root_10_9) ok_root_10_9_7 h8
  have h6 := prepend (f := run_root_10_9) ok_root_10_9_6 h7
  have h5 := prepend (f := run_root_10_9) ok_root_10_9_5 h6
  have h4 := prepend (f := run_root_10_9) ok_root_10_9_4 h5
  have h3 := prepend (f := run_root_10_9) ok_root_10_9_3 h4
  have h2 := prepend (f := run_root_10_9) ok_root_10_9_2 h3
  have h1 := prepend (f := run_root_10_9) ok_root_10_9_1 h2
  have h0 := prepend (f := run_root_10_9) ok_root_10_9_0 h1
  exact h0

noncomputable def run_root_10_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_10.v).add v.v) T1_0 T2_7 T3_10 T4_10 v

theorem ok_root_10_10_0 : run_root_10_10 T5_0 suffix11545 = some suffix11545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11545
  | decide +kernel

theorem ok_root_10_10_1 : run_root_10_10 T5_1 suffix11545 = some suffix11546 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11546
  | decide +kernel

theorem ok_root_10_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_2.l suffix11547 = some suffix11554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_2.l ([0, 3091439675239357346, 2001674487663898622, 1, 3199156630339189754, 1803103185928990718, 2325002240930877438] ++ tail) = some tail from by
      intro tail
      rfl) suffix11554
  | decide +kernel

theorem ok_root_10_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_2.r suffix11554 = some suffix11681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_2.r ([0, 13, 13, 2164296286695067030, 2344792115955182274, 3289633243257629426, 13, 2515058096136105982, 2569611457107143870, 2415987692281573094, 13, 3136607613269043690, 3118945058757118026, 78900961538715634, 0, 13, 13, 1661146573299435298, 1949799162377544470, 1479, 1479, 13, 13, 1479, 1479, 2146510587258260274, 13, 570303495105591998, 3119560785931240474, 1089558917238449738, 1679601215125299854, 1479, 319, 13, 13, 1479, 1479, 1768234607106550714, 1958199430760916562, 1938764461941272078, 2137389038836239162, 3415382189069736746, 0, 13, 1479, 1479, 13, 13, 13, 1479, 1479, 13, 13, 319, 319, 319, 319, 13, 13, 13, 319, 13, 319, 319, 13, 13, 13, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 3725607195429477478, 759, 759, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 319, 319, 1479, 1479, 1479, 319, 1479, 1479, 1479, 319, 1479, 1479, 1479, 319, 1479, 1479, 2262390487751749630, 2344088428454735174] ++ tail) = some tail from by
      intro tail
      rfl) suffix11681
  | decide +kernel

theorem ok_root_10_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_2.l suffix11681 = some suffix11681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11681
  | decide +kernel

theorem ok_root_10_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_2.r suffix11681 = some suffix11682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_2.r ([2092106751756659902] ++ tail) = some tail from by
      intro tail
      rfl) suffix11682
  | decide +kernel

theorem ok_root_10_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_2.l suffix11682 = some suffix11686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_2.l ([0, 637402294137843710, 312906107559014398, 1006011943499886590] ++ tail) = some tail from by
      intro tail
      rfl) suffix11686
  | decide +kernel

theorem ok_root_10_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_2.r suffix11686 = some suffix11757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_2.r ([0, 349655360049844222, 8142127260024670, 1006679794153574398, 764004040761573374, 1, 862968419699544062, 7409568485564142, 7162496072060758, 8471396520545522, 21, 7645431619210846, 21, 7453566441331706, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 759, 759, 1479, 1, 759, 1, 1479, 759, 1479, 1479, 1479, 0, 1479, 1479, 1479, 1479, 1479, 1479, 7084812938993086, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 759, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 718159216029183998, 403408353722630142, 6934909789462254, 7242713368329662, 7198410889895430] ++ tail) = some tail from by
      intro tail
      rfl) suffix11757
  | decide +kernel

theorem ok_root_10_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_2.l suffix11757 = some suffix11757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11757
  | decide +kernel

theorem ok_root_10_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_2.r suffix11757 = some suffix11758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_2.r ([394558586645688318] ++ tail) = some tail from by
      intro tail
      rfl) suffix11758
  | decide +kernel

theorem ok_root_10_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_2.l suffix11758 = some suffix11759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_2.l ([2757280988419727358] ++ tail) = some tail from by
      intro tail
      rfl) suffix11759
  | decide +kernel

theorem ok_root_10_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_2.r suffix11759 = some suffix11806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_2.r ([0, 3581936210084527158, 3415742828942101178, 1, 2875310873438916534, 2695175684864921286, 1, 3806522455048494326, 3554993777543281394, 3370363785258666786, 2694196160849580030, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 319, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 2568130182454505470, 2595586491508166654, 3959583269752945966, 2892310701544787966, 2748230350384877566] ++ tail) = some tail from by
      intro tail
      rfl) suffix11806
  | decide +kernel

theorem ok_root_10_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_2.l suffix11806 = some suffix11806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11806
  | decide +kernel

theorem ok_root_10_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_2.r suffix11806 = some suffix11807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_2.r ([2379774178038582886] ++ tail) = some tail from by
      intro tail
      rfl) suffix11807
  | decide +kernel

theorem ok_root_10_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_2.l suffix11807 = some suffix11808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_2.l ([1078332939342581758] ++ tail) = some tail from by
      intro tail
      rfl) suffix11808
  | decide +kernel

theorem ok_root_10_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_2.r suffix11808 = some suffix11845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_2.r ([0, 1, 1344397024099848190, 1, 349349038593949694, 1, 1325688369461039102, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1042356911129841662, 1, 33921632544391166, 6890860939927542, 1577828496335515646, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11845
  | decide +kernel

theorem ok_root_10_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_2.l suffix11845 = some suffix11845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11845
  | decide +kernel

theorem ok_root_10_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_2.r suffix11845 = some suffix11846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_2.r ([925535210040283134] ++ tail) = some tail from by
      intro tail
      rfl) suffix11846
  | decide +kernel

theorem ok_root_10_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_2.l suffix11846 = some suffix11849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_2.l ([0, 1550383191392407550, 2225382570444320766] ++ tail) = some tail from by
      intro tail
      rfl) suffix11849
  | decide +kernel

theorem ok_root_10_10_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_2.r suffix11849 = some suffix12054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_2.r ([0, 3235378941857569202, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 759, 759, 759, 759, 759, 759, 3509817043848551042, 759, 759, 1577774105131069438, 759, 759, 759, 759, 759, 0, 119521320319293958, 319, 759, 1463323360931488334, 319, 319, 3352815580014999530, 319, 759, 319, 1182775452048190582, 1517154531104646466, 319, 319, 759, 319, 319, 319, 41777228492401526, 319, 319, 319, 759, 319, 1785967530790570794, 3608496013284154218, 0, 319, 319, 319, 319, 3816255332640159826, 319, 319, 319, 319, 319, 319, 3995985901052737954, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 3253393340542994898, 0, 759, 759, 3842384126300191974, 759, 759, 759, 759, 759, 4147819814372302734, 759, 759, 2396651572477497342, 759, 759, 759, 759, 759, 759, 759, 3958669042473656022, 759, 759, 759, 0, 319, 319, 658757006616985202, 319, 319, 319, 24202732645601278, 319, 319, 319, 3896488894538456174, 319, 319, 319, 1479, 319, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 319, 319, 319, 319, 759, 319, 2081679695890100222, 2091394268372971070, 1014353013248095902, 320499924262674430, 0, 319, 759, 319, 319, 319, 319, 319, 759, 319, 319, 759, 319, 3931866781001366474, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 759, 759, 759, 759, 759, 759, 0, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 759, 319, 1540842494524108798] ++ tail) = some tail from by
      intro tail
      rfl) suffix12054
  | decide +kernel

theorem ok_root_10_10_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_2.l suffix12054 = some suffix12054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12054
  | decide +kernel

theorem ok_root_10_10_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_2.r suffix12054 = some suffix12055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_2.r ([1640990325498162686] ++ tail) = some tail from by
      intro tail
      rfl) suffix12055
  | decide +kernel

theorem ok_root_10_10_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_2.l suffix12055 = some suffix12056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_2.l ([59842064526000126] ++ tail) = some tail from by
      intro tail
      rfl) suffix12056
  | decide +kernel

theorem ok_root_10_10_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_2.r suffix12056 = some suffix12197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_2.r ([0, 0, 759, 759, 759, 759, 759, 759, 759, 0, 759, 21, 21, 759, 759, 21, 8003159721588914, 759, 759, 21, 21, 759, 759, 759, 319, 759, 759, 759, 759, 759, 21, 21, 21, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 0, 759, 319, 759, 1479, 759, 759, 759, 7366296933432114, 759, 319, 759, 1479, 759, 759, 759, 1479, 759, 319, 759, 319, 759, 759, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759, 393566298205351934, 6793163755761518, 6759159786618374, 7075776621616310, 21, 21, 0, 759, 759, 319, 759, 759, 759, 759, 319, 21, 5552716335341090, 0, 759, 319, 759, 319, 759, 759, 759, 759, 319, 319, 759, 319, 759, 319, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759, 319, 759, 319, 759, 319, 759, 759, 6494603424566678, 21, 6917593018276802, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix12197
  | decide +kernel

theorem ok_root_10_10_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_2.l suffix12197 = some suffix12197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12197
  | decide +kernel

theorem ok_root_10_10_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_2.r suffix12197 = some suffix12198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_2.r ([6739837601943094] ++ tail) = some tail from by
      intro tail
      rfl) suffix12198
  | decide +kernel

theorem ok_root_10_10_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_2.l suffix12198 = some suffix12198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12198
  | decide +kernel

theorem ok_root_10_10_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_2.r suffix12198 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_2.r ([0, 4183848465832189462, 0, 4247971975671765402, 319, 13, 319, 319, 4247646520070576970, 319, 4238947184214219194, 4607222134924631390, 319, 4265608141996759946, 319, 319, 319, 319, 4409459447214980018, 319, 319, 4436050499820412190, 319, 319, 3536469205907045250, 2630530554959441918, 0, 319, 319, 1479, 319, 759, 319, 1479, 319, 1479, 319, 3823561500186214262, 4147819986254643086, 1479, 319, 1479, 1479, 319, 319, 3994697882492542646, 319, 319, 319, 759, 319, 3697461127197998822, 319, 3688453782082150110, 319, 759, 319, 2594432127674470398, 319, 2486485349558824958, 1437313218193682430, 4228884651180629502, 2828618733153751038, 2675575133147828222, 4192952414136761234, 2540036891238764302, 0, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 17, 319, 759, 319, 759, 319, 319, 319, 319, 319, 319, 759, 319, 17, 319, 319, 759, 319, 319, 2296894369760432126, 17, 2729188213186293430, 2594079872546959118] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_10_10_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_2.l suffix12298 = some suffix12298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12298
  | decide +kernel

theorem ok_root_10_10_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_2.r suffix12298 = some suffix12299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_2.r ([2197946317092179966] ++ tail) = some tail from by
      intro tail
      rfl) suffix12299
  | decide +kernel

theorem ok_root_10_10_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_2.l suffix12299 = some suffix12300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_2.l ([644770185930207230] ++ tail) = some tail from by
      intro tail
      rfl) suffix12300
  | decide +kernel

theorem ok_root_10_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_2.r suffix12300 = some suffix12385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_2.r ([0, 1163154592110284798, 0, 759, 319, 1479, 1479, 759, 759, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 759, 319, 759, 319, 759, 759, 759, 759, 759, 319, 759, 1479, 759, 759, 759, 759, 1077621005974360062, 996730795288719358, 150417285629968382, 6671559758839550, 6688765582565102, 1442289932764876798, 1334255962127839230, 492602999592878078, 1, 996042478406307838, 0, 759, 319, 759, 319, 759, 319, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759, 759, 319, 759, 319, 759, 319, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759, 342851604345118718, 6020906078973862, 6451812085947902, 6486618677231110, 1324664642690420734, 1207658609942859774, 456275333005074270, 168044802511347710] ++ tail) = some tail from by
      intro tail
      rfl) suffix12385
  | decide +kernel

theorem ok_root_10_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_2.l suffix12385 = some suffix12385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12385
  | decide +kernel

theorem ok_root_10_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_2.r suffix12385 = some suffix12386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_2.r ([982841927640768510] ++ tail) = some tail from by
      intro tail
      rfl) suffix12386
  | decide +kernel

theorem ok_root_10_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_10.v).add T5_2.v) T1_0 T2_7 T3_10 T4_10 T5_2 suffix11546 = some suffix12386 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_7 T3_10 T4_10 T5_2 suffix11547 = some suffix12386
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11846)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11554)
            · exact ok_root_10_10_2_b0
            · exact ok_root_10_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
            · exact ok_root_10_10_2_b2
            · exact ok_root_10_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11686)
            · exact ok_root_10_10_2_b4
            · exact ok_root_10_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11757)
            · exact ok_root_10_10_2_b6
            · exact ok_root_10_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11759)
            · exact ok_root_10_10_2_b8
            · exact ok_root_10_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
            · exact ok_root_10_10_2_b10
            · exact ok_root_10_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11808)
            · exact ok_root_10_10_2_b12
            · exact ok_root_10_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11845)
            · exact ok_root_10_10_2_b14
            · exact ok_root_10_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11849)
            · exact ok_root_10_10_2_b16
            · exact ok_root_10_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12054)
            · exact ok_root_10_10_2_b18
            · exact ok_root_10_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12056)
            · exact ok_root_10_10_2_b20
            · exact ok_root_10_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
            · exact ok_root_10_10_2_b22
            · exact ok_root_10_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_10_10_2_b24
            · exact ok_root_10_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
            · exact ok_root_10_10_2_b26
            · exact ok_root_10_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12300)
            · exact ok_root_10_10_2_b28
            · exact ok_root_10_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12385)
            · exact ok_root_10_10_2_b30
            · exact ok_root_10_10_2_b31

theorem ok_root_10_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_3.l suffix12387 = some suffix12430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_3.l ([0, 2498160794167142554, 13, 2633004899912313450, 13, 13, 1107120256672528574, 3236056241237977106, 13, 13, 0, 1479, 13, 13, 1479, 2373014381695886030, 13, 1479, 13, 13, 13, 1479, 1479, 1479, 13, 319, 319, 319, 319, 319, 319, 1479, 2255929587653403302, 319, 319, 319, 319, 319, 319, 1479, 319, 2003297000141764818, 2443633813514029770] ++ tail) = some tail from by
      intro tail
      rfl) suffix12430
  | decide +kernel

theorem ok_root_10_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_3.r suffix12430 = some suffix12431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_3.r ([2120390826789951154] ++ tail) = some tail from by
      intro tail
      rfl) suffix12431
  | decide +kernel

theorem ok_root_10_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_3.l suffix12431 = some suffix12432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_3.l ([2362454670903045074] ++ tail) = some tail from by
      intro tail
      rfl) suffix12432
  | decide +kernel

theorem ok_root_10_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_3.r suffix12432 = some suffix12432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12432
  | decide +kernel

theorem ok_root_10_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_3.l suffix12432 = some suffix12466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_3.l ([0, 359616257860902910, 8529688822020586, 0, 1479, 432308339742127346, 1479, 1479, 1479, 1479, 1479, 170739015719328026, 1479, 178960325406628282, 1479, 1479, 279115953034482842, 1479, 315100503300478242, 1479, 8188552059844466, 7770737226267066, 1479, 319, 1479, 1479, 1479, 1479, 1479, 1479, 548944103442749938, 7865231275786118, 7568143484566638, 7488647968652550] ++ tail) = some tail from by
      intro tail
      rfl) suffix12466
  | decide +kernel

theorem ok_root_10_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_3.r suffix12466 = some suffix12466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12466
  | decide +kernel

theorem ok_root_10_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_3.l suffix12466 = some suffix12467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_3.l ([700943953071972350] ++ tail) = some tail from by
      intro tail
      rfl) suffix12467
  | decide +kernel

theorem ok_root_10_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_3.r suffix12467 = some suffix12467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12467
  | decide +kernel

theorem ok_root_10_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_3.l suffix12467 = some suffix12594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_3.l ([0, 13, 13, 2812779448747748590, 2795108098226686714, 13, 3483270435081841418, 3037379127999827966, 2965840263476956814, 2884247704435609526, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 319, 319, 13, 13, 319, 319, 13, 13, 13, 13, 3978156220421192058, 3771412850345818146, 13, 13, 3290081844563511386, 13, 13, 0, 1479, 2844572927839419622, 1479, 13, 1479, 1479, 1479, 2641968118886386250, 1479, 3326044671235075830, 3761921865588857794, 13, 1479, 2650026086470709246, 1479, 2749078426296930302, 319, 319, 1479, 319, 319, 319, 1479, 1479, 1479, 319, 3869713587445709926, 2816460614888746730, 1479, 1479, 1479, 1479, 0, 13, 2480687355885610610, 13, 3434135459803850754, 13, 2543091237264985190, 2623927332097493946, 319, 3191644767979897970, 13, 319, 2184241549848199790, 2318566565644903994, 2310016763504173958, 527, 3497493719446510358, 2924947228504997134, 13, 2074980759374552590, 1958999875618887442, 2272760910774054102, 2183581722251421634, 2596246027180764566, 2605745807963327322, 3654002600609491818, 3460822805991049770, 3460374205171542930, 13, 0, 4310345078963412990, 3932865137097211134, 1, 3797845109424348318, 1, 2550358694157791230, 1, 2586387199253311486, 4139006429719011326, 527, 4121000612747149310, 3932570468081638822, 1479, 3113945364538486782, 1479, 2406094092935794686, 3661616987977461758, 3760845339874955262, 3751855535405559806, 1, 2378831280899428350, 1, 1, 2893395873475244030, 2721652466153000958, 2722214875485351862] ++ tail) = some tail from by
      intro tail
      rfl) suffix12594
  | decide +kernel

theorem ok_root_10_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_3.r suffix12594 = some suffix12600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_3.r ([0, 13, 2714474314079004858, 3317050665769371986, 2795072914373402142, 2650711435643088318] ++ tail) = some tail from by
      intro tail
      rfl) suffix12600
  | decide +kernel

theorem ok_root_10_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_3.l suffix12600 = some suffix12601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_3.l ([2542229220266601902] ++ tail) = some tail from by
      intro tail
      rfl) suffix12601
  | decide +kernel

theorem ok_root_10_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_3.r suffix12601 = some suffix12602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_3.r ([2731565122678353206] ++ tail) = some tail from by
      intro tail
      rfl) suffix12602
  | decide +kernel

theorem ok_root_10_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_3.l suffix12602 = some suffix12694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_3.l ([0, 1164754159195832318, 1201275288894316166, 1191669757360439294, 466688795383701150, 1596519627499331582, 5, 1, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 376300946520546718, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 0, 566660396384000298, 755015958816365678, 682984534114835718, 5, 467493570060753066, 540043488012539434, 377491723045050650, 349947672058141090, 268900419453852138, 2412751508408901142, 5, 574819300360068206, 647360426492828154, 493649598020066146, 5, 403595154750970794, 5, 790638937311272958, 755172884653022902, 313434840412200430, 646894486609206278, 52225864632377054, 421705550351310070, 0, 1479, 1181714748119900158, 1479, 1, 1479, 1, 1479, 1042015482234118142, 1479, 1479, 1479, 1479, 1479, 1479, 1, 1406490289354997758, 1, 1, 1, 1299440897766727342, 1289984753911078910, 1114757742360272886, 682343084507274974, 5, 448155732286644110, 736605804815195590] ++ tail) = some tail from by
      intro tail
      rfl) suffix12694
  | decide +kernel

theorem ok_root_10_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_3.r suffix12694 = some suffix12698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_3.r ([0, 1237370675434363546, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12698
  | decide +kernel

theorem ok_root_10_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_3.l suffix12698 = some suffix12699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_3.l ([1200413108670521342] ++ tail) = some tail from by
      intro tail
      rfl) suffix12699
  | decide +kernel

theorem ok_root_10_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_3.r suffix12699 = some suffix12700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_3.r ([1524769107696689062] ++ tail) = some tail from by
      intro tail
      rfl) suffix12700
  | decide +kernel

theorem ok_root_10_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_3.l suffix12700 = some suffix12913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_3.l ([0, 3164227345987782114, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 2264910398763458966, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 3254308134577849818, 3181775551374116946, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 2129186683036452346, 319, 319, 2272497028009478706, 319, 319, 319, 319, 319, 319, 2344994427021371282, 3236249755905446946, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1949395564292562950, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 3362350545413080074, 3271601253476468642, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 1966788936426677506] ++ tail) = some tail from by
      intro tail
      rfl) suffix12913
  | decide +kernel

theorem ok_root_10_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_3.r suffix12913 = some suffix12916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_3.r ([0, 2544072002816123486, 2255675420187754502] ++ tail) = some tail from by
      intro tail
      rfl) suffix12916
  | decide +kernel

theorem ok_root_10_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_3.l suffix12916 = some suffix12917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_3.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12917
  | decide +kernel

theorem ok_root_10_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_3.r suffix12917 = some suffix12917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12917
  | decide +kernel

theorem ok_root_10_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_3.l suffix12917 = some suffix13074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_3.l ([0, 8379266351396966, 485955762624590954, 7931812060764650, 7647282783172970, 0, 319, 319, 319, 319, 7744537917372714, 8135852777649970, 7726825463929194, 8100556711319434, 319, 319, 319, 319, 1479, 319, 1479, 7779713753897322, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 17529968833598770, 319, 319, 319, 319, 233561978923128242, 44155827933681562, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 250320001202539634, 71237345474722298, 7410028592323394, 52815469769398658, 7339350619069410, 7664832186882698, 0, 21, 319, 319, 319, 759, 319, 319, 319, 759, 319, 341603672742793974, 21, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 21, 319, 319, 759, 319, 319, 319, 319, 319, 7840217898178538, 7260649646799394, 7638942199584834, 21, 7515487575947610] ++ tail) = some tail from by
      intro tail
      rfl) suffix13074
  | decide +kernel

theorem ok_root_10_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_3.r suffix13074 = some suffix13078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_3.r ([0, 792253373972976842, 683921267837358822, 107100773006972450] ++ tail) = some tail from by
      intro tail
      rfl) suffix13078
  | decide +kernel

theorem ok_root_10_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_3.l suffix13078 = some suffix13079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_3.l ([7021261512412622] ++ tail) = some tail from by
      intro tail
      rfl) suffix13079
  | decide +kernel

theorem ok_root_10_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_3.r suffix13079 = some suffix13079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13079
  | decide +kernel

theorem ok_root_10_10_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.l suffix13080 = some suffix13113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 13, 13, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix13113
  | decide +kernel

theorem ok_root_10_10_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.r suffix13113 = some suffix13139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.r ([0, 319, 319, 319, 319, 319, 13, 13, 319, 319, 319, 13, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix13139
  | decide +kernel

theorem ok_root_10_10_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.r T5_3.l.l suffix13139 = some suffix13140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.r T5_3.l.l ([3370451746499226074] ++ tail) = some tail from by
      intro tail
      rfl) suffix13140
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
