import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_10.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix78 = some suffix4904 := by
  have h12 : allH [] run_root_2_1 suffix4904 = some suffix4904 := rfl
  have h11 := prepend (f := run_root_2_1) ok_root_2_1_11 h12
  have h10 := prepend (f := run_root_2_1) ok_root_2_1_10 h11
  have h9 := prepend (f := run_root_2_1) ok_root_2_1_9 h10
  have h8 := prepend (f := run_root_2_1) ok_root_2_1_8 h9
  have h7 := prepend (f := run_root_2_1) ok_root_2_1_7 h8
  have h6 := prepend (f := run_root_2_1) ok_root_2_1_6 h7
  have h5 := prepend (f := run_root_2_1) ok_root_2_1_5 h6
  have h4 := prepend (f := run_root_2_1) ok_root_2_1_4 h5
  have h3 := prepend (f := run_root_2_1) ok_root_2_1_3 h4
  have h2 := prepend (f := run_root_2_1) ok_root_2_1_2 h3
  have h1 := prepend (f := run_root_2_1) ok_root_2_1_1 h2
  have h0 := prepend (f := run_root_2_1) ok_root_2_1_0 h1
  exact h0

noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_2.v).add v.v) T1_9 T2_10 T3_2 T4_2 v

theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_2_4 : run_root_2_2 T5_4 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_2_5 : run_root_2_2 T5_5 suffix4904 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_2_2_6 : run_root_2_2 T5_6 suffix4904 = some suffix4905 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_6 ([1089508418973511686] ++ tail) = some tail from by
      intro tail
      rfl) suffix4905
  | decide +kernel

theorem ok_root_2_2_7 : run_root_2_2 T5_7 suffix4905 = some suffix4908 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_7 ([0, 989184735550500870, 395399433358930446] ++ tail) = some tail from by
      intro tail
      rfl) suffix4908
  | decide +kernel

theorem ok_root_2_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_2.l T5_8.l suffix4909 = some suffix4910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_2.l T5_8.l ([285425663421183394] ++ tail) = some tail from by
      intro tail
      rfl) suffix4910
  | decide +kernel

theorem ok_root_2_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_2.l T5_8.r suffix4910 = some suffix4911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_2.l T5_8.r ([1964347900313311538] ++ tail) = some tail from by
      intro tail
      rfl) suffix4911
  | decide +kernel

theorem ok_root_2_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_2.r T5_8.l suffix4911 = some suffix4911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4911
  | decide +kernel

theorem ok_root_2_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_2.r T5_8.r suffix4911 = some suffix4911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4911
  | decide +kernel

theorem ok_root_2_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_2.l T5_8.l suffix4911 = some suffix4926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_2.l T5_8.l ([0, 1352472328897540102, 2018525189015875590, 1902245760355045382, 2406323162891505670, 824430263676170598, 1360798466623385606, 862124863148519798, 1505795686749171982, 1443309314700447750, 2073583971814903814, 2523627292550508550, 420033726043386846, 438655518278414862, 789540216279921102] ++ tail) = some tail from by
      intro tail
      rfl) suffix4926
  | decide +kernel

theorem ok_root_2_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_2.l T5_8.r suffix4926 = some suffix5070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_2.l T5_8.r ([0, 2928146082064753326, 3626194631212975410, 3261527121526980654, 3905497277889717070, 1909533204070789982, 2864295637894522274, 2224803062306107550, 3161533462459368366, 2784667463977096118, 3536900216389281474, 0, 347, 347, 3396678919014236478, 3797604443829101142, 699, 347, 1247, 1247, 347, 347, 2801834907820450014, 347, 347, 347, 1247, 347, 699, 347, 1247, 3987014619001504470, 699, 699, 1247, 1247, 347, 347, 699, 699, 699, 347, 699, 699, 0, 347, 347, 4167009190773744494, 347, 347, 1247, 347, 347, 347, 347, 347, 347, 347, 347, 347, 13, 347, 347, 1247, 13, 347, 347, 347, 347, 347, 347, 347, 347, 3297902604011499542, 3878831144504345318, 1239313289322690534, 1792494250113985326, 0, 347, 347, 699, 347, 347, 347, 699, 347, 347, 347, 347, 347, 347, 699, 347, 347, 347, 699, 347, 347, 347, 699, 347, 347, 347, 699, 347, 347, 347, 699, 347, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 2306298065293299806, 3152938906491437862] ++ tail) = some tail from by
      intro tail
      rfl) suffix5070
  | decide +kernel

theorem ok_root_2_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_2.r T5_8.l suffix5070 = some suffix5070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5070
  | decide +kernel

theorem ok_root_2_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_2.r T5_8.r suffix5070 = some suffix5070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.r T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5070
  | decide +kernel

theorem ok_root_2_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_2.l T5_8.l suffix5070 = some suffix5070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5070
  | decide +kernel

theorem ok_root_2_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_2.l T5_8.r suffix5070 = some suffix5071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_2.l T5_8.r ([1148424608600365674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5071
  | decide +kernel

theorem ok_root_2_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_2.r T5_8.l suffix5071 = some suffix5071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5071
  | decide +kernel

theorem ok_root_2_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_2.r T5_8.r suffix5071 = some suffix5071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5071
  | decide +kernel

theorem ok_root_2_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_2.l T5_8.l suffix5071 = some suffix5072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_2.l T5_8.l ([5505249296954634] ++ tail) = some tail from by
      intro tail
      rfl) suffix5072
  | decide +kernel

theorem ok_root_2_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_2.l T5_8.r suffix5072 = some suffix5108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_2.l T5_8.r ([0, 1233993980907369810, 17, 1378109388043449222, 2278828682181780850, 103652029917820434, 1585273815690180546, 419176884295693394, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 2242799421533312146, 4863825719113298, 1067360901611591538] ++ tail) = some tail from by
      intro tail
      rfl) suffix5108
  | decide +kernel

theorem ok_root_2_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_2.r T5_8.l suffix5108 = some suffix5108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.l T2_10.r T3_2.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5108
  | decide +kernel

theorem ok_root_2_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_2.r T5_8.r suffix5108 = some suffix5108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.l T2_10.r T3_2.r T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5108
  | decide +kernel

theorem ok_root_2_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_2.l T5_8.l suffix5108 = some suffix5109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_2.l T5_8.l ([115466552706332666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5109
  | decide +kernel

theorem ok_root_2_2_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_2.l T5_8.r suffix5109 = some suffix5110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_2.l T5_8.r ([1929845224254765458] ++ tail) = some tail from by
      intro tail
      rfl) suffix5110
  | decide +kernel

theorem ok_root_2_2_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_2.r T5_8.l suffix5110 = some suffix5110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5110
  | decide +kernel

theorem ok_root_2_2_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_2.r T5_8.r suffix5110 = some suffix5110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5110
  | decide +kernel

theorem ok_root_2_2_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_2.l T5_8.l suffix5110 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_2.l T5_8.l ([0, 583534489070728166, 1191510539298141234, 1016144159133659574, 1642213858544185758, 2334994248769433606, 114624055658673682, 5, 457152928432518274, 5, 1052619662950307514, 800582206681510978, 1408901175398364394, 232737708286408394] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_2_2_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_2.l T5_8.r suffix5124 = some suffix5253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_2.l T5_8.r ([0, 2470409121173563034, 13, 0, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 0, 699, 1247, 347, 347, 699, 347, 347, 699, 699, 699, 699, 3217584447565337006, 3528368005788927314, 771858141036934914, 2388596660183673082, 0, 699, 347, 699, 699, 699, 347, 699, 699, 699, 347, 699, 699, 699, 347, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 0, 347, 347, 699, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 699, 699, 699, 699, 483, 699, 699, 699, 699, 699, 483, 347, 699, 483, 1928790866504184286, 3144572520652633114, 13, 2552318338444126042, 13, 13, 574798555345058106, 899524204200720402, 0, 699, 699, 699, 699, 699, 699, 699, 1668636832566342818, 2731424385334216450] ++ tail) = some tail from by
      intro tail
      rfl) suffix5253
  | decide +kernel

theorem ok_root_2_2_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_2.r T5_8.l suffix5253 = some suffix5253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.l T3_2.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5253
  | decide +kernel

theorem ok_root_2_2_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_2.r T5_8.r suffix5253 = some suffix5254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.l T3_2.r T4_2.r T5_8.r ([2767330037059597834] ++ tail) = some tail from by
      intro tail
      rfl) suffix5254
  | decide +kernel

theorem ok_root_2_2_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_2.l T5_8.l suffix5254 = some suffix5254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_2.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5254
  | decide +kernel

theorem ok_root_2_2_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_2.l T5_8.r suffix5254 = some suffix5254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_2.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5254
  | decide +kernel

theorem ok_root_2_2_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_2.r T5_8.l suffix5254 = some suffix5254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.l T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5254
  | decide +kernel

theorem ok_root_2_2_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_2.r T5_8.r suffix5254 = some suffix5254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.l T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5254
  | decide +kernel

theorem ok_root_2_2_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_2.l T5_8.l suffix5254 = some suffix5256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_2.l T5_8.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5256
  | decide +kernel

theorem ok_root_2_2_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_2.l T5_8.r suffix5256 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_2.l T5_8.r ([0, 5869616764860442, 473226801833835082, 0, 699, 699, 699, 347, 699, 699, 699, 699, 699, 699, 699, 0, 347, 347, 699, 347, 347, 347, 347, 347, 699, 347, 347, 347, 699, 347, 699, 699, 699, 347, 699, 483, 699, 483, 699, 5, 1729388265435247834, 5065465491413338, 7065575062591722, 1303110972281453822, 1388569548587792218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_2_2_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_2.r T5_8.l suffix5301 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.l.v) T1_9.r T2_10.r T3_2.r T4_2.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_2_2_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_2.r T5_8.r suffix5301 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_8.r.v) T1_9.r T2_10.r T3_2.r T4_2.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_2_2_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_2.v).add T5_8.v) T1_9 T2_10 T3_2 T4_2 T5_8 suffix4908 = some suffix5301 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_2 T4_2 T5_8 suffix4909 = some suffix5301
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
            · exact ok_root_2_2_8_b0
            · exact ok_root_2_2_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
            · exact ok_root_2_2_8_b2
            · exact ok_root_2_2_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4926)
            · exact ok_root_2_2_8_b4
            · exact ok_root_2_2_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_2_2_8_b6
            · exact ok_root_2_2_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_2_2_8_b8
            · exact ok_root_2_2_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
            · exact ok_root_2_2_8_b10
            · exact ok_root_2_2_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
            · exact ok_root_2_2_8_b12
            · exact ok_root_2_2_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
            · exact ok_root_2_2_8_b14
            · exact ok_root_2_2_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
            · exact ok_root_2_2_8_b16
            · exact ok_root_2_2_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
            · exact ok_root_2_2_8_b18
            · exact ok_root_2_2_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
            · exact ok_root_2_2_8_b20
            · exact ok_root_2_2_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5253)
            · exact ok_root_2_2_8_b22
            · exact ok_root_2_2_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
            · exact ok_root_2_2_8_b24
            · exact ok_root_2_2_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
            · exact ok_root_2_2_8_b26
            · exact ok_root_2_2_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5256)
            · exact ok_root_2_2_8_b28
            · exact ok_root_2_2_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_2_2_8_b30
            · exact ok_root_2_2_8_b31

theorem ok_root_2_2_9 : run_root_2_2 T5_9 suffix5301 = some suffix5380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_9 ([0, 0, 4382895919475271146, 3823605986860172842, 4158572886608013202, 3689006801339984138, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 4445910459678345650, 3778965045973886354, 0, 17, 2684151351799515450, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3760511160346544618, 17, 0, 13, 13, 0, 347, 347, 347, 347, 347, 347, 347, 347, 483, 347, 483, 483, 3599765893034633002, 13, 0, 0, 347, 347, 347, 347, 347, 347, 347, 347, 483, 483, 483, 3734508843684260818, 3071468724120684370, 1432151358906104634, 2425337939441126438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5380
  | decide +kernel

theorem ok_root_2_2_10 : run_root_2_2 T5_10 suffix5380 = some suffix5380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5380
  | decide +kernel

theorem ok_root_2_2_11 : run_root_2_2 T5_11 suffix5380 = some suffix5380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5380
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix4904 = some suffix5380 := by
  have h12 : allH [] run_root_2_2 suffix5380 = some suffix5380 := rfl
  have h11 := prepend (f := run_root_2_2) ok_root_2_2_11 h12
  have h10 := prepend (f := run_root_2_2) ok_root_2_2_10 h11
  have h9 := prepend (f := run_root_2_2) ok_root_2_2_9 h10
  have h8 := prepend (f := run_root_2_2) ok_root_2_2_8 h9
  have h7 := prepend (f := run_root_2_2) ok_root_2_2_7 h8
  have h6 := prepend (f := run_root_2_2) ok_root_2_2_6 h7
  have h5 := prepend (f := run_root_2_2) ok_root_2_2_5 h6
  have h4 := prepend (f := run_root_2_2) ok_root_2_2_4 h5
  have h3 := prepend (f := run_root_2_2) ok_root_2_2_3 h4
  have h2 := prepend (f := run_root_2_2) ok_root_2_2_2 h3
  have h1 := prepend (f := run_root_2_2) ok_root_2_2_1 h2
  have h0 := prepend (f := run_root_2_2) ok_root_2_2_0 h1
  exact h0

theorem ok_root_2_3 : run_root_2 T4_3 suffix5380 = some suffix5380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5380
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix5380 = some suffix5380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5380
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix5380 = some suffix5380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5380
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix5380 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 0, 3772415606739060346, 3754673886979679150, 3417287549388070918] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix5385 = some suffix5399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 0, 3907769886532818914, 3718939759252440242, 5, 3390599602720741106, 3629141184707826754, 0, 3791586691322331142, 3129997900240798374, 3201519649918812166, 2606461189385437190, 2174400991953788934, 864662003026690054] ++ tail) = some tail from by
      intro tail
      rfl) suffix5399
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix5399 = some suffix5407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 5, 0, 2103178348716144354, 2517501208394994510, 2471771186320211974, 1688487375261413382, 8459550586885218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5407
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix5407 = some suffix5409 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([1930727912382667226, 1660780043879586314] ++ tail) = some tail from by
      intro tail
      rfl) suffix5409
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix5409 = some suffix5411 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([1858319225488153442, 1228061954388532438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5411
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix5411 = some suffix5413 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 2569447928386554746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5413
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix67 = some suffix5413 := by
  have h12 : allH [] run_root_2 suffix5413 = some suffix5413 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add v.v) T1_9 T2_10 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix5413 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([3171752005715897614, 2857458054320589730, 0, 1750698639167425614, 2633157952927702750, 1902932990469562142, 0, 2956967946720648446, 2803371355393761262, 3217667233333510070] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_3.v).add T4_1.v).add v.v) T1_9 T2_10 T3_3 T4_1 v

theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_5 : run_root_3_1 T5_5 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix5423 = some suffix5427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_1 T5_7 ([0, 135107374891954886, 1345563296659714054, 900718165015654806] ++ tail) = some tail from by
      intro tail
      rfl) suffix5427
  | decide +kernel

theorem ok_root_3_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_8.l suffix5428 = some suffix5523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_3.l T4_1.l T5_8.l ([0, 1337569051266352886, 8250456332948818, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 2264479378367935358, 322961169636019214, 7304550653654898, 0, 95, 95, 95, 95, 95, 1139, 95, 1139, 1139, 95, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 7049249257994474, 95, 1139, 95, 611016199511984130, 1606912518601452622, 764906926368467274, 0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 872711550390512710, 95, 1994301363061729794, 908595503932230726, 7858394496203210, 467291363775097634, 1151763650150140522] ++ tail) = some tail from by
      intro tail
      rfl) suffix5523
  | decide +kernel

theorem ok_root_3_1_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.l suffix5524 = some suffix5542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5542
  | decide +kernel

theorem ok_root_3_1_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.r suffix5542 = some suffix5543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.r ([3272650181820030270] ++ tail) = some tail from by
      intro tail
      rfl) suffix5543
  | decide +kernel

theorem ok_root_3_1_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.l suffix5543 = some suffix5576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5576
  | decide +kernel

theorem ok_root_3_1_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.r suffix5576 = some suffix5606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5606
  | decide +kernel

theorem ok_root_3_1_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.l suffix5606 = some suffix5607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.l ([3030006389750676878] ++ tail) = some tail from by
      intro tail
      rfl) suffix5607
  | decide +kernel

theorem ok_root_3_1_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.r suffix5607 = some suffix5608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5608
  | decide +kernel

theorem ok_root_3_1_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.l suffix5608 = some suffix5627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5627
  | decide +kernel

theorem ok_root_3_1_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.r suffix5627 = some suffix5641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_3.l.r T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5641
  | decide +kernel

theorem ok_root_3_1_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.l suffix5641 = some suffix5658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.l ([0, 95, 95, 95, 95, 95, 1139, 1139, 95, 1139, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5658
  | decide +kernel

theorem ok_root_3_1_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.r suffix5658 = some suffix5659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.l T5_8.r.r ([2633007908605927406] ++ tail) = some tail from by
      intro tail
      rfl) suffix5659
  | decide +kernel

theorem ok_root_3_1_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.l suffix5659 = some suffix5692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5692
  | decide +kernel

theorem ok_root_3_1_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.r suffix5692 = some suffix5725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.l T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5725
  | decide +kernel

theorem ok_root_3_1_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.l suffix5725 = some suffix5726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.l ([1894558817854852390] ++ tail) = some tail from by
      intro tail
      rfl) suffix5726
  | decide +kernel

theorem ok_root_3_1_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.r suffix5726 = some suffix5727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.l T5_8.r.r ([2966204032504307382] ++ tail) = some tail from by
      intro tail
      rfl) suffix5727
  | decide +kernel

theorem ok_root_3_1_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.l suffix5727 = some suffix5746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5746
  | decide +kernel

theorem ok_root_3_1_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.r suffix5746 = some suffix5774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_3.l.r T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 1139, 95, 95, 95, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1139, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5774
  | decide +kernel

theorem ok_root_3_1_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.l suffix5774 = some suffix5775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.l ([2237530497814269390] ++ tail) = some tail from by
      intro tail
      rfl) suffix5775
  | decide +kernel

theorem ok_root_3_1_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.r suffix5775 = some suffix5776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.l T5_8.r.r ([3084382668641640446] ++ tail) = some tail from by
      intro tail
      rfl) suffix5776
  | decide +kernel

theorem ok_root_3_1_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.l suffix5776 = some suffix5809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5809
  | decide +kernel

theorem ok_root_3_1_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.r suffix5809 = some suffix5838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_3.l.l T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix5838
  | decide +kernel

theorem ok_root_3_1_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.l suffix5838 = some suffix5839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_3.l.r T4_1.l.l T5_8.r.l ([2516613083251666222] ++ tail) = some tail from by
      intro tail
      rfl) suffix5839
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
