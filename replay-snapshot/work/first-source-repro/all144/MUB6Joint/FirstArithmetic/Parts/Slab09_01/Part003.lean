import MUB6Joint.FirstArithmetic.Parts.Slab09_01.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_7_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_8.r T4_7.r T5_9.r suffix2448 = some suffix2449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_8.r T4_7.r T5_9.r ([436857692951773110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2449
  | decide +kernel

theorem ok_root_8_7_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.l T4_7.l T5_9.l suffix2449 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.l T4_7.l T5_9.l ([2215778629800061682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_8_7_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.l T4_7.l T5_9.r suffix2450 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_8_7_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.l T4_7.r T5_9.l suffix2450 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.l T4_7.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_8_7_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.l T4_7.r T5_9.r suffix2450 = some suffix2450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2450
  | decide +kernel

theorem ok_root_8_7_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.r T4_7.l T5_9.l suffix2450 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.r T4_7.l T5_9.l ([0, 1936555538106797010, 0, 1161936499730267862, 17, 1405833892488241150, 1522636705419091966, 1, 1468181506864512150, 17, 275071417164537590, 17, 1468181282830008262, 1684353288276188926, 464934578015866878, 653750944348119038, 1819461765725716214, 17, 17, 2098685170876243102, 17, 1022571940125466382, 17, 2314857022185188726, 950962655444013054, 17, 17, 0, 1792440912462113386, 17, 770608114296458342, 17, 2307, 2307, 662908750933708366, 527061572647817214, 2152729132254332954, 17, 1225621210778642978, 17, 2311, 2283332684763028418, 1280077822527597338, 1049505836220796158, 17, 17, 17, 17, 2395922961563314810, 17, 1333215019549027574, 17, 17, 17, 17, 2720182349985237074, 17, 1783733312635218538, 17, 2440958198709169146, 1198194992558608062, 1378109480992026166, 3071462282726444010, 3080469688688675474, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_8_7_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.r T4_7.l T5_9.r suffix2515 = some suffix2517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.r T4_7.l T5_9.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2517
  | decide +kernel

theorem ok_root_8_7_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.r T4_7.r T5_9.l suffix2517 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_8.r T4_7.r T5_9.l ([1396124240035204814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_8_7_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.r T4_7.r T5_9.r suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_8.r T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_8_7_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.l T4_7.l T5_9.l suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.l T4_7.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_8_7_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.l T4_7.l T5_9.r suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.l T4_7.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_8_7_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.l T4_7.r T5_9.l suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.l T4_7.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_8_7_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.l T4_7.r T5_9.r suffix2518 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.l T4_7.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_8_7_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.r T4_7.l T5_9.l suffix2518 = some suffix2531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.r T4_7.l T5_9.l ([0, 17, 17, 2846283148979128738, 17, 1765780487807233010, 1765419264155061390, 3224586025150428986, 17, 2134714691716307722, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2531
  | decide +kernel

theorem ok_root_8_7_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.r T4_7.l T5_9.r suffix2531 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.r T4_7.l T5_9.r ([2648123953634798514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_8_7_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.r T4_7.r T5_9.l suffix2532 = some suffix2533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_8.r T4_7.r T5_9.l ([2107692646881561838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2533
  | decide +kernel

theorem ok_root_8_7_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.r T4_7.r T5_9.r suffix2533 = some suffix2534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_8.r T4_7.r T5_9.r ([2134713935559421014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2534
  | decide +kernel

theorem ok_root_8_7_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_8.v).add T4_7.v).add T5_9.v) T1_9 T2_1 T3_8 T4_7 T5_9 suffix2245 = some suffix2534 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_1 T3_8 T4_7 T5_9 suffix2246 = some suffix2534
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2449)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2434)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2251)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2251)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2251)
            · exact ok_root_8_7_9_b0
            · exact ok_root_8_7_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2251)
            · exact ok_root_8_7_9_b2
            · exact ok_root_8_7_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2433)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2432)
            · exact ok_root_8_7_9_b4
            · exact ok_root_8_7_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2434)
            · exact ok_root_8_7_9_b6
            · exact ok_root_8_7_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2435)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2435)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2435)
            · exact ok_root_8_7_9_b8
            · exact ok_root_8_7_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2435)
            · exact ok_root_8_7_9_b10
            · exact ok_root_8_7_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2446)
            · exact ok_root_8_7_9_b12
            · exact ok_root_8_7_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2448)
            · exact ok_root_8_7_9_b14
            · exact ok_root_8_7_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
            · exact ok_root_8_7_9_b16
            · exact ok_root_8_7_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2450)
            · exact ok_root_8_7_9_b18
            · exact ok_root_8_7_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2517)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2515)
            · exact ok_root_8_7_9_b20
            · exact ok_root_8_7_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
            · exact ok_root_8_7_9_b22
            · exact ok_root_8_7_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
            · exact ok_root_8_7_9_b24
            · exact ok_root_8_7_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2518)
            · exact ok_root_8_7_9_b26
            · exact ok_root_8_7_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2532)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2531)
            · exact ok_root_8_7_9_b28
            · exact ok_root_8_7_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2533)
            · exact ok_root_8_7_9_b30
            · exact ok_root_8_7_9_b31

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix2534 = some suffix2535 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2535
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix2535 = some suffix2535 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2535
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1903 = some suffix2535 := by
  have h12 : allH [] run_root_8_7 suffix2535 = some suffix2535 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

theorem ok_root_8_8 : run_root_8 T4_8 suffix2535 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([186120871400132606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix2536 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix2536 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2536 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix510 = some suffix2536 := by
  have h12 : allH [] run_root_8 suffix2536 = some suffix2536 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_9.v).add v.v) T1_9 T2_1 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix2536 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix2536 = some suffix2536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2536
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix2536 = some suffix2537 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([4607434691186826582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2537
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix2537 = some suffix2539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([3888657637503408674, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2539
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix2539 = some suffix2539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2539
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix2539 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_9.v).add T4_6.v).add v.v) T1_9 T2_1 T3_9 T4_6 v

theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix2541 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_9_6_7 : run_root_9_6 T5_7 suffix2541 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_7 ([4395261625548972038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix2542 = some suffix2751 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_8 ([0, 4610306760254702510, 4609751425849189898, 4609990856064252002, 0, 4610723411114055458, 4042640379455170818, 3602199561126287890, 3656109368467791190, 4205079526041982250, 4529100221661058714, 5, 3254573808517912858, 4609919242217014970, 4609337837259294882, 4610509283636271602, 0, 3782078113074326218, 3425673618256538370, 2571551561147457398, 2525740942302269350, 3719212436378614434, 3452994283233569474, 3003896850962513366, 2904184048808234422, 4611118771787061210, 3997806693371091234, 2913562045649525570, 3111780666421812814, 4350094616788252874, 3872018165014550898, 3201862365486258962, 3354983816723815598, 4583010760382024530, 3924869488933366658, 2885630007535357646, 2875997491585806334, 4178245346265500402, 3763364425145043722, 3530747568706142150, 3255077790924992222, 2291, 2291, 2291, 2291, 4610644065653487722, 4357936333450291570, 3845833165264395242, 3962485980556385702, 21, 4609856583308175818, 4610592348655901394, 4610191177743441070, 21, 4609294780882400810, 4087687821068867282, 0, 4196304985366992178, 4610454933903316498, 3048081366974470098, 2303, 5, 4385639818332215138, 5, 5, 4267962434989331506, 5, 4609858065842877546, 2311, 2303, 2303, 21, 4610120862115895034, 3656023095283554346, 3971142393566075250, 21, 4609444693045449590, 3619366340290155714, 2303, 5, 21, 5, 21, 4258647594344913410, 4483308631625833558, 0, 4609365991988810726, 5, 3726757771421423258, 21, 0, 21, 21, 4609357751306717266, 0, 21, 0, 21, 21, 21, 4608414092681357522, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4465286268533229882, 0, 4608881005710412482, 4608242533480389686, 2983575267842600134, 3127047628163829494, 4609953467927005986, 4258171045353393050, 9, 3637088055558655910, 2291, 2291, 2291, 2291, 21, 4609355463561832770, 4457487587175242806, 4609874491782524470, 9, 4607284660856863674, 9, 9, 4608616556210826210, 9, 21, 4607417208735254642, 3698518332843518458, 3985692688206961650, 21, 21, 9, 4428464921199848638, 21, 21, 4609946307662096954, 4609391492855172026, 21, 21, 4609305241807812226, 0, 21, 2311, 4608702983264655282, 2311, 21, 21, 4565350375015585730, 4609734730547001674, 21, 21, 4609305857291735702, 4608479037013157602, 21, 21, 21, 4609700191275111914, 21, 21, 4607841598063863338, 4382009954654390274, 21, 21, 21, 4608600704009447650, 21, 21, 4608202264867414766, 4607462920800609418, 21, 21, 21, 21, 21, 21, 4609268992640211386, 21, 4607971474000169106, 9, 4607822480712166082, 21, 4608758749239216930, 21, 4608601656968021738, 4607699765761632426, 21, 4609005195191196634, 0, 21, 4608478539250210290, 21, 4607770513246635650, 21, 4392797727805676250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2751
  | decide +kernel

theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix2751 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_9 ([0, 3879587203212511450, 0, 2984083360866118918, 3308272982027148186, 4095443325675547178, 0, 3218138599667059482, 2479970472756702830, 1, 3600988548902767058, 3361981109312105026, 2849450360707394942, 2722777825237814534, 3574345183045962210, 3101972997235227734, 3564256063662877594, 3343377372000471962, 2821382052411731966, 1, 3510819798636383002, 3047292084091350494, 4315389631972657022, 3744013021260196482, 2307, 3136079847678717470, 3916143765468391922, 13, 3493236408550010110, 3245063440290385054, 3315889581674728894, 4042147797524598038, 4608616670323673186, 0, 4267635643645745066, 3816862264365353162, 3435142905549822730, 3200273735626996674, 4069908268326754410, 3575123757854890706, 3335856713236249386, 4609980185893246170, 4591551769817470538, 3416808596581652330, 3709277775236962514, 5, 4608880501574829890, 4410334660465215658, 2311, 2315, 4582720491337283610, 4113985490235468034, 4322109846938934090, 3772002189398158202, 4609013177790706882, 4608572853558052378, 2311, 2315, 4609734006329095658, 4609390460586096386, 4114716704288806850, 4609759793505171762, 4157117132918943478, 4609478738474728550, 4131586472296734014, 3626009035848494870, 0, 3897216854770325610, 4301321755600886690, 5, 4607820923614439794, 0, 4607855867258841666, 4454205173617560522, 0, 4130632094797012086, 3743269750696074326, 3144493979072307198, 3081100090572087294, 3861528823156181906, 13, 3451903566311690054, 1, 4607750142428006922, 4355257923127081746, 2307, 3661431253069307670, 4437822450077682226, 4014264182989294226, 4167791189491199574, 3681041790492126606, 4183849213131160598, 3868597042112265278, 3350683981199572790, 3179546843935448726, 4392078367368813678, 3995656047522126918, 3806676806337363966, 3680210558666694638, 4309950522971068818, 3967676706771450426, 3571360879124683798, 3350684094172568622, 4608119698249943586, 4580675398663166754, 4607776803970272918, 4445118808162942806, 3967676277290913278, 4608792221576202930, 4608757371565305174, 4212009149785132478, 4607795020959860810, 4481086790159452730, 0, 4607935595399022362, 4607442477503850618, 2311, 2315, 4608924610385807330, 4608528270971906298, 4608762525956558526, 4500389059987541030, 4608156056505976010, 4607698204511741466, 2311, 2311, 21, 4608616902252078818, 4609145444894316362, 4608590677038688442, 4517116535838074666, 17, 4481088789935971106, 3562353655085410826, 21, 4607767992680876250, 4607944751153515090, 4607328367831264178, 21, 17, 4228887233469507194, 17, 21, 21, 4608165221185832738, 4607610534942910586, 3904626720495422466, 21, 4608617446512814954, 4607926210609515830, 4607267348895607322, 17, 4327965539196177394, 3796540509022571522, 21, 4608094103587318894, 4607416199392382390, 4598181466309347458, 17, 4228886811900086826, 3733490535506504402, 21, 21, 4607953890709342946, 4607249705462746206, 2972538489539255750, 4608379994556673374, 4607697374567501566, 0, 4607892465646962234, 4607470957438376034, 3994699400656341570, 4608626990533335410, 4607927125898107722, 4535818551138719210, 21, 4282930420281731202, 17, 21, 4607232706442955490, 0, 17, 4608209313134034174, 4607355516946423574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix2935 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix2541 = some suffix2936 := by
  have h12 : allH [] run_root_9_6 suffix2936 = some suffix2936 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_9.v).add T4_7.v).add v.v) T1_9 T2_1 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix2936 = some suffix2936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2936
  | decide +kernel

theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix2936 = some suffix3041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_8 ([0, 4015586545984608946, 0, 2282760224110550070, 1805263619076661006, 5, 2966894336417487982, 0, 1161644849931223038, 1, 1364588764025880110, 1238214608578535422, 189150089758154718, 1, 5, 2049134542018690774, 1498548870225514286, 1498134913015123966, 1, 1544108929817567006, 2307, 467643619810942886, 539203706698452990, 2283322752314179238, 2273883823232524286, 3836043572541398990, 3029518379850406250, 0, 5, 1859298465633278882, 5, 5, 5, 2156299640914320002, 2303, 720048025107439006, 323467203292856318, 5, 2651870134863404026, 5, 5, 2303, 5, 5, 1579245384385961302, 5, 0, 5, 4177153096080919034, 0, 9, 0, 1839582124071014158, 9, 2065176488178281686, 2010543563575766750, 9, 970687575547195182, 9, 2579095657588830086, 9, 2379007785698028822, 9, 3880090600721329502, 4159315714647415218, 0, 2551654222744058538, 3007, 1227894999443545230, 952691636923772598, 3029997697357585170, 3272852929295424966, 1507737510372270022, 3047023726085281410, 3262431316901124074, 1768291771273902482, 1623727982470871786, 5, 3344550125434312890, 5, 2847730713679882690, 2945785031720979378, 1577706796823448862, 9, 3465092100164775038, 9, 3235137039751054954, 3405363429988861850, 2055141160541252138, 3889170226939434770, 4482765751144421546, 2461327143641529266, 2415983283726024422, 4402350429745192070, 9, 4436449458675960682, 4608707003354803146, 4609049578913275070, 0, 3771055887146293426, 2749161336008088298, 5, 4607489900911884506, 4608654588621740466, 4185641121235344290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3041
  | decide +kernel

theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix3041 = some suffix3261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_9 ([0, 0, 1561386730887299070, 2002423801932946670, 0, 1372627096560521214, 1, 1, 1, 2307, 1, 1, 2300227542504861694, 2199226499874082814, 3380444811529846782, 0, 1697106619436899838, 1633637547232419838, 305706522481180670, 1, 5, 1, 5, 2236944830632565618, 5, 908704907882667462, 5, 2315, 2315, 565935085640892414, 1, 2750825348290584190, 2786303535099764734, 1300834561663696894, 2315, 2315, 1088414641048001798, 727633754843127806, 5, 3137462067640933314, 5, 5, 0, 1, 2191617520161529430, 2127072020115017726, 1, 2811078316617605118, 988190776490995710, 3443283397655453366, 1, 1096753096723333118, 1114098309775802366, 3407229881937829214, 3460709204564852734, 0, 0, 2839170618971134554, 2802310239431433462, 5, 1667927204853456374, 5, 2963824168027561766, 2370532563753114822, 0, 0, 1848131419976421374, 2036931181620588542, 2108579130830163966, 970229753785462782, 2587495274119032830, 1, 2144617410172649294, 1, 9, 2423190191581970206, 2449964880920772350, 1388273184015240998, 1, 2874705904247861126, 2892231527401222142, 9, 3035643149254340606, 1884117353245863934, 4032534898951016446, 1, 0, 2307, 2307, 925027392087101438, 1122674859787366398, 3330079761367547902, 4405198862076755966, 1597118284305522686, 1, 2311, 2311, 1424901095813881094, 1207729742511599614, 3568656729971367154, 4293400820730306006, 2083551527787568486, 2046897688624259070, 2864297150461463662, 2756210025565162598, 1477831421164318462, 1513217553998016510, 3770285097465319246, 3652539720793649150, 1974347997271379814, 2036834836947423230, 3350686297573296410, 3107491132069005810, 2000319510789098418, 2008613831578045694, 4607788250831755986, 4264915583266057254, 2514490729683418734, 2549625933398429694, 0, 2540036092936990574, 17, 1, 3117687620669427710, 3008411004592876622, 17, 1432460105665712126, 17, 4319458142880481278, 3823824371640602486, 2127328373340499966, 17, 17, 17, 3395719660923948878, 1, 1, 17, 17, 17, 17, 3760511789740305486, 17, 2567182020834840574, 1, 2117781927171604478, 2009061526703894526, 4608591753241558910, 4121538184856141822, 3154519356390711294, 1, 3895620652801592894, 3395720640008441190, 4184958675156332062, 4319142421903912958, 3814556247003253774, 3368699412105890822, 3179549562043690726, 2837275231232544182, 4607813770919947654, 4309951149640552022, 3788607917575565054, 3634684614055325694, 0, 2927345962166881742, 1, 3769852291651817470, 17, 17, 3787533267069169078, 3018026434058756094, 4608305863013850766, 4508425591859388414, 0, 3922889578540702578, 3368699756633103438, 2577043872047701326, 2413937584582876982, 3951295551370173218, 4238588680127651270, 5, 3171768436091002454, 3608446742581745738, 3697463118377638514, 5, 2801722184978930690, 5, 3886614176740084298, 3422742925847366370, 3350686529282493582, 2981390651764616270, 4607787873159764850, 4318958907861118110, 4355587148016000614, 3904628437499469518, 4111794532390828162, 17, 3179549263437876002, 4571944155625822562, 4490096209633368858, 4048849535877782734, 0, 3053447293183790206, 2323864814873710158, 4075763592636022590, 3116972728310423550, 2657131595664293110, 17, 17, 3787533765620419726, 3422742710981078510, 17, 17, 3571361877026725070, 3386846821824339734, 2927347293672480246, 4175982873985162558, 4328150627893911462, 3824931033329966358, 3770153287135796894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3261
  | decide +kernel

theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix3261 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix3262 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix2936 = some suffix3262 := by
  have h12 : allH [] run_root_9_7 suffix3262 = some suffix3262 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

theorem ok_root_9_8 : run_root_9 T4_8 suffix3262 = some suffix3263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3263
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix3263 = some suffix3263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3263
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix3263 = some suffix3263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3263
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix3263 = some suffix3263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3263
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2536 = some suffix3263 := by
  have h12 : allH [] run_root_9 suffix3263 = some suffix3263 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix3263 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4607758956513201198, 3798856661764147778, 0, 3754858604855990690, 3943649381294545442, 4449552859751032458, 4132963060342811390, 4159129301729418082, 0, 4473235942194454526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3273 = some suffix3284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([13, 4425472733692038222, 1362573262584229886, 0, 13, 13, 1904191418710805282, 2057313806083328634, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3284
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_1.v) T1_9 T2_1 L3 L4 L5 suffix0 = some suffix3284 := by
  have h12 : allH [] run_root suffix3284 = some suffix3284 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab09_01
