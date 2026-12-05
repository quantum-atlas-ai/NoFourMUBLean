import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_11.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix10017 = some suffix10021 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_4 ([0, 1885648607553672202, 1417388604106437874, 710314915624212250] ++ tail) = some tail from by
      intro tail
      rfl) suffix10021
  | decide +kernel

theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix10021 = some suffix10022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_5 ([2453721688159666998] ++ tail) = some tail from by
      intro tail
      rfl) suffix10022
  | decide +kernel

theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix10022 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_6 ([594472866585949706] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix10023 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix10023 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix10023 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix10023 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix10023 = some suffix10023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10023
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix7601 = some suffix10023 := by
  have h12 : allH [] run_root_2_8 suffix10023 = some suffix10023 := rfl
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

theorem ok_root_2_9 : run_root_2 T4_9 suffix10023 = some suffix10027 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0, 7638956961204770, 206822505172862978] ++ tail) = some tail from by
      intro tail
      rfl) suffix10027
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix10027 = some suffix10027 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10027
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix10027 = some suffix10027 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10027
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix219 = some suffix10027 := by
  have h12 : allH [] run_root_2 suffix10027 = some suffix10027 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add v.v) T1_10 T2_11 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix10027 = some suffix10030 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([2604144907645504622, 2542021675984006018, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10030
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix10030 = some suffix10036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 0, 2380480091897064442, 9, 3127892980806077370, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10036
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix10036 = some suffix10056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 646629608887679746, 2173561065931151570, 0, 0, 3662798692193623886, 0, 9, 2101723056390466622, 2128313353539582938, 9, 3090671879459961342, 0, 9, 3371411914182888590, 0, 2839204873382131202, 4607960895195110130, 3190055099043630066, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10056
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix10056 = some suffix10058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([0, 3806504863642589738] ++ tail) = some tail from by
      intro tail
      rfl) suffix10058
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix10058 = some suffix10058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10058
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix10058 = some suffix10058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10058
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix10058 = some suffix10060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10060
  | decide +kernel

noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_11 T3_3 T4_7 v

theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix10060 = some suffix10060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10060
  | decide +kernel

theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix10060 = some suffix10062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_1 ([0, 3599217559204797434] ++ tail) = some tail from by
      intro tail
      rfl) suffix10062
  | decide +kernel

theorem ok_root_3_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_7.l T5_2.l suffix10063 = some suffix10063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10063
  | decide +kernel

theorem ok_root_3_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_7.l T5_2.r suffix10063 = some suffix10064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_7.l T5_2.r ([4150278918414114822] ++ tail) = some tail from by
      intro tail
      rfl) suffix10064
  | decide +kernel

theorem ok_root_3_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_7.r T5_2.l suffix10064 = some suffix10065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.l T4_7.r T5_2.l ([3681131347096639666] ++ tail) = some tail from by
      intro tail
      rfl) suffix10065
  | decide +kernel

theorem ok_root_3_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_7.r T5_2.r suffix10065 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.l T4_7.r T5_2.r ([0, 4122544889005921634, 4402110778524025262, 3879166182015875002, 4113616957667620010] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_7.l T5_2.l suffix10070 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_7.l T5_2.r suffix10070 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_7.r T5_2.l suffix10070 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_3.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_7.r T5_2.r suffix10070 = some suffix10070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_3.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10070
  | decide +kernel

theorem ok_root_3_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_7.l T5_2.l suffix10070 = some suffix10071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_7.l T5_2.l ([3699909412175431242] ++ tail) = some tail from by
      intro tail
      rfl) suffix10071
  | decide +kernel

theorem ok_root_3_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_7.l T5_2.r suffix10071 = some suffix10072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_7.l T5_2.r ([3790430005358698950] ++ tail) = some tail from by
      intro tail
      rfl) suffix10072
  | decide +kernel

theorem ok_root_3_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_7.r T5_2.l suffix10072 = some suffix10073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.l T4_7.r T5_2.l ([3672747438135171154] ++ tail) = some tail from by
      intro tail
      rfl) suffix10073
  | decide +kernel

theorem ok_root_3_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_7.r T5_2.r suffix10073 = some suffix10087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.l T4_7.r T5_2.r ([0, 3565170859655324842, 3236566416246760746, 3897892175002789138, 4087368514096792062, 3627509449549723466, 3789937768290952354, 4095804603010130750, 3583053316643759386, 3583255626540565286, 3398300367951075066, 3443591261810246866, 9, 3835123057628275526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10087
  | decide +kernel

theorem ok_root_3_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_7.l T5_2.l suffix10087 = some suffix10087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10087
  | decide +kernel

theorem ok_root_3_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_7.l T5_2.r suffix10087 = some suffix10087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10087
  | decide +kernel

theorem ok_root_3_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_7.r T5_2.l suffix10087 = some suffix10087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_3.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10087
  | decide +kernel

theorem ok_root_3_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_7.r T5_2.r suffix10087 = some suffix10088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_3.r T4_7.r T5_2.r ([3924870479497232502] ++ tail) = some tail from by
      intro tail
      rfl) suffix10088
  | decide +kernel

theorem ok_root_3_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_7.l T5_2.l suffix10088 = some suffix10089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_7.l T5_2.l ([4300944013210999058] ++ tail) = some tail from by
      intro tail
      rfl) suffix10089
  | decide +kernel

theorem ok_root_3_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_7.l T5_2.r suffix10089 = some suffix10090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_7.l T5_2.r ([4607804531179053614] ++ tail) = some tail from by
      intro tail
      rfl) suffix10090
  | decide +kernel

theorem ok_root_3_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_7.r T5_2.l suffix10090 = some suffix10091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.l T4_7.r T5_2.l ([3797042661550987874] ++ tail) = some tail from by
      intro tail
      rfl) suffix10091
  | decide +kernel

theorem ok_root_3_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_7.r T5_2.r suffix10091 = some suffix10101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.l T4_7.r T5_2.r ([0, 4607268553870579218, 4463899951864739370, 4608353703271236222, 4094534808711993506, 4607874694426170690, 4445059613477861282, 4607374020568376378, 4138815096514189746, 4291937689483974434] ++ tail) = some tail from by
      intro tail
      rfl) suffix10101
  | decide +kernel

theorem ok_root_3_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_7.l T5_2.l suffix10101 = some suffix10101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10101
  | decide +kernel

theorem ok_root_3_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_7.l T5_2.r suffix10101 = some suffix10101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10101
  | decide +kernel

theorem ok_root_3_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_7.r T5_2.l suffix10101 = some suffix10101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_3.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10101
  | decide +kernel

theorem ok_root_3_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_7.r T5_2.r suffix10101 = some suffix10101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_3.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10101
  | decide +kernel

theorem ok_root_3_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_7.l T5_2.l suffix10101 = some suffix10106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_7.l T5_2.l ([0, 4149329043798062658, 3924808125161481634, 4499550619962824594, 4221184310516659874] ++ tail) = some tail from by
      intro tail
      rfl) suffix10106
  | decide +kernel

theorem ok_root_3_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_7.l T5_2.r suffix10106 = some suffix10116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_7.l T5_2.r ([0, 4473807801467380478, 4420160481195646982, 4096199791407235790, 4141526092767199238, 4607918425448399954, 4608362704852492494, 4608907045123719366, 4608687143233635014, 4347971254455205894] ++ tail) = some tail from by
      intro tail
      rfl) suffix10116
  | decide +kernel

theorem ok_root_3_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.l suffix10116 = some suffix10130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.l ([0, 3915054190006917154, 3581788186789026202, 3663476553658513298, 3406683766155041082, 9, 4103374839258028370, 3590272602356062794, 3590716109596138002, 3860887874945956010, 3262085578581088922, 3460138254643239458, 4175766229657065258, 3878528937717963026] ++ tail) = some tail from by
      intro tail
      rfl) suffix10130
  | decide +kernel

theorem ok_root_3_7_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.l suffix10131 = some suffix10132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.l ([4167405032138659234] ++ tail) = some tail from by
      intro tail
      rfl) suffix10132
  | decide +kernel

theorem ok_root_3_7_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.r suffix10132 = some suffix10133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.r ([4609038909804454238] ++ tail) = some tail from by
      intro tail
      rfl) suffix10133
  | decide +kernel

theorem ok_root_3_7_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.l suffix10133 = some suffix10134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.l ([3852021490488956938] ++ tail) = some tail from by
      intro tail
      rfl) suffix10134
  | decide +kernel

theorem ok_root_3_7_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.r suffix10134 = some suffix10167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.r ([0, 4095417746715465074, 4347786176738190142, 3897118866140608290, 479, 4338357168744961178, 4608722422271001150, 4158055090198558298, 4410362003404670026, 3888647687394846034, 479, 3672369575502755570, 479, 4122615077361804418, 4338972311141532254, 3924324975700121130, 479, 4374065213310989738, 4608379799685317454, 4148744752151738258, 4518013370108712282, 4607988665737385162, 4608234913057424102, 4427668999325030058, 4607900867848287386, 4104372238131524986, 4437779064577966822, 3861063745267046226, 479, 4365326058670503058, 4608660995556508206, 4140014363539519082, 4455318912150570026] ++ tail) = some tail from by
      intro tail
      rfl) suffix10167
  | decide +kernel

theorem ok_root_3_7_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.l suffix10167 = some suffix10167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10167
  | decide +kernel

theorem ok_root_3_7_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.r suffix10167 = some suffix10168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.r ([4608722731299307654] ++ tail) = some tail from by
      intro tail
      rfl) suffix10168
  | decide +kernel

theorem ok_root_3_7_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.l suffix10168 = some suffix10169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.l ([4139860689609479890] ++ tail) = some tail from by
      intro tail
      rfl) suffix10169
  | decide +kernel

theorem ok_root_3_7_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.r suffix10169 = some suffix10170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.r ([4527262418972255038] ++ tail) = some tail from by
      intro tail
      rfl) suffix10170
  | decide +kernel

theorem ok_root_3_7_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.l suffix10170 = some suffix10171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.l ([3870852924923061546] ++ tail) = some tail from by
      intro tail
      rfl) suffix10171
  | decide +kernel

theorem ok_root_3_7_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.r suffix10171 = some suffix10172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.r ([4069345319360291278] ++ tail) = some tail from by
      intro tail
      rfl) suffix10172
  | decide +kernel

theorem ok_root_3_7_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.l suffix10172 = some suffix10173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.l ([3519431820226172810] ++ tail) = some tail from by
      intro tail
      rfl) suffix10173
  | decide +kernel

theorem ok_root_3_7_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.r suffix10173 = some suffix10206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.r ([0, 3690858447639856434, 479, 3465581923996120778, 479, 3924834633699820642, 4105180654056669806, 3717563703882610178, 479, 3465994910813226274, 479, 3272278691682477722, 479, 3736026213510431818, 3745191699280610054, 3528764071196313050, 479, 199, 199, 199, 479, 4113607903876883546, 4411021117676446174, 3888313796637005354, 479, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix10206
  | decide +kernel

theorem ok_root_3_7_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.l suffix10206 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.l ([4149759682989597614] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_3_7_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.r suffix10207 = some suffix10208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.r ([4402268893341605894] ++ tail) = some tail from by
      intro tail
      rfl) suffix10208
  | decide +kernel

theorem ok_root_3_7_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.l suffix10208 = some suffix10209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.l ([3852346563679229498] ++ tail) = some tail from by
      intro tail
      rfl) suffix10209
  | decide +kernel

theorem ok_root_3_7_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.r suffix10209 = some suffix10210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.r ([4131789350844637950] ++ tail) = some tail from by
      intro tail
      rfl) suffix10210
  | decide +kernel

theorem ok_root_3_7_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.l suffix10210 = some suffix10211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.l ([4607593150746695346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10211
  | decide +kernel

theorem ok_root_3_7_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.r suffix10211 = some suffix10212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.l T5_2.r.r ([4608006652297880318] ++ tail) = some tail from by
      intro tail
      rfl) suffix10212
  | decide +kernel

theorem ok_root_3_7_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.l suffix10212 = some suffix10213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.l ([4067258313136412994] ++ tail) = some tail from by
      intro tail
      rfl) suffix10213
  | decide +kernel

theorem ok_root_3_7_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.r suffix10213 = some suffix10246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.l T4_7.r.r T5_2.r.r ([0, 4607549333389792826, 4607778074272269346, 4526185730799581258, 4607356162630473258, 4607487915164800394, 4607707825686684582, 4571160274471860042, 4607338656193070434, 4454963018275116482, 4608243717731894086, 4157611359946905578, 4607848108587152762, 4607883275745989858, 4608120778428801766, 4463565983797597914, 4607777928561824946, 4400023805906130738, 4562153555243738402, 4093779220181244146, 4156829812042835810, 4409031039436953218, 4580167928017093770, 4147822415634446354, 4246901735912875658, 199, 4607532195623945290, 4327966083471472866, 4454067104362927810, 4607329825849210306, 4607532204214010822, 4409030902383318962, 4553146236052538802] ++ tail) = some tail from by
      intro tail
      rfl) suffix10246
  | decide +kernel

theorem ok_root_3_7_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.l suffix10246 = some suffix10247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.l ([4607399937155413346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10247
  | decide +kernel

theorem ok_root_3_7_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.r suffix10247 = some suffix10248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.l T5_2.r.r ([4607804582668362246] ++ tail) = some tail from by
      intro tail
      rfl) suffix10248
  | decide +kernel

theorem ok_root_3_7_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.l suffix10248 = some suffix10249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.l ([4454066718637217770] ++ tail) = some tail from by
      intro tail
      rfl) suffix10249
  | decide +kernel

theorem ok_root_3_7_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.r suffix10249 = some suffix10250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.l T3_3.l.r T4_7.r.r T5_2.r.r ([4607321132802081954] ++ tail) = some tail from by
      intro tail
      rfl) suffix10250
  | decide +kernel

theorem ok_root_3_7_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.l suffix10250 = some suffix10283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.l ([0, 4077297975478179282, 199, 199, 199, 4311265378330064106, 4599539550263714502, 4104055943854626418, 4347276553098278066, 199, 199, 199, 199, 4122588800751830114, 4383902908917727814, 671, 199, 4337887106048710250, 199, 199, 199, 4589833735922914666, 4608015251266577318, 4337641055962085130, 199, 199, 199, 199, 199, 4374227863722652858, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix10283
  | decide +kernel

theorem ok_root_3_7_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.r suffix10283 = some suffix10316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.l T5_2.r.r ([0, 199, 4384026379900248070, 199, 199, 4608757846842892534, 4374843490629435398, 199, 4608819436497985638, 199, 199, 199, 199, 199, 4123081424048218118, 199, 199, 199, 199, 199, 199, 4608226374285369798, 4554442731789172742, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix10316
  | decide +kernel

theorem ok_root_3_7_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.l suffix10316 = some suffix10349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.l ([0, 199, 199, 3464712154404362674, 199, 3914860925068556234, 199, 3743689109474933002, 3896785014037428234, 199, 199, 199, 199, 199, 199, 671, 199, 199, 199, 199, 199, 4112469999535306874, 199, 671, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix10349
  | decide +kernel

theorem ok_root_3_7_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.r suffix10349 = some suffix10382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.l T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix10382
  | decide +kernel

theorem ok_root_3_7_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.l suffix10382 = some suffix10383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.l ([4590114781403415542] ++ tail) = some tail from by
      intro tail
      rfl) suffix10383
  | decide +kernel

theorem ok_root_3_7_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.r suffix10383 = some suffix10384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.l T5_2.r.r ([4608538232037187678] ++ tail) = some tail from by
      intro tail
      rfl) suffix10384
  | decide +kernel

theorem ok_root_3_7_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.l suffix10384 = some suffix10385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.l ([4166697620959885050] ++ tail) = some tail from by
      intro tail
      rfl) suffix10385
  | decide +kernel

theorem ok_root_3_7_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.r suffix10385 = some suffix10417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_3.l.r T4_7.r.r T5_2.r.r ([0, 4608208439155508102, 4608432721987641766, 4436913504113079674, 4608155782705603406, 4608296605741629782, 4607821780412683418, 4608024064447455966, 199, 199, 199, 199, 4608511633782161966, 4608731510028116078, 4437225473357931546, 4608485305532088830, 4607681343219975250, 4607901279478137454, 4607382439491909146, 4607576013182149666, 4607611120362292166, 4607822226251473430, 4607347383776195930, 4607532127114224542, 199, 199, 199, 199, 4608032877737099990, 4608252788284104974, 4607769106849936514, 4607971442340496038] ++ tail) = some tail from by
      intro tail
      rfl) suffix10417
  | decide +kernel

theorem ok_root_3_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.r suffix10130 = some suffix10417 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_3.l T4_7.r T5_2.r suffix10131 = some suffix10417
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10210)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10167)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10132)
            · exact ok_root_3_7_2_b27_b0
            · exact ok_root_3_7_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10134)
            · exact ok_root_3_7_2_b27_b2
            · exact ok_root_3_7_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10167)
            · exact ok_root_3_7_2_b27_b4
            · exact ok_root_3_7_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10169)
            · exact ok_root_3_7_2_b27_b6
            · exact ok_root_3_7_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10171)
            · exact ok_root_3_7_2_b27_b8
            · exact ok_root_3_7_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10173)
            · exact ok_root_3_7_2_b27_b10
            · exact ok_root_3_7_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
            · exact ok_root_3_7_2_b27_b12
            · exact ok_root_3_7_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10209)
            · exact ok_root_3_7_2_b27_b14
            · exact ok_root_3_7_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
            · exact ok_root_3_7_2_b27_b16
            · exact ok_root_3_7_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_3_7_2_b27_b18
            · exact ok_root_3_7_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_3_7_2_b27_b20
            · exact ok_root_3_7_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
            · exact ok_root_3_7_2_b27_b22
            · exact ok_root_3_7_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10283)
            · exact ok_root_3_7_2_b27_b24
            · exact ok_root_3_7_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10349)
            · exact ok_root_3_7_2_b27_b26
            · exact ok_root_3_7_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10383)
            · exact ok_root_3_7_2_b27_b28
            · exact ok_root_3_7_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10385)
            · exact ok_root_3_7_2_b27_b30
            · exact ok_root_3_7_2_b27_b31

theorem ok_root_3_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_7.l T5_2.l suffix10417 = some suffix10417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10417
  | decide +kernel

theorem ok_root_3_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_7.l T5_2.r suffix10417 = some suffix10417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10417
  | decide +kernel

theorem ok_root_3_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_7.r T5_2.l suffix10417 = some suffix10418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_3.r T4_7.r T5_2.l ([4066994129891710922] ++ tail) = some tail from by
      intro tail
      rfl) suffix10418
  | decide +kernel

theorem ok_root_3_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_7.r T5_2.r suffix10418 = some suffix10419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_3.r T4_7.r T5_2.r ([4418574114019213638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10419
  | decide +kernel

theorem ok_root_3_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_3.v).add T4_7.v).add T5_2.v) T1_10 T2_11 T3_3 T4_7 T5_2 suffix10062 = some suffix10419 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_3 T4_7 T5_2 suffix10063 = some suffix10419
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10063)
            · exact ok_root_3_7_2_b0
            · exact ok_root_3_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10065)
            · exact ok_root_3_7_2_b2
            · exact ok_root_3_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_3_7_2_b4
            · exact ok_root_3_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_3_7_2_b6
            · exact ok_root_3_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
            · exact ok_root_3_7_2_b8
            · exact ok_root_3_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
            · exact ok_root_3_7_2_b10
            · exact ok_root_3_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
            · exact ok_root_3_7_2_b12
            · exact ok_root_3_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
            · exact ok_root_3_7_2_b14
            · exact ok_root_3_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
            · exact ok_root_3_7_2_b16
            · exact ok_root_3_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10091)
            · exact ok_root_3_7_2_b18
            · exact ok_root_3_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
            · exact ok_root_3_7_2_b20
            · exact ok_root_3_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
            · exact ok_root_3_7_2_b22
            · exact ok_root_3_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_3_7_2_b24
            · exact ok_root_3_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10130)
            · exact ok_root_3_7_2_b26
            · exact ok_root_3_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
            · exact ok_root_3_7_2_b28
            · exact ok_root_3_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
            · exact ok_root_3_7_2_b30
            · exact ok_root_3_7_2_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
