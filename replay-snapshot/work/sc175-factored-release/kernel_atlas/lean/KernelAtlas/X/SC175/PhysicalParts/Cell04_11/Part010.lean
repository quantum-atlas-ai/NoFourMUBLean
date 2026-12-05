import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_11.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix10492 = some suffix10707 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_9 ([0, 0, 4275939156072391374, 3452668828875195094, 0, 13, 13, 13, 4510284726256877574, 13, 13, 3943385489900077062, 4114144447278391302, 13, 13, 13, 13, 0, 3344344944014353898, 3609494501284988714, 13, 2624024142232009194, 2497343471950535750, 1183659459622214926, 1741600037158538066, 0, 13, 3344775952086860430, 2660351954304763634, 2687527483470882106, 0, 3484070881479697358, 13, 0, 511, 511, 511, 511, 511, 4419896470024889046, 1043, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 2552318339311765090, 3816950226088355154, 3610338796612649390, 13, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 2795613874079638538, 13, 3970248535019995814, 13, 2714263208689215370, 1913128249737472162, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1407, 2147012043407268586, 1407, 1966648551123467398, 511, 511, 511, 511, 511, 511, 511, 511, 1390904206983604906, 3146089932595419498, 13, 2777524709328176426, 2021311397629314802, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 3011527172048029162, 3299458481330202202, 2318302682569156546, 1422240288409462914, 2785863427683358846] ++ tail) = some tail from by
      intro tail
      rfl) suffix10707
  | decide +kernel

theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix10707 = some suffix10708 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10708
  | decide +kernel

theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix10708 = some suffix10708 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10708
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix10133 = some suffix10708 := by
  have h12 : allH [] run_root_9_7 suffix10708 = some suffix10708 := rfl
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

noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_11 T3_9 T4_8 v

theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix10708 = some suffix10709 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_0 ([891162975387975054] ++ tail) = some tail from by
      intro tail
      rfl) suffix10709
  | decide +kernel

theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix10709 = some suffix10710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10710
  | decide +kernel

theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix10710 = some suffix10710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10710
  | decide +kernel

theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix10710 = some suffix10710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10710
  | decide +kernel

theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix10710 = some suffix10710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10710
  | decide +kernel

theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix10710 = some suffix10710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10710
  | decide +kernel

theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix10710 = some suffix10710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10710
  | decide +kernel

theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix10710 = some suffix10711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10711
  | decide +kernel

theorem ok_root_9_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_8.l suffix10712 = some suffix10713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_8.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10713
  | decide +kernel

theorem ok_root_9_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_8.r suffix10713 = some suffix10717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_8.l T5_8.r ([0, 17, 4607197789654771090, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10717
  | decide +kernel

theorem ok_root_9_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_8.l suffix10717 = some suffix10717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10717
  | decide +kernel

theorem ok_root_9_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_8.r suffix10717 = some suffix10718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.l T4_8.r T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10718
  | decide +kernel

theorem ok_root_9_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_8.l suffix10718 = some suffix10718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10718
  | decide +kernel

theorem ok_root_9_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_8.r suffix10718 = some suffix10718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10718
  | decide +kernel

theorem ok_root_9_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_8.l suffix10718 = some suffix10718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10718
  | decide +kernel

theorem ok_root_9_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_8.r suffix10718 = some suffix10718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.l T3_9.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10718
  | decide +kernel

theorem ok_root_9_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_8.l suffix10718 = some suffix10719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_8.l ([4138815164266833218] ++ tail) = some tail from by
      intro tail
      rfl) suffix10719
  | decide +kernel

theorem ok_root_9_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_8.r suffix10719 = some suffix10735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_8.l T5_8.r ([0, 4607910057959899566, 4608253062437068854, 4589174998406292506, 4607663870593458998, 17, 4237894441674630682, 4607830618776609850, 4391016511663703738, 4607576304515228230, 4608077217952907574, 21, 4607312713228895102, 21, 4608199994277724694, 4607461852201313314] ++ tail) = some tail from by
      intro tail
      rfl) suffix10735
  | decide +kernel

theorem ok_root_9_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_8.l suffix10735 = some suffix10735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10735
  | decide +kernel

theorem ok_root_9_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_8.r suffix10735 = some suffix10736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.l T4_8.r T5_8.r ([3688455174854265170] ++ tail) = some tail from by
      intro tail
      rfl) suffix10736
  | decide +kernel

theorem ok_root_9_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_8.l suffix10736 = some suffix10736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10736
  | decide +kernel

theorem ok_root_9_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_8.r suffix10736 = some suffix10737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_8.l T5_8.r ([4607654310092408522] ++ tail) = some tail from by
      intro tail
      rfl) suffix10737
  | decide +kernel

theorem ok_root_9_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_8.l suffix10737 = some suffix10737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10737
  | decide +kernel

theorem ok_root_9_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_8.r suffix10737 = some suffix10738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.l T2_11.r T3_9.r T4_8.r T5_8.r ([3922641986646690266] ++ tail) = some tail from by
      intro tail
      rfl) suffix10738
  | decide +kernel

theorem ok_root_9_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_8.l suffix10738 = some suffix10739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_8.l ([3616397822440462778] ++ tail) = some tail from by
      intro tail
      rfl) suffix10739
  | decide +kernel

theorem ok_root_9_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_8.r suffix10739 = some suffix10753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_8.l T5_8.r ([0, 17, 17, 4156829297237686482, 17, 17, 4337087245480630762, 17, 3769520270189394482, 3459097085280787394, 17, 17, 3387531703110081402, 3350984477466696854] ++ tail) = some tail from by
      intro tail
      rfl) suffix10753
  | decide +kernel

theorem ok_root_9_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_8.l suffix10753 = some suffix10753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10753
  | decide +kernel

theorem ok_root_9_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_8.r suffix10753 = some suffix10754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.l T4_8.r T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10754
  | decide +kernel

theorem ok_root_9_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_8.l suffix10754 = some suffix10754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10754
  | decide +kernel

theorem ok_root_9_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_8.r suffix10754 = some suffix10755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_8.l T5_8.r ([3814872049772403982] ++ tail) = some tail from by
      intro tail
      rfl) suffix10755
  | decide +kernel

theorem ok_root_9_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_8.l suffix10755 = some suffix10755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10755
  | decide +kernel

theorem ok_root_9_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_8.r suffix10755 = some suffix10755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.l T3_9.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10755
  | decide +kernel

theorem ok_root_9_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.l suffix10755 = some suffix10763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.l ([0, 4093779331352209106, 4373002490935477490, 21, 3913635466558027866, 4111793849986541282, 3895621179273578450, 4246901641565980466] ++ tail) = some tail from by
      intro tail
      rfl) suffix10763
  | decide +kernel

theorem ok_root_9_8_8_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.l suffix10764 = some suffix10765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.l ([4282930378388596322] ++ tail) = some tail from by
      intro tail
      rfl) suffix10765
  | decide +kernel

theorem ok_root_9_8_8_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.r suffix10765 = some suffix10798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.r ([0, 4607365181676422362, 511, 955, 955, 4607470520304104786, 4607848297238893746, 17, 955, 511, 511, 955, 955, 1407, 955, 955, 955, 1407, 511, 1407, 955, 1407, 1407, 17, 1407, 511, 511, 955, 511, 1407, 511, 1407, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix10798
  | decide +kernel

theorem ok_root_9_8_8_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.l suffix10798 = some suffix10799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10799
  | decide +kernel

theorem ok_root_9_8_8_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.r suffix10799 = some suffix10800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.r ([3895621041859749986] ++ tail) = some tail from by
      intro tail
      rfl) suffix10800
  | decide +kernel

theorem ok_root_9_8_8_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.l suffix10800 = some suffix10801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.l ([4436052516983961330] ++ tail) = some tail from by
      intro tail
      rfl) suffix10801
  | decide +kernel

theorem ok_root_9_8_8_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.r suffix10801 = some suffix10802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.r ([4607514114389726914] ++ tail) = some tail from by
      intro tail
      rfl) suffix10802
  | decide +kernel

theorem ok_root_9_8_8_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.l suffix10802 = some suffix10803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix10803
  | decide +kernel

theorem ok_root_9_8_8_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.r suffix10803 = some suffix10804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.r ([4102786298829224170] ++ tail) = some tail from by
      intro tail
      rfl) suffix10804
  | decide +kernel

theorem ok_root_9_8_8_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.l suffix10804 = some suffix10805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.l ([4607259859989873662] ++ tail) = some tail from by
      intro tail
      rfl) suffix10805
  | decide +kernel

theorem ok_root_9_8_8_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.r suffix10805 = some suffix10838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.r ([0, 511, 511, 955, 511, 4607857401949602518, 511, 955, 955, 511, 511, 955, 511, 1239, 511, 955, 955, 511, 511, 955, 511, 1407, 511, 955, 955, 511, 511, 955, 511, 1407, 511, 955, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix10838
  | decide +kernel

theorem ok_root_9_8_8_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.l suffix10838 = some suffix10839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.l ([4165837070899398186] ++ tail) = some tail from by
      intro tail
      rfl) suffix10839
  | decide +kernel

theorem ok_root_9_8_8_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.r suffix10839 = some suffix10871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix10871
  | decide +kernel

theorem ok_root_9_8_8_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.l suffix10871 = some suffix10872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.l ([4607426642524456090] ++ tail) = some tail from by
      intro tail
      rfl) suffix10872
  | decide +kernel

theorem ok_root_9_8_8_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.r suffix10872 = some suffix10903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.r ([0, 21, 4608327366238437998, 21, 955, 4608432670514774782, 1239, 1239, 1239, 1239, 955, 1239, 1239, 1239, 1239, 1407, 1407, 1407, 955, 4607883404335052042, 1407, 4607470460207986162, 1407, 1239, 1239, 1239, 955, 1239, 1239, 1239, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix10903
  | decide +kernel

theorem ok_root_9_8_8_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.l suffix10903 = some suffix10904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.l ([4291937620349912682] ++ tail) = some tail from by
      intro tail
      rfl) suffix10904
  | decide +kernel

theorem ok_root_9_8_8_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.r suffix10904 = some suffix10905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.l T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.r ([4553146166901417506] ++ tail) = some tail from by
      intro tail
      rfl) suffix10905
  | decide +kernel

theorem ok_root_9_8_8_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.l suffix10905 = some suffix10906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.l ([3958671402844584114] ++ tail) = some tail from by
      intro tail
      rfl) suffix10906
  | decide +kernel

theorem ok_root_9_8_8_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.r suffix10906 = some suffix10939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.l T5_8.r.r ([0, 1407, 511, 1407, 1407, 1407, 1407, 1407, 1407, 511, 511, 1407, 511, 1407, 511, 1407, 955, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 511, 1407, 1407, 1407, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix10939
  | decide +kernel

theorem ok_root_9_8_8_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.l suffix10939 = some suffix10940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.l ([3688455630949984642] ++ tail) = some tail from by
      intro tail
      rfl) suffix10940
  | decide +kernel

theorem ok_root_9_8_8_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.r suffix10940 = some suffix10941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.l T4_8.l.r T5_8.r.r ([3481290133931326226] ++ tail) = some tail from by
      intro tail
      rfl) suffix10941
  | decide +kernel

theorem ok_root_9_8_8_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.l suffix10941 = some suffix10942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.l ([4147822355647117634] ++ tail) = some tail from by
      intro tail
      rfl) suffix10942
  | decide +kernel

theorem ok_root_9_8_8_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.r suffix10942 = some suffix10943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.l T5_8.r.r ([3986140854728268338] ++ tail) = some tail from by
      intro tail
      rfl) suffix10943
  | decide +kernel

theorem ok_root_9_8_8_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.l suffix10943 = some suffix10944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.l ([3823563456889117154] ++ tail) = some tail from by
      intro tail
      rfl) suffix10944
  | decide +kernel

theorem ok_root_9_8_8_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.r suffix10944 = some suffix10945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.l T3_9.l.r T4_8.l.r T5_8.r.r ([3760512967804935026] ++ tail) = some tail from by
      intro tail
      rfl) suffix10945
  | decide +kernel

theorem ok_root_9_8_8_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.l suffix10945 = some suffix10978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.l ([0, 1407, 1407, 4102786693572470514, 1407, 4373002371028100714, 1407, 4174844158987683602, 1407, 4472081699875472626, 1407, 4246901898669106658, 1407, 4562153512319255826, 1407, 4327966529021257202, 1407, 4084772252331108250, 1407, 3931649993639905298, 1407, 1407, 1407, 4003707459055114282, 1407, 4219880249566316162, 1407, 4039736410290726698, 1407, 4318959252683286170, 1407, 4129808239897618226, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix10978
  | decide +kernel

theorem ok_root_9_8_8_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.r suffix10978 = some suffix11011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.l T5_8.r.r ([0, 511, 511, 955, 511, 1407, 511, 1407, 511, 511, 511, 955, 511, 1407, 511, 1407, 511, 511, 511, 1407, 511, 1407, 511, 1407, 1407, 511, 511, 1407, 511, 1407, 511, 667, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix11011
  | decide +kernel

theorem ok_root_9_8_8_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.l suffix11011 = some suffix11012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.l ([3886614048637618202] ++ tail) = some tail from by
      intro tail
      rfl) suffix11012
  | decide +kernel

theorem ok_root_9_8_8_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.r suffix11012 = some suffix11045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.l T4_8.l.r T5_8.r.r ([0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1407, 955, 17, 955, 1407, 955, 3625405446410435042, 955, 1407, 955, 955, 955, 1407, 955, 1407, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix11045
  | decide +kernel

theorem ok_root_9_8_8_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.l suffix11045 = some suffix11046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.l ([4481088607704897290] ++ tail) = some tail from by
      intro tail
      rfl) suffix11046
  | decide +kernel

theorem ok_root_9_8_8_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.r suffix11046 = some suffix11079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.l T5_8.r.r ([0, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 955, 1407, 1239, 1239, 1239, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407, 1407] ++ tail) = some tail from by
      intro tail
      rfl) suffix11079
  | decide +kernel

theorem ok_root_9_8_8_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.l suffix11079 = some suffix11080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.l ([4048743386550667338] ++ tail) = some tail from by
      intro tail
      rfl) suffix11080
  | decide +kernel

theorem ok_root_9_8_8_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.r suffix11080 = some suffix11113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_4.r.r T2_11.r.r T3_9.l.r T4_8.l.r T5_8.r.r ([0, 1407, 955, 17, 955, 4264915928686827626, 1407, 4003707399051122946, 3994700165566405034, 1239, 955, 4084772329355511690, 955, 1239, 1239, 4183851341087541170, 955, 1407, 1407, 1407, 955, 1407, 1407, 3823563508487240242, 1407, 1407, 955, 1407, 955, 1407, 1239, 3976685852742670602, 1239] ++ tail) = some tail from by
      intro tail
      rfl) suffix11113
  | decide +kernel

theorem ok_root_9_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.r suffix10763 = some suffix11113 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_11.r T3_9.l T4_8.l T5_8.r suffix10764 = some suffix11113
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10905)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10765)
            · exact ok_root_9_8_8_b25_b0
            · exact ok_root_9_8_8_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10799)
            · exact ok_root_9_8_8_b25_b2
            · exact ok_root_9_8_8_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10801)
            · exact ok_root_9_8_8_b25_b4
            · exact ok_root_9_8_8_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10803)
            · exact ok_root_9_8_8_b25_b6
            · exact ok_root_9_8_8_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10805)
            · exact ok_root_9_8_8_b25_b8
            · exact ok_root_9_8_8_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10839)
            · exact ok_root_9_8_8_b25_b10
            · exact ok_root_9_8_8_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_9_8_8_b25_b12
            · exact ok_root_9_8_8_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10904)
            · exact ok_root_9_8_8_b25_b14
            · exact ok_root_9_8_8_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10906)
            · exact ok_root_9_8_8_b25_b16
            · exact ok_root_9_8_8_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10940)
            · exact ok_root_9_8_8_b25_b18
            · exact ok_root_9_8_8_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10942)
            · exact ok_root_9_8_8_b25_b20
            · exact ok_root_9_8_8_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10944)
            · exact ok_root_9_8_8_b25_b22
            · exact ok_root_9_8_8_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
            · exact ok_root_9_8_8_b25_b24
            · exact ok_root_9_8_8_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11012)
            · exact ok_root_9_8_8_b25_b26
            · exact ok_root_9_8_8_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11046)
            · exact ok_root_9_8_8_b25_b28
            · exact ok_root_9_8_8_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_9_8_8_b25_b30
            · exact ok_root_9_8_8_b25_b31

theorem ok_root_9_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_8.l suffix11113 = some suffix11114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_8.l ([3688455476012919098] ++ tail) = some tail from by
      intro tail
      rfl) suffix11114
  | decide +kernel

theorem ok_root_9_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_8.r suffix11114 = some suffix11126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.l T4_8.r T5_8.r ([0, 17, 17, 3778527807183759442, 3949664280077977706, 17, 17, 17, 3431750850624170602, 3787534788199672106, 3670441275054713426, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix11126
  | decide +kernel

theorem ok_root_9_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_8.l suffix11126 = some suffix11127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_8.l ([4427045549531150442] ++ tail) = some tail from by
      intro tail
      rfl) suffix11127
  | decide +kernel

theorem ok_root_9_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_8.r suffix11127 = some suffix11139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_8.l T5_8.r ([0, 4327965945697196506, 21, 4608182059080516850, 21, 4607382438888322778, 3788501096989727322, 3724897200845626234, 4607338553306101682, 4607918262649477114, 4228887131525347514, 4445059570427115962] ++ tail) = some tail from by
      intro tail
      rfl) suffix11139
  | decide +kernel

theorem ok_root_9_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_8.l suffix11139 = some suffix11139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11139
  | decide +kernel

theorem ok_root_9_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_8.r suffix11139 = some suffix11140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_4.r T2_11.r T3_9.r T4_8.r T5_8.r ([3886613464714460058] ++ tail) = some tail from by
      intro tail
      rfl) suffix11140
  | decide +kernel

theorem ok_root_9_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_11.v).add T3_9.v).add T4_8.v).add T5_8.v) T1_4 T2_11 T3_9 T4_8 T5_8 suffix10711 = some suffix11140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_11 T3_9 T4_8 T5_8 suffix10712 = some suffix11140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10738)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10713)
            · exact ok_root_9_8_8_b0
            · exact ok_root_9_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10717)
            · exact ok_root_9_8_8_b2
            · exact ok_root_9_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
            · exact ok_root_9_8_8_b4
            · exact ok_root_9_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
            · exact ok_root_9_8_8_b6
            · exact ok_root_9_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10719)
            · exact ok_root_9_8_8_b8
            · exact ok_root_9_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10735)
            · exact ok_root_9_8_8_b10
            · exact ok_root_9_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
            · exact ok_root_9_8_8_b12
            · exact ok_root_9_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10737)
            · exact ok_root_9_8_8_b14
            · exact ok_root_9_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10739)
            · exact ok_root_9_8_8_b16
            · exact ok_root_9_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
            · exact ok_root_9_8_8_b18
            · exact ok_root_9_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
            · exact ok_root_9_8_8_b20
            · exact ok_root_9_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
            · exact ok_root_9_8_8_b22
            · exact ok_root_9_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
            · exact ok_root_9_8_8_b24
            · exact ok_root_9_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
            · exact ok_root_9_8_8_b26
            · exact ok_root_9_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11127)
            · exact ok_root_9_8_8_b28
            · exact ok_root_9_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
            · exact ok_root_9_8_8_b30
            · exact ok_root_9_8_8_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_11
