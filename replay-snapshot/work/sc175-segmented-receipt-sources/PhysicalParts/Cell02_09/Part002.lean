import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_09.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_8 : run_root_9 T4_8 suffix2717 = some suffix2719 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 3689400718570420410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2719
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2719 = some suffix2719 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2719
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix2719 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([2846281363409124578, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2721 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 85576526491283014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2348 = some suffix2723 := by
  have h12 : allH [] run_root_9 suffix2723 = some suffix2723 := rfl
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

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add v.v) T1_2 T2_9 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix2723 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix2723 = some suffix2723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2723
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2723 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([2613002839539563734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix2724 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([3100825108300114418, 2803869007560206930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix2726 = some suffix2728 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([3538036445144946642, 3155256865324013618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2728
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix2728 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0, 4113907464959997154, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

noncomputable def run_root_10_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_6.v).add v.v) T1_2 T2_9 T3_10 T4_6 v

theorem ok_root_10_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_6.l T5_0.l suffix2733 = some suffix2749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_6.l T5_0.l ([0, 4607248611706746602, 4607434128280732874, 3251605780475234826, 3440757789349177314, 4013868359373760938, 4608119330014963762, 3423049691170873126, 3996496076473463254, 3951619139825524742, 2928986461134439222, 3046292050947661830, 3942458074220823978, 3933999835197866822, 2875619727249192802, 2983997415872484418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2749
  | decide +kernel

theorem ok_root_10_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_6.l T5_0.r suffix2749 = some suffix2754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_6.l T5_0.r ([0, 3618511951416172550, 2947477282422587398, 4231413813534572550, 3002224019731648958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2754
  | decide +kernel

theorem ok_root_10_6_0_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix2755 = some suffix2756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l ([4093777385163430154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2756
  | decide +kernel

theorem ok_root_10_6_0_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix2756 = some suffix2757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r ([4219878591131916242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2757
  | decide +kernel

theorem ok_root_10_6_0_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix2757 = some suffix2758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l ([3796540243129203242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2758
  | decide +kernel

theorem ok_root_10_6_0_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix2758 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r ([3886612527516301706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_10_6_0_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix2759 = some suffix2760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l ([3152526484810279642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2760
  | decide +kernel

theorem ok_root_10_6_0_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix2760 = some suffix2761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r ([3269620538818890178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2761
  | decide +kernel

theorem ok_root_10_6_0_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix2761 = some suffix2762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2762
  | decide +kernel

theorem ok_root_10_6_0_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix2762 = some suffix2763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2763
  | decide +kernel

theorem ok_root_10_6_0_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix2763 = some suffix2764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l ([4400249939061369650] ++ tail) = some tail from by
      intro tail
      rfl) suffix2764
  | decide +kernel

theorem ok_root_10_6_0_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix2764 = some suffix2769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r ([0, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix2769
  | decide +kernel

theorem ok_root_10_6_0_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix2769 = some suffix2770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l ([4120798733282704322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2770
  | decide +kernel

theorem ok_root_10_6_0_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix2770 = some suffix2771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r ([4219878311329921826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2771
  | decide +kernel

theorem ok_root_10_6_0_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix2771 = some suffix2772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l ([3314655624785522174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2772
  | decide +kernel

theorem ok_root_10_6_0_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix2772 = some suffix2773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r ([3458771482624388318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2773
  | decide +kernel

theorem ok_root_10_6_0_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix2773 = some suffix2774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l ([3188555006481624390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2774
  | decide +kernel

theorem ok_root_10_6_0_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix2774 = some suffix2775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r ([3287634618938821814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2775
  | decide +kernel

theorem ok_root_10_6_0_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix2775 = some suffix2776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l ([4292788071389672586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2776
  | decide +kernel

theorem ok_root_10_6_0_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix2776 = some suffix2777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r ([4608022831001326062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2777
  | decide +kernel

theorem ok_root_10_6_0_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix2777 = some suffix2778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l ([4454064642531727218] ++ tail) = some tail from by
      intro tail
      rfl) suffix2778
  | decide +kernel

theorem ok_root_10_6_0_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix2778 = some suffix2811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix2811
  | decide +kernel

theorem ok_root_10_6_0_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix2811 = some suffix2812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l ([3472281381128889922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2812
  | decide +kernel

theorem ok_root_10_6_0_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix2812 = some suffix2813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r ([3769519935745745566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2813
  | decide +kernel

theorem ok_root_10_6_0_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix2813 = some suffix2824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l ([0, 1443, 795, 795, 795, 1443, 795, 1443, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix2824
  | decide +kernel

theorem ok_root_10_6_0_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix2824 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

theorem ok_root_10_6_0_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix2849 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l ([4315447400871368402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_10_6_0_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix2850 = some suffix2879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 21, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 3555917368040641570, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix2879
  | decide +kernel

theorem ok_root_10_6_0_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix2879 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l ([0, 4130961948696746074, 795, 615, 615, 1443, 795, 1443, 795, 615, 615, 615, 615, 615, 615, 615, 615, 1443, 795, 615, 615, 1443, 795, 1443, 795, 615, 615, 615, 615, 615, 615, 615, 615] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_10_6_0_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix2912 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 615, 795, 615, 615, 795, 795, 615, 795, 795, 795, 795, 795, 795, 795, 795, 795, 615, 795, 615, 615, 615, 795, 615, 615] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_10_6_0_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix2945 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l ([3643891932286249658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_10_6_0_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix2946 = some suffix2970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix2970
  | decide +kernel

theorem ok_root_10_6_0_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix2970 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l ([0, 3449763226213551470, 795, 1443, 795, 795, 795, 3571360063914856102, 4125303065157466906, 1443, 615, 2207088188081639422, 2459060866572169214, 1443, 795, 1443, 795, 795, 1443, 795, 1443, 795, 615, 615, 1838073897720373246, 2910022063102994810, 1443, 1443] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_10_6_0_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix2998 = some suffix3031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 615, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3031
  | decide +kernel

theorem ok_root_10_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.l suffix2754 = some suffix3031 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.l suffix2755 = some suffix3031
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2775)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_10_6_0_b2_b0
            · exact ok_root_10_6_0_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
            · exact ok_root_10_6_0_b2_b2
            · exact ok_root_10_6_0_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_10_6_0_b2_b4
            · exact ok_root_10_6_0_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_10_6_0_b2_b6
            · exact ok_root_10_6_0_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
            · exact ok_root_10_6_0_b2_b8
            · exact ok_root_10_6_0_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_6_0_b2_b10
            · exact ok_root_10_6_0_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
            · exact ok_root_10_6_0_b2_b12
            · exact ok_root_10_6_0_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2774)
            · exact ok_root_10_6_0_b2_b14
            · exact ok_root_10_6_0_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_10_6_0_b2_b16
            · exact ok_root_10_6_0_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
            · exact ok_root_10_6_0_b2_b18
            · exact ok_root_10_6_0_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
            · exact ok_root_10_6_0_b2_b20
            · exact ok_root_10_6_0_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2824)
            · exact ok_root_10_6_0_b2_b22
            · exact ok_root_10_6_0_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
            · exact ok_root_10_6_0_b2_b24
            · exact ok_root_10_6_0_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_10_6_0_b2_b26
            · exact ok_root_10_6_0_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_10_6_0_b2_b28
            · exact ok_root_10_6_0_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_10_6_0_b2_b30
            · exact ok_root_10_6_0_b2_b31

theorem ok_root_10_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.r suffix3031 = some suffix3176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.r ([0, 4354987077984663130, 3976684846279899338, 3422743445689403506, 3287635134284818970, 21, 4318957936630151770, 3643419835893783402, 3413735854930029570, 4536194712544391174, 4041190995473186822, 0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 4607593303040897686, 3761032611772571654, 3441967823098413062, 0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 3805549851985626110, 0, 795, 795, 795, 795, 795, 795, 0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 0, 0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 3933168595735171078, 0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 0, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3176
  | decide +kernel

theorem ok_root_10_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_6.l T5_0.l suffix3176 = some suffix3177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_6.l T5_0.l ([2973715658740603010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3177
  | decide +kernel

theorem ok_root_10_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_6.l T5_0.r suffix3177 = some suffix3178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_6.l T5_0.r ([2893399129839375834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3178
  | decide +kernel

theorem ok_root_10_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_6.r T5_0.l suffix3178 = some suffix3187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_6.r T5_0.l ([0, 2422944783544442534, 1847417028357806018, 17, 2134714743079987874, 1595781723440815158, 1758175622032529978, 1684354291101655030, 1801650955771461182] ++ tail) = some tail from by
      intro tail
      rfl) suffix3187
  | decide +kernel

theorem ok_root_10_6_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_6.r T5_0.r suffix3187 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_6.r T5_0.r ([0, 2109070009044653578, 2324235637971060946, 2477797829759870778, 1947529442712623242, 3832857147889162286, 2298106843379505458] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_10_6_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_6.l T5_0.l suffix3194 = some suffix3195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_6.l T5_0.l ([3996733570898647810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3195
  | decide +kernel

theorem ok_root_10_6_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_6.l T5_0.r suffix3195 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_6.l T5_0.r ([3727143837718550450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_10_6_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_6.r T5_0.l suffix3196 = some suffix3363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_6.r T5_0.l ([0, 3878804350447397866, 4355970406376082410, 4247312269105409342, 4607354162969148758, 3207360332285509630, 3432435447463608318, 3314822449301458942, 3481324252078510078, 3842810737364421910, 3135548908039966718, 3243618204782874622, 4541484408125327662, 0, 21, 4608736031645825258, 795, 3654697492428404146, 21, 3407500890661160058, 4609003926510479246, 795, 615, 3546707858478364282, 3618774248550659618, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 795, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 3244342162175565278, 4190117050384914674, 0, 3733541984617918462, 615, 615, 615, 2162412638373347326, 2405316609390874622, 615, 615, 615, 615, 615, 615, 615, 615, 615, 1874652098239987710, 3121910782842350278, 1443, 615, 615, 615, 615, 615, 1803025710160510974, 615, 615, 0, 4607962250593237814, 795, 615, 615, 4080830430750710750, 795, 2414306422517256190, 795, 615, 3877877594139660286, 615, 615, 5, 615, 2396547162169331710, 615, 795, 615, 615, 795, 795, 615, 795, 615, 615, 615, 615, 3716891583904226122, 4032354955611347526, 615, 615, 3316901132322064858, 3492611886433020274, 3492163285538155146, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 2983775498037632638, 3137179806978809478, 3190105563209215998, 4280333808118537506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3363
  | decide +kernel

theorem ok_root_10_6_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_6.r T5_0.r suffix3363 = some suffix3409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_6.r T5_0.r ([0, 3670440913078071142, 0, 795, 0, 795, 615, 795, 615, 795, 615, 21, 615, 21, 0, 795, 795, 0, 795, 795, 795, 795, 795, 3814555052566704078, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 615, 795, 795, 795, 795, 0, 795, 795, 0, 615, 3708126442752884734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3409
  | decide +kernel

theorem ok_root_10_6_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_6.l T5_0.l suffix3409 = some suffix3410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_6.l T5_0.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3410
  | decide +kernel

theorem ok_root_10_6_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_6.l T5_0.r suffix3410 = some suffix3410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_6.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3410
  | decide +kernel

theorem ok_root_10_6_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_6.r T5_0.l suffix3410 = some suffix3417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_6.r T5_0.l ([0, 1713525670220405990, 5, 1676573498014744574, 1802921063231790622, 1758341488955105214, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3417
  | decide +kernel

theorem ok_root_10_6_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_6.r T5_0.r suffix3417 = some suffix3422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_6.r T5_0.r ([0, 5, 1974269315838385246, 2136592682590411474, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3422
  | decide +kernel

theorem ok_root_10_6_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.l T4_6.l T5_0.l suffix3422 = some suffix3429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.l T4_6.l T5_0.l ([0, 3344459756729131014, 3155318059668504582, 2452951114478084102, 3317560840225997526, 3484458046844518406, 2453623483554553862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3429
  | decide +kernel

theorem ok_root_10_6_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.l T4_6.l T5_0.r suffix3429 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.l T4_6.l T5_0.r ([4056135086629371910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_10_6_0_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix3431 = some suffix3432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l ([3807670347440091398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3432
  | decide +kernel

theorem ok_root_10_6_0_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix3432 = some suffix3433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r ([3663705388512022534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3433
  | decide +kernel

theorem ok_root_10_6_0_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix3433 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l ([0, 3861722338126369734, 795, 1443, 4122491311535781098, 1443, 795, 1443, 795, 1443, 795, 1443, 1443, 1443, 795, 1443, 795, 3754128528555446726, 3924843101645337438, 3556242953052860422, 3879877474434626030, 3654978967908356894, 3691051745392480926, 1443, 3852803099734684670, 1443, 3565223635078844654, 1443, 1443] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_10_6_0_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix3462 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 3969923078375830238, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

theorem ok_root_10_6_0_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix3495 = some suffix3496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l ([2839450489096355926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3496
  | decide +kernel

theorem ok_root_10_6_0_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix3496 = some suffix3509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3509
  | decide +kernel

theorem ok_root_10_6_0_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix3509 = some suffix3523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l ([0, 795, 795, 1443, 795, 1443, 795, 795, 795, 3371173516923809798, 795, 1443, 1443, 1443] ++ tail) = some tail from by
      intro tail
      rfl) suffix3523
  | decide +kernel

theorem ok_root_10_6_0_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix3523 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_10_6_0_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix3555 = some suffix3556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l ([3492647071552250978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3556
  | decide +kernel

theorem ok_root_10_6_0_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix3556 = some suffix3557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r ([4312126931590169086] ++ tail) = some tail from by
      intro tail
      rfl) suffix3557
  | decide +kernel

theorem ok_root_10_6_0_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix3557 = some suffix3590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l ([0, 3717695110863156466, 3753750296136086674, 1443, 1443, 1443, 795, 1443, 795, 615, 615, 615, 615, 1443, 615, 615, 615, 3600926976211342270, 3636990957602452310, 1443, 3789779093180183674, 1443, 3502138055789277710, 1443, 1443, 3555890979878884426, 3582938965913834486, 615, 615, 3416481701821453198, 3452572071500018430, 1443, 615] ++ tail) = some tail from by
      intro tail
      rfl) suffix3590
  | decide +kernel

theorem ok_root_10_6_0_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix3590 = some suffix3623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 615, 795, 615, 615, 795, 795, 615, 615, 795, 795, 3825834278453105690, 795, 795, 795, 795, 795, 3618994151195145110, 795, 615, 795, 795, 795, 615, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3623
  | decide +kernel

theorem ok_root_10_6_0_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix3623 = some suffix3626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l ([0, 795, 2919956739070785230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3626
  | decide +kernel

theorem ok_root_10_6_0_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix3626 = some suffix3646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3646
  | decide +kernel

theorem ok_root_10_6_0_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix3646 = some suffix3669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l ([0, 1443, 795, 1443, 795, 795, 1443, 795, 1443, 1443, 1443, 615, 1443, 1443, 1443, 1443, 1443, 1443, 1443, 1443, 1443, 1443, 1443] ++ tail) = some tail from by
      intro tail
      rfl) suffix3669
  | decide +kernel

theorem ok_root_10_6_0_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix3669 = some suffix3702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r ([0, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 615, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795, 795] ++ tail) = some tail from by
      intro tail
      rfl) suffix3702
  | decide +kernel

theorem ok_root_10_6_0_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix3702 = some suffix3703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l ([3317446946384207878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3703
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
