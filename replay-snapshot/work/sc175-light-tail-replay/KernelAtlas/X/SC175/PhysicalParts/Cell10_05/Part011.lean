import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.r suffix12256 = some suffix12363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_8.r T4_6.r T5_7.r ([0, 890334591480400850, 232914839518886998, 7269047866588082, 782648190727662614, 2019008252917247998, 0, 655, 655, 1151, 655, 655, 1151, 655, 655, 655, 655, 1151, 655, 655, 1151, 655, 655, 1151, 1151, 655, 655, 1151, 655, 655, 1151, 655, 295472816301362718, 1399711158665383230, 0, 1151, 1151, 0, 1151, 1151, 1151, 7014107835529482, 1151, 1151, 1151, 1151, 655, 655, 1151, 1151, 1151, 1151, 6600803589969866, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 6635712849181162, 7949872988150690, 0, 1151, 1151, 1151, 1151, 0, 655, 655, 1151, 1151, 655, 655, 1151, 1151, 655, 655, 1151, 1151, 655, 655, 1151, 1151, 1151, 1151, 1151, 1151, 655, 1151, 1151, 1151, 1151, 1151, 655, 655, 1151, 1151, 0, 655, 655, 1151, 1151, 655, 1151, 1335023273829695486] ++ tail) = some tail from by
      intro tail
      rfl) suffix12363
  | decide +kernel

theorem ok_root_8_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_6.v).add T5_7.v) T1_10 T2_5 T3_8 T4_6 T5_7 suffix7862 = some suffix12363 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_8 T4_6 T5_7 suffix7863 = some suffix12363
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
            · exact ok_root_8_6_7_b0
            · exact ok_root_8_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7977)
            · exact ok_root_8_6_7_b2
            · exact ok_root_8_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_8_6_7_b4
            · exact ok_root_8_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_8_6_7_b6
            · exact ok_root_8_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
            · exact ok_root_8_6_7_b8
            · exact ok_root_8_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
            · exact ok_root_8_6_7_b10
            · exact ok_root_8_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
            · exact ok_root_8_6_7_b12
            · exact ok_root_8_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9320)
            · exact ok_root_8_6_7_b14
            · exact ok_root_8_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9429)
            · exact ok_root_8_6_7_b16
            · exact ok_root_8_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9434)
            · exact ok_root_8_6_7_b18
            · exact ok_root_8_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10006)
            · exact ok_root_8_6_7_b20
            · exact ok_root_8_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10171)
            · exact ok_root_8_6_7_b22
            · exact ok_root_8_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
            · exact ok_root_8_6_7_b24
            · exact ok_root_8_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_8_6_7_b26
            · exact ok_root_8_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_8_6_7_b28
            · exact ok_root_8_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12256)
            · exact ok_root_8_6_7_b30
            · exact ok_root_8_6_7_b31

theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix12363 = some suffix12367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_8 ([0, 644533712593481718, 923245901565848790, 5584579623788230] ++ tail) = some tail from by
      intro tail
      rfl) suffix12367
  | decide +kernel

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix12367 = some suffix12367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12367
  | decide +kernel

theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix12367 = some suffix12367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12367
  | decide +kernel

theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix12367 = some suffix12367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12367
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix6096 = some suffix12367 := by
  have h12 : allH [] run_root_8_6 suffix12367 = some suffix12367 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

theorem ok_root_8_7 : run_root_8 T4_7 suffix12367 = some suffix12377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([2858547429826865058, 3174199153529631754, 0, 3219981834162132738, 2760702289880856426, 2804867362378606946, 0, 1832812177576646778, 2355026368102783730, 1228679127078608046] ++ tail) = some tail from by
      intro tail
      rfl) suffix12377
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix12377 = some suffix12381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([2769032653452277754, 2948929773264189146, 1904059476335524210, 1373496736604453354] ++ tail) = some tail from by
      intro tail
      rfl) suffix12381
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix12381 = some suffix12384 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([1966841590365329978, 13, 44336713995459210] ++ tail) = some tail from by
      intro tail
      rfl) suffix12384
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix12384 = some suffix12385 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([2090941749923936990] ++ tail) = some tail from by
      intro tail
      rfl) suffix12385
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix12385 = some suffix12396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([2972380812112768470, 0, 0, 6142828030110562, 0, 364799097354038846, 1855489998252985518, 5240765083839790, 1342079366282784110, 0, 2648123609476475618] ++ tail) = some tail from by
      intro tail
      rfl) suffix12396
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3072 = some suffix12396 := by
  have h12 : allH [] run_root_8 suffix12396 = some suffix12396 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add v.v) T1_10 T2_5 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix12396 = some suffix12410 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 3616396199018209206, 3396678320623542270, 3976798982402744142, 0, 3725866682490264982, 3465220853812821454, 13, 3887847671737621822, 3897733544226864034, 0, 950267083564224502, 2224785425118145846, 2693159734196390998] ++ tail) = some tail from by
      intro tail
      rfl) suffix12410
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix12410 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([3562354068306042254, 0, 3842517835125365762, 3870290781809941250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

noncomputable def run_root_9_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_5.v).add v.v) T1_10 T2_5 T3_9 T4_5 v

theorem ok_root_9_5_0 : run_root_9_5 T5_0 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_5_1 : run_root_9_5 T5_1 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_5_2 : run_root_9_5 T5_2 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_5_3 : run_root_9_5 T5_3 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_5_4 : run_root_9_5 T5_4 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_5_5 : run_root_9_5 T5_5 suffix12415 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_9_5_6 : run_root_9_5 T5_6 suffix12415 = some suffix12494 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_6 ([0, 0, 3173879824187922450, 2281771562369662982, 3717373032282214406, 4529347881844347558, 0, 983, 983, 983, 983, 983, 983, 603, 983, 983, 983, 983, 0, 5, 4167688391724373050, 0, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 5, 5, 0, 1, 4132432843438686214, 0, 603, 603, 603, 983, 983, 603, 603, 983, 603, 603, 603, 603, 983, 3163930920845164550, 1, 0, 4446392539784245254, 4609743580045832982, 0, 983, 983, 603, 983, 983, 983, 983, 983, 983, 603, 603, 983, 4428144125787783734, 983, 103, 983, 4609524408426467390, 4501120781966644706, 4050409328125370374, 4608758426838414038] ++ tail) = some tail from by
      intro tail
      rfl) suffix12494
  | decide +kernel

theorem ok_root_9_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_5.l T5_7.l suffix12495 = some suffix12495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12495
  | decide +kernel

theorem ok_root_9_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_5.l T5_7.r suffix12495 = some suffix12495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12495
  | decide +kernel

theorem ok_root_9_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_5.r T5_7.l suffix12495 = some suffix12540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.l T4_5.r T5_7.l ([0, 2244679374564357338, 1305199464550000022, 286132504889608490, 529441234791551294, 2505263562555490310, 13, 0, 983, 983, 983, 983, 655, 983, 655, 983, 983, 983, 653936738455605414, 983, 983, 983, 983, 983, 655, 983, 655, 983, 983, 983, 983, 0, 655, 655, 655, 655, 6583555118593738, 655, 655, 655, 655, 983, 655, 1416676750390845782, 222739063636616346] ++ tail) = some tail from by
      intro tail
      rfl) suffix12540
  | decide +kernel

theorem ok_root_9_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_5.r T5_7.r suffix12540 = some suffix12542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.l T4_5.r T5_7.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12542
  | decide +kernel

theorem ok_root_9_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_5.l T5_7.l suffix12542 = some suffix12542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12542
  | decide +kernel

theorem ok_root_9_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_5.l T5_7.r suffix12542 = some suffix12542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12542
  | decide +kernel

theorem ok_root_9_5_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_5.r T5_7.l suffix12542 = some suffix12542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.l T3_9.r T4_5.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12542
  | decide +kernel

theorem ok_root_9_5_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_5.r T5_7.r suffix12542 = some suffix12542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.l T3_9.r T4_5.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12542
  | decide +kernel

theorem ok_root_9_5_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_5.l T5_7.l suffix12542 = some suffix12543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_5.l T5_7.l ([3226217201765717690] ++ tail) = some tail from by
      intro tail
      rfl) suffix12543
  | decide +kernel

theorem ok_root_9_5_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_5.l T5_7.r suffix12543 = some suffix12543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12543
  | decide +kernel

theorem ok_root_9_5_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_5.r T5_7.l suffix12543 = some suffix12694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.l T4_5.r T5_7.l ([0, 3280427170765215650, 2270988488986367978, 0, 983, 655, 983, 655, 983, 655, 655, 0, 655, 655, 655, 655, 7199366693997210, 655, 655, 655, 655, 5, 655, 1173297651694197362, 5, 5, 2848248469682920410, 5, 3887476801596822206, 2459413996463399986, 0, 983, 655, 655, 655, 983, 983, 983, 983, 655, 655, 655, 5, 983, 983, 983, 655, 655, 655, 983, 983, 983, 983, 983, 655, 655, 103, 983, 983, 983, 655, 0, 655, 655, 655, 1122416652649505686, 655, 655, 655, 655, 655, 655, 2882470887138513678, 655, 655, 655, 655, 655, 655, 655, 1459570898958565550, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 0, 983, 983, 983, 983, 983, 0, 5, 420528011014981458, 983, 86971367864759402, 983, 1150828033016977010, 3896979867182307066, 3634668111547864786, 0, 655, 655, 5, 655, 983, 655, 5, 983, 983, 5, 655, 0, 655, 655, 655, 655, 5, 3233592881738904842, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 4013207017493189630, 655, 655, 655, 655, 655, 655, 655, 5, 4076072608423425330, 655, 655, 5, 2910947189171689682] ++ tail) = some tail from by
      intro tail
      rfl) suffix12694
  | decide +kernel

theorem ok_root_9_5_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_5.r T5_7.r suffix12694 = some suffix12708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.l T4_5.r T5_7.r ([0, 564757547737459434, 1730644493834911126, 1023425420685823070, 1451808345416612974, 13, 744268214864947234, 13, 465370493636192114, 2603089027675453290, 1900870884962212442, 1162333322355690018, 1613203458948258162, 861067136504310138] ++ tail) = some tail from by
      intro tail
      rfl) suffix12708
  | decide +kernel

theorem ok_root_9_5_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_5.l T5_7.l suffix12708 = some suffix12708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12708
  | decide +kernel

theorem ok_root_9_5_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_5.l T5_7.r suffix12708 = some suffix12708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12708
  | decide +kernel

theorem ok_root_9_5_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_5.r T5_7.l suffix12708 = some suffix12709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.l T2_5.r T3_9.r T4_5.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12709
  | decide +kernel

theorem ok_root_9_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_5.r T5_7.r suffix12709 = some suffix12710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.l T2_5.r T3_9.r T4_5.r T5_7.r ([348769485177952882] ++ tail) = some tail from by
      intro tail
      rfl) suffix12710
  | decide +kernel

theorem ok_root_9_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_5.l T5_7.l suffix12710 = some suffix12710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12710
  | decide +kernel

theorem ok_root_9_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_5.l T5_7.r suffix12710 = some suffix12710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12710
  | decide +kernel

theorem ok_root_9_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_5.r T5_7.l suffix12710 = some suffix12746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.l T4_5.r T5_7.l ([0, 1497221706680430598, 87200066610999422, 2640361879203168262, 0, 983, 1288785518535241734, 603, 603, 983, 983, 983, 1973156482630172678, 603, 603, 983, 1937294768403734534, 983, 983, 603, 603, 983, 1, 603, 2252379350381715462, 603, 103, 983, 983, 816286227298971942, 1318322970603597830, 546426491608625238, 2514515682338127878, 1586225154939351046, 1, 1469540471242027014] ++ tail) = some tail from by
      intro tail
      rfl) suffix12746
  | decide +kernel

theorem ok_root_9_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_5.r T5_7.r suffix12746 = some suffix12747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.l T4_5.r T5_7.r ([113825840532378494] ++ tail) = some tail from by
      intro tail
      rfl) suffix12747
  | decide +kernel

theorem ok_root_9_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_5.l T5_7.l suffix12747 = some suffix12747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12747
  | decide +kernel

theorem ok_root_9_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_5.l T5_7.r suffix12747 = some suffix12747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12747
  | decide +kernel

theorem ok_root_9_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_5.r T5_7.l suffix12747 = some suffix12748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.l T3_9.r T4_5.r T5_7.l ([1714089191381639174] ++ tail) = some tail from by
      intro tail
      rfl) suffix12748
  | decide +kernel

theorem ok_root_9_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_5.r T5_7.r suffix12748 = some suffix12748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.l T3_9.r T4_5.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12748
  | decide +kernel

theorem ok_root_9_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_5.l T5_7.l suffix12748 = some suffix12748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12748
  | decide +kernel

theorem ok_root_9_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_5.l T5_7.r suffix12748 = some suffix12748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12748
  | decide +kernel

theorem ok_root_9_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_5.r T5_7.l suffix12748 = some suffix12914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_5.r T5_7.l ([0, 3698034882666242054, 2666139465996476726, 0, 983, 655, 103, 103, 983, 983, 103, 103, 983, 103, 103, 103, 983, 3662058153594716582, 103, 103, 3517978038222364742, 103, 103, 103, 983, 2846827842608914438, 103, 103, 103, 103, 103, 103, 4004595101259350414, 103, 103, 103, 0, 655, 655, 103, 655, 1900835246495817734, 13, 103, 655, 655, 655, 103, 103, 2900528287004475622, 655, 103, 103, 655, 655, 103, 103, 2189100454882623494, 103, 103, 103, 655, 103, 103, 103, 2269822312367439990, 103, 103, 0, 983, 983, 983, 103, 983, 103, 103, 103, 983, 0, 983, 446753563351659062, 2819604274149810326, 103, 1198318140106064222, 2342425358795513910, 1076896872027504934, 103, 788525758337847302, 103, 103, 103, 1567577781916565510, 4382537465798587278, 3490297510643115098, 0, 4608336403334943858, 655, 103, 103, 5, 4292746261033612150, 103, 103, 5, 4608112145954403642, 4608995577164928850, 103, 5, 983, 103, 4400929056926659366, 103, 103, 103, 103, 103, 103, 4373713996655481866, 103, 103, 4409857151473554414, 103, 103, 0, 655, 655, 103, 103, 3697884640474006238, 655, 103, 103, 655, 655, 103, 655, 4292552764166894714, 3778782256459490302, 103, 103, 103, 655, 103, 103, 103, 3008447333250671022, 103, 103, 3995095355154981806, 655, 103, 103, 4013224120053515150, 3580571104887415598, 103, 103, 4050409748804146474, 1861763010213721306, 3360703989206188038, 2405062199608991750, 3171988237113442310, 2198538645490049030, 4157603087840780966, 3341678297914966838, 4076956220635550222, 3225033420066693734] ++ tail) = some tail from by
      intro tail
      rfl) suffix12914
  | decide +kernel

theorem ok_root_9_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_5.r T5_7.r suffix12914 = some suffix12929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_5.r T5_7.r ([0, 995717728875250946, 581465727684200050, 716951948907603042, 2648124568834336162, 2188757655782876906, 1522225125341202362, 1846493438977344978, 1067546624707880738, 1477189146789266086, 1049523430718763278, 2404929974267200778, 1882512640503645754, 2206771934604084158, 1522225031309362514] ++ tail) = some tail from by
      intro tail
      rfl) suffix12929
  | decide +kernel

theorem ok_root_9_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_5.l T5_7.l suffix12929 = some suffix12929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_5.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12929
  | decide +kernel

theorem ok_root_9_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_5.l T5_7.r suffix12929 = some suffix12929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_5.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12929
  | decide +kernel

theorem ok_root_9_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_5.r T5_7.l suffix12929 = some suffix12933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_5.r T5_7.l ([0, 1352438884295589958, 3045558517860766670, 3036348505956565430] ++ tail) = some tail from by
      intro tail
      rfl) suffix12933
  | decide +kernel

theorem ok_root_9_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_5.r T5_7.r suffix12933 = some suffix12936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_5.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_5.r T5_7.r ([0, 1513842793105302802, 1900738575706546766] ++ tail) = some tail from by
      intro tail
      rfl) suffix12936
  | decide +kernel

theorem ok_root_9_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_5.v).add T5_7.v) T1_10 T2_5 T3_9 T4_5 T5_7 suffix12494 = some suffix12936 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_9 T4_5 T5_7 suffix12495 = some suffix12936
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12710)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
            · exact ok_root_9_5_7_b0
            · exact ok_root_9_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12540)
            · exact ok_root_9_5_7_b2
            · exact ok_root_9_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_9_5_7_b4
            · exact ok_root_9_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_9_5_7_b6
            · exact ok_root_9_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12543)
            · exact ok_root_9_5_7_b8
            · exact ok_root_9_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_9_5_7_b10
            · exact ok_root_9_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
            · exact ok_root_9_5_7_b12
            · exact ok_root_9_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12709)
            · exact ok_root_9_5_7_b14
            · exact ok_root_9_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12710)
            · exact ok_root_9_5_7_b16
            · exact ok_root_9_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12746)
            · exact ok_root_9_5_7_b18
            · exact ok_root_9_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12747)
            · exact ok_root_9_5_7_b20
            · exact ok_root_9_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
            · exact ok_root_9_5_7_b22
            · exact ok_root_9_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
            · exact ok_root_9_5_7_b24
            · exact ok_root_9_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12914)
            · exact ok_root_9_5_7_b26
            · exact ok_root_9_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12929)
            · exact ok_root_9_5_7_b28
            · exact ok_root_9_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12933)
            · exact ok_root_9_5_7_b30
            · exact ok_root_9_5_7_b31

theorem ok_root_9_5_8 : run_root_9_5 T5_8 suffix12936 = some suffix12939 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_8 ([0, 311196973214182710, 887217380170975938] ++ tail) = some tail from by
      intro tail
      rfl) suffix12939
  | decide +kernel

theorem ok_root_9_5_9 : run_root_9_5 T5_9 suffix12939 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_9 ([1067361252623396558] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_5_10 : run_root_9_5 T5_10 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_5_11 : run_root_9_5 T5_11 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix12415 = some suffix12940 := by
  have h12 : allH [] run_root_9_5 suffix12940 = some suffix12940 := rfl
  have h11 := prepend (f := run_root_9_5) ok_root_9_5_11 h12
  have h10 := prepend (f := run_root_9_5) ok_root_9_5_10 h11
  have h9 := prepend (f := run_root_9_5) ok_root_9_5_9 h10
  have h8 := prepend (f := run_root_9_5) ok_root_9_5_8 h9
  have h7 := prepend (f := run_root_9_5) ok_root_9_5_7 h8
  have h6 := prepend (f := run_root_9_5) ok_root_9_5_6 h7
  have h5 := prepend (f := run_root_9_5) ok_root_9_5_5 h6
  have h4 := prepend (f := run_root_9_5) ok_root_9_5_4 h5
  have h3 := prepend (f := run_root_9_5) ok_root_9_5_3 h4
  have h2 := prepend (f := run_root_9_5) ok_root_9_5_2 h3
  have h1 := prepend (f := run_root_9_5) ok_root_9_5_1 h2
  have h0 := prepend (f := run_root_9_5) ok_root_9_5_0 h1
  exact h0

noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_6.v).add v.v) T1_10 T2_5 T3_9 T4_6 v

theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix12940 = some suffix12940 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12940
  | decide +kernel

theorem ok_root_9_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_6.l suffix12941 = some suffix12941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12941
  | decide +kernel

theorem ok_root_9_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_6.r suffix12941 = some suffix12979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.l T4_6.l T5_6.r ([0, 2679543294689844278, 0, 983, 603, 983, 983, 1562667981721667714, 4404271114470037018, 0, 983, 983, 983, 983, 983, 983, 983, 983, 603, 603, 983, 603, 983, 983, 983, 603, 983, 603, 983, 983, 0, 983, 983, 983, 983, 983, 983, 2949855902070895898] ++ tail) = some tail from by
      intro tail
      rfl) suffix12979
  | decide +kernel

theorem ok_root_9_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_6.l suffix12979 = some suffix12979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12979
  | decide +kernel

theorem ok_root_9_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_6.r suffix12979 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.l T4_6.r T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_9_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_6.l suffix12980 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_9_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_6.r suffix12980 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.r T4_6.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_9_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_6.l suffix12980 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_9_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_6.r suffix12980 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_9.r T4_6.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_9_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_6.l suffix12980 = some suffix12980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12980
  | decide +kernel

theorem ok_root_9_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_6.r suffix12980 = some suffix13009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.l T4_6.l T5_6.r ([0, 3327181414431988750, 4133228192850778306, 0, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 983, 3530818779875605686, 2116689787271546274, 3427174583709473798, 3844553828800141914, 3818283725028859038] ++ tail) = some tail from by
      intro tail
      rfl) suffix13009
  | decide +kernel

theorem ok_root_9_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_6.l suffix13009 = some suffix13009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13009
  | decide +kernel

theorem ok_root_9_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_6.r suffix13009 = some suffix13010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.l T4_6.r T5_6.r ([3247091994703019118] ++ tail) = some tail from by
      intro tail
      rfl) suffix13010
  | decide +kernel

theorem ok_root_9_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_6.l suffix13010 = some suffix13010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13010
  | decide +kernel

theorem ok_root_9_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_6.r suffix13010 = some suffix13010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.r T4_6.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13010
  | decide +kernel

theorem ok_root_9_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_6.l suffix13010 = some suffix13010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.l.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13010
  | decide +kernel

theorem ok_root_9_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_6.r suffix13010 = some suffix13010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_6.r.v) T1_10.l T2_5.r T3_9.r T4_6.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13010
  | decide +kernel

theorem ok_root_9_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_9.l T4_6.l T5_6.l suffix13010 = some suffix13011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_6.l.v) T1_10.r T2_5.l T3_9.l T4_6.l T5_6.l ([3629089038140252166] ++ tail) = some tail from by
      intro tail
      rfl) suffix13011
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
