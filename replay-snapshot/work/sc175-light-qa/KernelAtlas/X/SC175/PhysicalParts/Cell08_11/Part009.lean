import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_11.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_7.v) T1_8 T2_11 T3_10 T4_5 T5_7 suffix6848 = some suffix11567 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_5 T5_7 suffix6849 = some suffix11567
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
            · exact ok_root_10_5_7_b0
            · exact ok_root_10_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_10_5_7_b2
            · exact ok_root_10_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
            · exact ok_root_10_5_7_b4
            · exact ok_root_10_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7421)
            · exact ok_root_10_5_7_b6
            · exact ok_root_10_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
            · exact ok_root_10_5_7_b8
            · exact ok_root_10_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
            · exact ok_root_10_5_7_b10
            · exact ok_root_10_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
            · exact ok_root_10_5_7_b12
            · exact ok_root_10_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_10_5_7_b14
            · exact ok_root_10_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_10_5_7_b16
            · exact ok_root_10_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
            · exact ok_root_10_5_7_b18
            · exact ok_root_10_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
            · exact ok_root_10_5_7_b20
            · exact ok_root_10_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
            · exact ok_root_10_5_7_b22
            · exact ok_root_10_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
            · exact ok_root_10_5_7_b24
            · exact ok_root_10_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10565)
            · exact ok_root_10_5_7_b26
            · exact ok_root_10_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10917)
            · exact ok_root_10_5_7_b28
            · exact ok_root_10_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11435)
            · exact ok_root_10_5_7_b30
            · exact ok_root_10_5_7_b31

theorem ok_root_10_5_8 : run_root_10_5 T5_8 suffix11567 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_8 ([0, 5224027561586334, 6476177597107178] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_5_9 : run_root_10_5 T5_9 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_5_10 : run_root_10_5 T5_10 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_5_11 : run_root_10_5 T5_11 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix884 = some suffix11570 := by
  have h12 : allH [] run_root_10_5 suffix11570 = some suffix11570 := rfl
  have h11 := prepend (f := run_root_10_5) ok_root_10_5_11 h12
  have h10 := prepend (f := run_root_10_5) ok_root_10_5_10 h11
  have h9 := prepend (f := run_root_10_5) ok_root_10_5_9 h10
  have h8 := prepend (f := run_root_10_5) ok_root_10_5_8 h9
  have h7 := prepend (f := run_root_10_5) ok_root_10_5_7 h8
  have h6 := prepend (f := run_root_10_5) ok_root_10_5_6 h7
  have h5 := prepend (f := run_root_10_5) ok_root_10_5_5 h6
  have h4 := prepend (f := run_root_10_5) ok_root_10_5_4 h5
  have h3 := prepend (f := run_root_10_5) ok_root_10_5_3 h4
  have h2 := prepend (f := run_root_10_5) ok_root_10_5_2 h3
  have h1 := prepend (f := run_root_10_5) ok_root_10_5_1 h2
  have h0 := prepend (f := run_root_10_5) ok_root_10_5_0 h1
  exact h0

noncomputable def run_root_10_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_6.v).add v.v) T1_8 T2_11 T3_10 T4_6 v

theorem ok_root_10_6_0 : run_root_10_6 T5_0 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_6_1 : run_root_10_6 T5_1 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_6_2 : run_root_10_6 T5_2 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_6_3 : run_root_10_6 T5_3 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_6_4 : run_root_10_6 T5_4 suffix11570 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_10_6_5 : run_root_10_6 T5_5 suffix11570 = some suffix11571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11571
  | decide +kernel

theorem ok_root_10_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_6.l suffix11572 = some suffix11579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_6.l ([0, 4087943259551176226, 3828056849937823018, 17, 4331388293213066858, 3620890888732206682, 3467769248340386890] ++ tail) = some tail from by
      intro tail
      rfl) suffix11579
  | decide +kernel

theorem ok_root_10_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_6.r suffix11579 = some suffix11740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_6.r ([0, 5, 5, 3719161459519789010, 0, 415, 415, 415, 415, 415, 415, 3934539719475467794, 5, 0, 415, 17, 415, 17, 415, 415, 415, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 3900035777169463018, 5, 3880223505869969426, 3609409428765284650, 4098236925989624234, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 3981072898080119562, 3398644637559168110, 4132874058846967386, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 5, 0, 4611553402751938910, 415, 415, 17, 415, 415, 17, 415, 415, 17, 415, 17, 4368288413586772502, 415, 415, 2904819286371795822, 415, 3075955909019436322, 4035030759945445798, 415, 4431163058307936998, 17, 415, 17, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 3611884092960528418, 3494130925204150978] ++ tail) = some tail from by
      intro tail
      rfl) suffix11740
  | decide +kernel

theorem ok_root_10_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_6.l suffix11740 = some suffix11740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11740
  | decide +kernel

theorem ok_root_10_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_6.r suffix11740 = some suffix11741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_6.r ([3291231327805774458] ++ tail) = some tail from by
      intro tail
      rfl) suffix11741
  | decide +kernel

theorem ok_root_10_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_6.l suffix11741 = some suffix11745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_6.l ([0, 2283320670746699370, 2210999142194210690, 2238285232198337930] ++ tail) = some tail from by
      intro tail
      rfl) suffix11745
  | decide +kernel

theorem ok_root_10_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_6.r suffix11745 = some suffix11832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_6.r ([0, 1922531272201496762, 1544022725520476538, 2044631038102242758, 1364587370712287054, 17, 1688713527358868082, 629672723890026842, 2710947080550029394, 0, 415, 415, 415, 415, 692138178529466866, 415, 415, 415, 779, 415, 415, 415, 415, 13, 415, 13, 13, 1849695224006437902, 13, 1115406174774336218, 0, 17, 415, 17, 17, 17, 17, 17, 1832961471801619642, 1400615418191336962, 1562744961759704722, 17, 927235805640914762, 17, 17, 1679839230474777786, 17, 17, 17, 0, 415, 415, 415, 415, 415, 415, 764692751479298282, 415, 415, 415, 415, 415, 415, 415, 17, 415, 415, 415, 415, 415, 415, 415, 13, 415, 415, 415, 415, 415, 415, 415, 783111830036805594, 415, 2013078252874811642, 1598210525993921282, 1192807394811836506, 800615995532646890, 1151887970256771674] ++ tail) = some tail from by
      intro tail
      rfl) suffix11832
  | decide +kernel

theorem ok_root_10_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_6.l suffix11832 = some suffix11832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11832
  | decide +kernel

theorem ok_root_10_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_6.r suffix11832 = some suffix11833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_6.r ([2345843248802073394] ++ tail) = some tail from by
      intro tail
      rfl) suffix11833
  | decide +kernel

theorem ok_root_10_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_6.l suffix11833 = some suffix11834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_6.l ([3918129838024397834] ++ tail) = some tail from by
      intro tail
      rfl) suffix11834
  | decide +kernel

theorem ok_root_10_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_6.r suffix11834 = some suffix11889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_6.r ([0, 4196215119740408830, 3799308817330607602, 17, 0, 415, 415, 415, 415, 415, 415, 415, 415, 3463020114620716730, 17, 4520848272121664478, 3970604009709901354, 3871647671060010874, 3265107806140294110, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 17, 415, 415, 415, 17, 415, 3319150666577159714, 3229078708632090618, 4331715006316942214, 2769712216463328198, 2850776657467770386] ++ tail) = some tail from by
      intro tail
      rfl) suffix11889
  | decide +kernel

theorem ok_root_10_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_6.l suffix11889 = some suffix11889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11889
  | decide +kernel

theorem ok_root_10_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_6.r suffix11889 = some suffix11890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_6.r ([3012765000486886146] ++ tail) = some tail from by
      intro tail
      rfl) suffix11890
  | decide +kernel

theorem ok_root_10_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_6.l suffix11890 = some suffix11891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_6.l ([2382400635282154754] ++ tail) = some tail from by
      intro tail
      rfl) suffix11891
  | decide +kernel

theorem ok_root_10_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_6.r suffix11891 = some suffix11937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_6.r ([0, 17, 0, 415, 415, 415, 415, 17, 81016421319964554, 17, 1823954504491480418, 0, 415, 415, 415, 415, 17, 415, 415, 415, 415, 415, 415, 415, 415, 415, 17, 415, 17, 415, 17, 415, 415, 415, 415, 0, 415, 17, 415, 415, 415, 17, 368938934039681162, 819140567018011010, 1256501325063189882, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix11937
  | decide +kernel

theorem ok_root_10_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_6.l suffix11937 = some suffix11937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11937
  | decide +kernel

theorem ok_root_10_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_6.r suffix11937 = some suffix11938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_6.r ([1616788157647186794] ++ tail) = some tail from by
      intro tail
      rfl) suffix11938
  | decide +kernel

theorem ok_root_10_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_6.l suffix11938 = some suffix11939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_6.l ([4044228776082926010] ++ tail) = some tail from by
      intro tail
      rfl) suffix11939
  | decide +kernel

theorem ok_root_10_6_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_6.r suffix11939 = some suffix12104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_6.r ([0, 4087494581304694986, 3726423793908849146, 3900113004570532746, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 779, 779, 779, 779, 779, 415, 3960848537301817802, 415, 779, 415, 779, 415, 3520548577921359870, 4439382749966505674, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1399, 3915320660234082274, 1399, 415, 1399, 415, 1399, 1399, 1399, 415, 1399, 415, 3862297085025982826, 0, 4152036264772612806, 415, 4611069428698829986, 2868790386181465038, 779, 2967869328883574162, 1399, 1399, 1399, 2886805085204472574, 1399, 2913826528349660234, 1399, 779, 1399, 779, 779, 2895811580126365178, 1399, 1399, 1399, 1399, 1399, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1399, 415, 415, 415, 779, 415, 415, 415, 1399, 415, 415, 415, 1399, 415, 3436243320510474554, 3629897679452355982, 3906479723273788202, 3467309923037948998, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 4313338898354223018, 4195379005370669442, 3327972262763595898, 0, 779, 779, 1399, 1399, 779, 779, 779, 779, 1399, 1399, 1399, 1399, 779, 415, 1399, 779, 779, 779, 779, 779, 779, 1399, 1399, 1399, 779, 779, 779, 779, 3336978521419804278] ++ tail) = some tail from by
      intro tail
      rfl) suffix12104
  | decide +kernel

theorem ok_root_10_6_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_6.l suffix12104 = some suffix12104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12104
  | decide +kernel

theorem ok_root_10_6_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_6.r suffix12104 = some suffix12105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_6.r ([3638904518164528822] ++ tail) = some tail from by
      intro tail
      rfl) suffix12105
  | decide +kernel

theorem ok_root_10_6_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_6.l suffix12105 = some suffix12106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_6.l ([3656918556448171626] ++ tail) = some tail from by
      intro tail
      rfl) suffix12106
  | decide +kernel

theorem ok_root_10_6_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_6.r suffix12106 = some suffix12240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_6.r ([0, 3255271306296867146, 0, 779, 415, 779, 415, 415, 779, 415, 779, 415, 779, 779, 779, 779, 779, 415, 779, 779, 779, 779, 779, 13, 13, 13, 0, 1850975784336315650, 779, 1553737633580562154, 13, 779, 13, 17, 1697853534415353098, 1787925458201228698, 1080631103431112258, 17, 779, 779, 779, 779, 779, 2058141774952871002, 779, 1814946978572211674, 779, 13, 0, 415, 415, 415, 415, 779, 415, 13, 415, 415, 415, 415, 415, 810027986362300346, 415, 846135793557698578, 415, 779, 415, 779, 415, 779, 415, 779, 779, 779, 415, 1399, 415, 779, 415, 779, 415, 2030811176231651754, 2625422667008646394, 1363794646927907050, 1016652438053567050, 13, 13, 0, 779, 779, 779, 779, 779, 779, 779, 779, 13, 1967672820342520114, 0, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 779, 1777923502153616290, 13, 1228207271196441242, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix12240
  | decide +kernel

theorem ok_root_10_6_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_6.l suffix12240 = some suffix12240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12240
  | decide +kernel

theorem ok_root_10_6_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_6.r suffix12240 = some suffix12241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_6.r ([2228309853429050298] ++ tail) = some tail from by
      intro tail
      rfl) suffix12241
  | decide +kernel

theorem ok_root_10_6_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_6.l suffix12241 = some suffix12241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12241
  | decide +kernel

theorem ok_root_10_6_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_6.r suffix12241 = some suffix12320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_6.r ([0, 4187511144154002730, 4259080770255066778, 4142180341659998242, 3220071525971346698, 0, 415, 415, 415, 415, 415, 415, 415, 415, 1399, 415, 3755605229959430902, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 1399, 1399, 415, 1399, 415, 3202012820570670898, 3066948674884340026, 3944281760292640018, 2760643126327616794, 2760590006171920178, 4160071697611315074, 3075586721591821938, 0, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 727, 1399, 1399, 1399, 1399, 2913483016479099386, 9, 2733234259952477834, 2715210781882017810] ++ tail) = some tail from by
      intro tail
      rfl) suffix12320
  | decide +kernel

theorem ok_root_10_6_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_6.l suffix12320 = some suffix12320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12320
  | decide +kernel

theorem ok_root_10_6_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_6.r suffix12320 = some suffix12321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_6.r ([2841390341147675734] ++ tail) = some tail from by
      intro tail
      rfl) suffix12321
  | decide +kernel

theorem ok_root_10_6_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_6.l suffix12321 = some suffix12322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_6.l ([2463464955109898138] ++ tail) = some tail from by
      intro tail
      rfl) suffix12322
  | decide +kernel

theorem ok_root_10_6_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_6.r suffix12322 = some suffix12407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_6.r ([0, 1905019074123109970, 0, 415, 415, 415, 415, 918422515225720434, 415, 17, 415, 1027, 415, 17, 415, 17, 415, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 415, 1399, 1027, 17, 1399, 2013105181644830730, 2337364759115336158, 1125754777116743538, 683988597631473962, 1026139023967017458, 1373594683107055210, 1517709574754449434, 594304045082998682, 17, 2031119674375542578, 0, 779, 779, 1399, 1399, 779, 779, 1399, 779, 1399, 1027, 1399, 1399, 1399, 1027, 1399, 1399, 779, 779, 1399, 779, 779, 779, 779, 779, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1399, 1607604752172268218, 1373294426771486754, 981067843187284394, 1246692260254833226, 1562745699567163202, 1670831789934205154, 855451147488458810, 981586812130425218] ++ tail) = some tail from by
      intro tail
      rfl) suffix12407
  | decide +kernel

theorem ok_root_10_6_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_6.l suffix12407 = some suffix12407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12407
  | decide +kernel

theorem ok_root_10_6_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_6.r suffix12407 = some suffix12408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_6.r ([2549033928356293110] ++ tail) = some tail from by
      intro tail
      rfl) suffix12408
  | decide +kernel

theorem ok_root_10_6_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_6.v).add T5_6.v) T1_8 T2_11 T3_10 T4_6 T5_6 suffix11571 = some suffix12408 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_6 T5_6 suffix11572 = some suffix12408
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11833)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
            · exact ok_root_10_6_6_b0
            · exact ok_root_10_6_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11740)
            · exact ok_root_10_6_6_b2
            · exact ok_root_10_6_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11745)
            · exact ok_root_10_6_6_b4
            · exact ok_root_10_6_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11832)
            · exact ok_root_10_6_6_b6
            · exact ok_root_10_6_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11834)
            · exact ok_root_10_6_6_b8
            · exact ok_root_10_6_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11889)
            · exact ok_root_10_6_6_b10
            · exact ok_root_10_6_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11891)
            · exact ok_root_10_6_6_b12
            · exact ok_root_10_6_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11937)
            · exact ok_root_10_6_6_b14
            · exact ok_root_10_6_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11939)
            · exact ok_root_10_6_6_b16
            · exact ok_root_10_6_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12104)
            · exact ok_root_10_6_6_b18
            · exact ok_root_10_6_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12106)
            · exact ok_root_10_6_6_b20
            · exact ok_root_10_6_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12240)
            · exact ok_root_10_6_6_b22
            · exact ok_root_10_6_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
            · exact ok_root_10_6_6_b24
            · exact ok_root_10_6_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12320)
            · exact ok_root_10_6_6_b26
            · exact ok_root_10_6_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12322)
            · exact ok_root_10_6_6_b28
            · exact ok_root_10_6_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12407)
            · exact ok_root_10_6_6_b30
            · exact ok_root_10_6_6_b31

theorem ok_root_10_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_7.l suffix12409 = some suffix12472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_7.l ([0, 3028057482695023434, 5, 0, 415, 415, 415, 415, 415, 415, 415, 5, 5, 1943511003228544874, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 5, 5, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1024799524138262418, 1948973646462590758] ++ tail) = some tail from by
      intro tail
      rfl) suffix12472
  | decide +kernel

theorem ok_root_10_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_7.r suffix12472 = some suffix12473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_7.r ([1141295091793760254] ++ tail) = some tail from by
      intro tail
      rfl) suffix12473
  | decide +kernel

theorem ok_root_10_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_7.l suffix12473 = some suffix12474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_7.l ([2939462846464924314] ++ tail) = some tail from by
      intro tail
      rfl) suffix12474
  | decide +kernel

theorem ok_root_10_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_7.r suffix12474 = some suffix12474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12474
  | decide +kernel

theorem ok_root_10_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_7.l suffix12474 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_7.l ([0, 0, 415, 415, 1042354623041908446, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 0, 415, 415, 415, 415, 1197623549108428614, 358827825789713290, 809275749280496538] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_10_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_7.r suffix12514 = some suffix12514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12514
  | decide +kernel

theorem ok_root_10_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_7.l suffix12514 = some suffix12515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_7.l ([1742440063864958182] ++ tail) = some tail from by
      intro tail
      rfl) suffix12515
  | decide +kernel

theorem ok_root_10_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_7.r suffix12515 = some suffix12515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12515
  | decide +kernel

theorem ok_root_10_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_7.l suffix12515 = some suffix12660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_7.l ([0, 5, 5, 977142957255694562, 552969097093061366, 5, 3628216209515746738, 2544533013283681214, 2012316678448223938, 2832762964061271658, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1335905474486214078, 5, 5, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1661671790063131978, 1106867229837762374, 3790557030670931410, 872928396072459158, 3673568692739774274, 5, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 3539626331259101830, 1027, 1027, 1027, 1027, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 3719761932577133278, 1027, 1027, 1027, 1027, 1594272298083969518, 1796934603131550450] ++ tail) = some tail from by
      intro tail
      rfl) suffix12660
  | decide +kernel

theorem ok_root_10_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_7.r suffix12660 = some suffix12666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_7.r ([0, 5, 128737988795441002, 3199687892548982882, 97886417694235902, 1273443967060417822] ++ tail) = some tail from by
      intro tail
      rfl) suffix12666
  | decide +kernel

theorem ok_root_10_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_7.l suffix12666 = some suffix12667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_7.l ([2345687242132953978] ++ tail) = some tail from by
      intro tail
      rfl) suffix12667
  | decide +kernel

theorem ok_root_10_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_7.r suffix12667 = some suffix12668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_7.r ([1921953396999330698] ++ tail) = some tail from by
      intro tail
      rfl) suffix12668
  | decide +kernel

theorem ok_root_10_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_7.l suffix12668 = some suffix12780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_7.l ([0, 594472624668133218, 8353934691629486, 756600852686465698, 8150016530725226, 882703519609624034, 21, 17, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1229479543975852902, 202359728280444782, 8105769643637306, 7494836566940458, 395476746905393882, 7767042937142286, 0, 415, 415, 415, 415, 1027, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 1027, 1027, 1027, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1027, 1027, 415, 1027, 1027, 1027, 0, 415, 415, 415, 17, 481882770273655622, 8431697154414746, 21, 8703894875961802, 8079750538590866] ++ tail) = some tail from by
      intro tail
      rfl) suffix12780
  | decide +kernel

theorem ok_root_10_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_7.r suffix12780 = some suffix12784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_7.r ([0, 6703785752333614, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix12784
  | decide +kernel

theorem ok_root_10_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_7.l suffix12784 = some suffix12785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_7.l ([648514504352443614] ++ tail) = some tail from by
      intro tail
      rfl) suffix12785
  | decide +kernel

theorem ok_root_10_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_7.r suffix12785 = some suffix12786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_7.r ([8608156152073518] ++ tail) = some tail from by
      intro tail
      rfl) suffix12786
  | decide +kernel

theorem ok_root_10_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_7.l suffix12786 = some suffix12983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_7.l ([0, 3518651324101040834, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 2612146894969167870, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 5, 415, 415, 415, 415, 3464555523855096402, 3582458182263380514, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 3083234144688283622, 2685580896358195198, 3626460560817658886, 0, 779, 779, 2990397208295538102, 779, 415, 779, 779, 2873303454766972406, 779, 779, 2423083301864624126, 0, 3806891127345256642, 3761696664050473378, 3626161936288193162, 3752821354559183290, 3960295101019723754, 727, 727, 415, 1399, 3761758185145244082, 3779658285959879146, 3626047569907423986, 3978309542394992650, 727, 727, 727, 3978423719637817562, 3779711002354915850, 3572338423840643978, 3735562891147877218, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 779, 3242598881745387014, 3626284518631021902, 1, 779, 779, 779, 779, 727, 727, 1399, 3590123866241899814, 727, 727, 779, 1399, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 727, 1873503246997942174, 727, 727, 727, 727, 727, 727, 2794924160891072510, 2451428444447207422] ++ tail) = some tail from by
      intro tail
      rfl) suffix12983
  | decide +kernel

theorem ok_root_10_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_7.r suffix12983 = some suffix12986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_7.r ([0, 2386914532296826774, 2242798931577712598] ++ tail) = some tail from by
      intro tail
      rfl) suffix12986
  | decide +kernel

theorem ok_root_10_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_7.l suffix12986 = some suffix12987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_7.l ([3101846737443102278] ++ tail) = some tail from by
      intro tail
      rfl) suffix12987
  | decide +kernel

theorem ok_root_10_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_7.r suffix12987 = some suffix12987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12987
  | decide +kernel

theorem ok_root_10_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_7.l suffix12987 = some suffix13138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_7.l ([0, 0, 415, 415, 415, 415, 415, 415, 415, 779, 415, 415, 415, 415, 415, 779, 1032349419601145854, 1551657204428803574, 943724031359876206, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 1895012927242203134, 853440932747022190, 628920657970224066, 205072119996448078, 980306981870132154, 628621590975036654, 2618495744765009886, 1140435638624767998, 13, 0, 415, 415, 415, 415, 779, 415, 779, 415, 415, 415, 415, 415, 415, 415, 415, 415, 779, 779, 779, 779, 779, 779, 779, 779, 779, 727, 779, 779, 779, 779, 779, 779, 0, 415, 415, 415, 415, 239504427108999110, 415, 415, 415, 415, 415, 415, 415, 415, 415, 779, 1, 779, 779, 356633201708818334, 779, 727, 727, 415, 1, 779, 267066984208359070, 779, 393317307238604366, 2542919957337141246, 1096582535756779254, 899031082345159658, 529234535967677774, 13, 871745601966267622] ++ tail) = some tail from by
      intro tail
      rfl) suffix13138
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
