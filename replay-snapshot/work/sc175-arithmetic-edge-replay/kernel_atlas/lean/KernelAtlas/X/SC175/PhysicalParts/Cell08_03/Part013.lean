import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_03.Part012

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_1.l suffix12827 = some suffix12827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12827
  | decide +kernel

theorem ok_root_9_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_1.r suffix12827 = some suffix12827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12827
  | decide +kernel

theorem ok_root_9_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_1.l suffix12827 = some suffix12831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_1.l ([0, 8143816589720210, 8125821313813378, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12831
  | decide +kernel

theorem ok_root_9_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_1.r suffix12831 = some suffix12831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_9.r T4_11.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12831
  | decide +kernel

theorem ok_root_9_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_11.v).add T5_1.v) T1_8 T2_3 T3_9 T4_11 T5_1 suffix12508 = some suffix12831 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_9 T4_11 T5_1 suffix12509 = some suffix12831
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12509)
            · exact ok_root_9_11_1_b0
            · exact ok_root_9_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b2
            · exact ok_root_9_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b4
            · exact ok_root_9_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b6
            · exact ok_root_9_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_9_11_1_b8
            · exact ok_root_9_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12524)
            · exact ok_root_9_11_1_b10
            · exact ok_root_9_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
            · exact ok_root_9_11_1_b12
            · exact ok_root_9_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
            · exact ok_root_9_11_1_b14
            · exact ok_root_9_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
            · exact ok_root_9_11_1_b16
            · exact ok_root_9_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12535)
            · exact ok_root_9_11_1_b18
            · exact ok_root_9_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
            · exact ok_root_9_11_1_b20
            · exact ok_root_9_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12536)
            · exact ok_root_9_11_1_b22
            · exact ok_root_9_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
            · exact ok_root_9_11_1_b24
            · exact ok_root_9_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12821)
            · exact ok_root_9_11_1_b26
            · exact ok_root_9_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
            · exact ok_root_9_11_1_b28
            · exact ok_root_9_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12831)
            · exact ok_root_9_11_1_b30
            · exact ok_root_9_11_1_b31

theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix12831 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix12832 = some suffix12832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12832
  | decide +kernel

theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix12832 = some suffix12835 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_11 ([0, 619670541375412970, 1227304604399729322] ++ tail) = some tail from by
      intro tail
      rfl) suffix12835
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix12182 = some suffix12835 := by
  have h12 : allH [] run_root_9_11 suffix12835 = some suffix12835 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix9973 = some suffix12835 := by
  have h12 : allH [] run_root_9 suffix12835 = some suffix12835 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix12835 = some suffix12847 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 179351116959181746, 999015002283412242, 873696181376993970, 0, 0, 1932042025357130162, 0, 17, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12847
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12847 = some suffix12849 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix12849
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_3.v) T1_8 T2_3 L3 L4 L5 suffix0 = some suffix12849 := by
  have h12 : allH [] run_root suffix12849 = some suffix12849 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
