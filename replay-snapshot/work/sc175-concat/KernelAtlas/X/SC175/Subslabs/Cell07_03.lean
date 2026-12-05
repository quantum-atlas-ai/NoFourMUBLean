import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_3.v).add v.v) T1_7 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix5 = some suffix50 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add v.v) T1_7 T2_3 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix50 = some suffix83 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_3 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix83 = some suffix83 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix83 = some suffix90 := by decide +kernel

private theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_6.l suffix91 = some suffix104 := by decide +kernel

private theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_6.r suffix104 = some suffix123 := by decide +kernel

private theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_6.l suffix123 = some suffix127 := by decide +kernel

private theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_6.r suffix127 = some suffix144 := by decide +kernel

private theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_6.l suffix144 = some suffix145 := by decide +kernel

private theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_6.r suffix145 = some suffix156 := by decide +kernel

private theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_6.l suffix156 = some suffix157 := by decide +kernel

private theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_6.r suffix157 = some suffix201 := by decide +kernel

private theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_6.l suffix201 = some suffix296 := by decide +kernel

private theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_6.r suffix296 = some suffix518 := by decide +kernel

private theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.l suffix518 = some suffix540 := by decide +kernel

private theorem ok_root_2_3_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l suffix541 = some suffix542 := by decide +kernel

private theorem ok_root_2_3_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_2_3_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_2_3_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r suffix544 = some suffix545 := by decide +kernel

private theorem ok_root_2_3_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l suffix545 = some suffix578 := by decide +kernel

private theorem ok_root_2_3_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r suffix578 = some suffix611 := by decide +kernel

private theorem ok_root_2_3_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l suffix611 = some suffix634 := by decide +kernel

private theorem ok_root_2_3_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r suffix634 = some suffix665 := by decide +kernel

private theorem ok_root_2_3_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_2_3_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r suffix666 = some suffix667 := by decide +kernel

private theorem ok_root_2_3_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l suffix667 = some suffix668 := by decide +kernel

private theorem ok_root_2_3_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_2_3_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l suffix669 = some suffix701 := by decide +kernel

private theorem ok_root_2_3_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r suffix701 = some suffix734 := by decide +kernel

private theorem ok_root_2_3_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l suffix734 = some suffix752 := by decide +kernel

private theorem ok_root_2_3_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r suffix752 = some suffix785 := by decide +kernel

private theorem ok_root_2_3_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l suffix785 = some suffix786 := by decide +kernel

private theorem ok_root_2_3_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r suffix786 = some suffix787 := by decide +kernel

private theorem ok_root_2_3_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l suffix787 = some suffix787 := by decide +kernel

private theorem ok_root_2_3_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r suffix787 = some suffix787 := by decide +kernel

private theorem ok_root_2_3_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l suffix787 = some suffix788 := by decide +kernel

private theorem ok_root_2_3_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r suffix788 = some suffix789 := by decide +kernel

private theorem ok_root_2_3_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l suffix789 = some suffix790 := by decide +kernel

private theorem ok_root_2_3_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r suffix790 = some suffix791 := by decide +kernel

private theorem ok_root_2_3_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l suffix791 = some suffix792 := by decide +kernel

private theorem ok_root_2_3_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r suffix792 = some suffix793 := by decide +kernel

private theorem ok_root_2_3_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l suffix793 = some suffix793 := by decide +kernel

private theorem ok_root_2_3_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r suffix793 = some suffix794 := by decide +kernel

private theorem ok_root_2_3_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l suffix794 = some suffix795 := by decide +kernel

private theorem ok_root_2_3_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r suffix795 = some suffix796 := by decide +kernel

private theorem ok_root_2_3_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l suffix796 = some suffix797 := by decide +kernel

private theorem ok_root_2_3_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r suffix797 = some suffix798 := by decide +kernel

private theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.r suffix540 = some suffix798 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.r suffix541 = some suffix798
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_2_3_6_b11_b0
            · exact ok_root_2_3_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_2_3_6_b11_b2
            · exact ok_root_2_3_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_2_3_6_b11_b4
            · exact ok_root_2_3_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_2_3_6_b11_b6
            · exact ok_root_2_3_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_3_6_b11_b8
            · exact ok_root_2_3_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_2_3_6_b11_b10
            · exact ok_root_2_3_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
            · exact ok_root_2_3_6_b11_b12
            · exact ok_root_2_3_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_2_3_6_b11_b14
            · exact ok_root_2_3_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix786)
            · exact ok_root_2_3_6_b11_b16
            · exact ok_root_2_3_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
            · exact ok_root_2_3_6_b11_b18
            · exact ok_root_2_3_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix788)
            · exact ok_root_2_3_6_b11_b20
            · exact ok_root_2_3_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_3_6_b11_b22
            · exact ok_root_2_3_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_2_3_6_b11_b24
            · exact ok_root_2_3_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
            · exact ok_root_2_3_6_b11_b26
            · exact ok_root_2_3_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
            · exact ok_root_2_3_6_b11_b28
            · exact ok_root_2_3_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
            · exact ok_root_2_3_6_b11_b30
            · exact ok_root_2_3_6_b11_b31

private theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_6.l suffix798 = some suffix916 := by decide +kernel

private theorem ok_root_2_3_6_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l suffix917 = some suffix934 := by decide +kernel

private theorem ok_root_2_3_6_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r suffix934 = some suffix935 := by decide +kernel

private theorem ok_root_2_3_6_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l suffix935 = some suffix968 := by decide +kernel

private theorem ok_root_2_3_6_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r suffix968 = some suffix1000 := by decide +kernel

private theorem ok_root_2_3_6_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.l suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_2_3_6_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.r suffix1001 = some suffix1002 := by decide +kernel

private theorem ok_root_2_3_6_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.l suffix1002 = some suffix1003 := by decide +kernel

private theorem ok_root_2_3_6_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.r suffix1003 = some suffix1023 := by decide +kernel

private theorem ok_root_2_3_6_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.l suffix1023 = some suffix1043 := by decide +kernel

private theorem ok_root_2_3_6_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.r suffix1043 = some suffix1056 := by decide +kernel

private theorem ok_root_2_3_6_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.l suffix1056 = some suffix1089 := by decide +kernel

private theorem ok_root_2_3_6_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.r suffix1089 = some suffix1122 := by decide +kernel

private theorem ok_root_2_3_6_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.l suffix1122 = some suffix1129 := by decide +kernel

private theorem ok_root_2_3_6_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.r suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_2_3_6_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.l suffix1130 = some suffix1163 := by decide +kernel

private theorem ok_root_2_3_6_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.r suffix1163 = some suffix1195 := by decide +kernel

private theorem ok_root_2_3_6_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l suffix1195 = some suffix1196 := by decide +kernel

private theorem ok_root_2_3_6_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r suffix1196 = some suffix1197 := by decide +kernel

private theorem ok_root_2_3_6_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l suffix1197 = some suffix1198 := by decide +kernel

private theorem ok_root_2_3_6_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r suffix1198 = some suffix1199 := by decide +kernel

private theorem ok_root_2_3_6_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.l suffix1199 = some suffix1199 := by decide +kernel

private theorem ok_root_2_3_6_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.r suffix1199 = some suffix1199 := by decide +kernel

private theorem ok_root_2_3_6_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.l suffix1199 = some suffix1200 := by decide +kernel

private theorem ok_root_2_3_6_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.r suffix1200 = some suffix1201 := by decide +kernel

private theorem ok_root_2_3_6_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.l suffix1201 = some suffix1202 := by decide +kernel

private theorem ok_root_2_3_6_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.r suffix1202 = some suffix1203 := by decide +kernel

private theorem ok_root_2_3_6_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.l suffix1203 = some suffix1231 := by decide +kernel

private theorem ok_root_2_3_6_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.r suffix1231 = some suffix1254 := by decide +kernel

private theorem ok_root_2_3_6_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.l suffix1254 = some suffix1255 := by decide +kernel

private theorem ok_root_2_3_6_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.r suffix1255 = some suffix1256 := by decide +kernel

private theorem ok_root_2_3_6_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.l suffix1256 = some suffix1275 := by decide +kernel

private theorem ok_root_2_3_6_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.r suffix1275 = some suffix1292 := by decide +kernel

private theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_6.r suffix916 = some suffix1292 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.r T4_3.l T5_6.r suffix917 = some suffix1292
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
            · exact ok_root_2_3_6_b13_b0
            · exact ok_root_2_3_6_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix968)
            · exact ok_root_2_3_6_b13_b2
            · exact ok_root_2_3_6_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_2_3_6_b13_b4
            · exact ok_root_2_3_6_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
            · exact ok_root_2_3_6_b13_b6
            · exact ok_root_2_3_6_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_2_3_6_b13_b8
            · exact ok_root_2_3_6_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_2_3_6_b13_b10
            · exact ok_root_2_3_6_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
            · exact ok_root_2_3_6_b13_b12
            · exact ok_root_2_3_6_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
            · exact ok_root_2_3_6_b13_b14
            · exact ok_root_2_3_6_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1201)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_2_3_6_b13_b16
            · exact ok_root_2_3_6_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
            · exact ok_root_2_3_6_b13_b18
            · exact ok_root_2_3_6_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
            · exact ok_root_2_3_6_b13_b20
            · exact ok_root_2_3_6_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
            · exact ok_root_2_3_6_b13_b22
            · exact ok_root_2_3_6_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_2_3_6_b13_b24
            · exact ok_root_2_3_6_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1231)
            · exact ok_root_2_3_6_b13_b26
            · exact ok_root_2_3_6_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
            · exact ok_root_2_3_6_b13_b28
            · exact ok_root_2_3_6_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_2_3_6_b13_b30
            · exact ok_root_2_3_6_b13_b31

private theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_6.l suffix1292 = some suffix1380 := by decide +kernel

private theorem ok_root_2_3_6_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.l suffix1381 = some suffix1414 := by decide +kernel

private theorem ok_root_2_3_6_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.r suffix1414 = some suffix1447 := by decide +kernel

private theorem ok_root_2_3_6_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.l suffix1447 = some suffix1479 := by decide +kernel

private theorem ok_root_2_3_6_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.r suffix1479 = some suffix1512 := by decide +kernel

private theorem ok_root_2_3_6_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1512 = some suffix1545 := by decide +kernel

private theorem ok_root_2_3_6_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1545 = some suffix1578 := by decide +kernel

private theorem ok_root_2_3_6_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1578 = some suffix1579 := by decide +kernel

private theorem ok_root_2_3_6_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1579 = some suffix1612 := by decide +kernel

private theorem ok_root_2_3_6_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1612 = some suffix1645 := by decide +kernel

private theorem ok_root_2_3_6_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1645 = some suffix1678 := by decide +kernel

private theorem ok_root_2_3_6_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1678 = some suffix1711 := by decide +kernel

private theorem ok_root_2_3_6_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1711 = some suffix1744 := by decide +kernel

private theorem ok_root_2_3_6_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1744 = some suffix1777 := by decide +kernel

private theorem ok_root_2_3_6_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1777 = some suffix1810 := by decide +kernel

private theorem ok_root_2_3_6_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.l suffix1810 = some suffix1843 := by decide +kernel

private theorem ok_root_2_3_6_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.r suffix1843 = some suffix1876 := by decide +kernel

private theorem ok_root_2_3_6_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.l suffix1876 = some suffix1877 := by decide +kernel

private theorem ok_root_2_3_6_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.r suffix1877 = some suffix1878 := by decide +kernel

private theorem ok_root_2_3_6_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.l suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_2_3_6_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.r suffix1879 = some suffix1880 := by decide +kernel

private theorem ok_root_2_3_6_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1880 = some suffix1881 := by decide +kernel

private theorem ok_root_2_3_6_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1881 = some suffix1882 := by decide +kernel

private theorem ok_root_2_3_6_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1882 = some suffix1883 := by decide +kernel

private theorem ok_root_2_3_6_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1883 = some suffix1884 := by decide +kernel

private theorem ok_root_2_3_6_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1884 = some suffix1917 := by decide +kernel

private theorem ok_root_2_3_6_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1917 = some suffix1950 := by decide +kernel

private theorem ok_root_2_3_6_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1950 = some suffix1951 := by decide +kernel

private theorem ok_root_2_3_6_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1951 = some suffix1984 := by decide +kernel

private theorem ok_root_2_3_6_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1984 = some suffix2015 := by decide +kernel

private theorem ok_root_2_3_6_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.r suffix2015 = some suffix2048 := by decide +kernel

private theorem ok_root_2_3_6_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.l suffix2048 = some suffix2079 := by decide +kernel

private theorem ok_root_2_3_6_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.r suffix2079 = some suffix2112 := by decide +kernel

private theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_6.r suffix1380 = some suffix2112 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.r T4_3.r T5_6.r suffix1381 = some suffix2112
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1876)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1612)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
            · exact ok_root_2_3_6_b15_b0
            · exact ok_root_2_3_6_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_2_3_6_b15_b2
            · exact ok_root_2_3_6_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
            · exact ok_root_2_3_6_b15_b4
            · exact ok_root_2_3_6_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
            · exact ok_root_2_3_6_b15_b6
            · exact ok_root_2_3_6_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
            · exact ok_root_2_3_6_b15_b8
            · exact ok_root_2_3_6_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1711)
            · exact ok_root_2_3_6_b15_b10
            · exact ok_root_2_3_6_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_2_3_6_b15_b12
            · exact ok_root_2_3_6_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
            · exact ok_root_2_3_6_b15_b14
            · exact ok_root_2_3_6_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1877)
            · exact ok_root_2_3_6_b15_b16
            · exact ok_root_2_3_6_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
            · exact ok_root_2_3_6_b15_b18
            · exact ok_root_2_3_6_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
            · exact ok_root_2_3_6_b15_b20
            · exact ok_root_2_3_6_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
            · exact ok_root_2_3_6_b15_b22
            · exact ok_root_2_3_6_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1917)
            · exact ok_root_2_3_6_b15_b24
            · exact ok_root_2_3_6_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
            · exact ok_root_2_3_6_b15_b26
            · exact ok_root_2_3_6_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_2_3_6_b15_b28
            · exact ok_root_2_3_6_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_2_3_6_b15_b30
            · exact ok_root_2_3_6_b15_b31

private theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_6.l suffix2112 = some suffix2113 := by decide +kernel

private theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_6.r suffix2113 = some suffix2114 := by decide +kernel

private theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_6.l suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_6.r suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_6.l suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_6.r suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_6.l suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_6.r suffix2114 = some suffix2115 := by decide +kernel

private theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_6.l suffix2115 = some suffix2116 := by decide +kernel

private theorem ok_root_2_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_6.r suffix2116 = some suffix2117 := by decide +kernel

private theorem ok_root_2_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_6.l suffix2117 = some suffix2118 := by decide +kernel

private theorem ok_root_2_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_6.r suffix2118 = some suffix2119 := by decide +kernel

private theorem ok_root_2_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_6.l suffix2119 = some suffix2120 := by decide +kernel

private theorem ok_root_2_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_6.r suffix2120 = some suffix2121 := by decide +kernel

private theorem ok_root_2_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_6.l suffix2121 = some suffix2122 := by decide +kernel

private theorem ok_root_2_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_6.r suffix2122 = some suffix2123 := by decide +kernel

private theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_7 T2_3 T3_2 T4_3 T5_6 suffix90 = some suffix2123 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_2 T4_3 T5_6 suffix91 = some suffix2123
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2112)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix201)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix104)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix127)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix145)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix296)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

private theorem ok_root_2_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_7.l suffix2124 = some suffix2127 := by decide +kernel

private theorem ok_root_2_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_7.r suffix2127 = some suffix2127 := by decide +kernel

private theorem ok_root_2_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_7.l suffix2127 = some suffix2137 := by decide +kernel

private theorem ok_root_2_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_7.r suffix2137 = some suffix2138 := by decide +kernel

private theorem ok_root_2_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_7.l suffix2138 = some suffix2140 := by decide +kernel

private theorem ok_root_2_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_7.r suffix2140 = some suffix2140 := by decide +kernel

private theorem ok_root_2_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_7.l suffix2140 = some suffix2153 := by decide +kernel

private theorem ok_root_2_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_7.r suffix2153 = some suffix2154 := by decide +kernel

private theorem ok_root_2_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_7.l suffix2154 = some suffix2164 := by decide +kernel

private theorem ok_root_2_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_7.r suffix2164 = some suffix2164 := by decide +kernel

private theorem ok_root_2_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_7.l suffix2164 = some suffix2271 := by decide +kernel

private theorem ok_root_2_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_7.r suffix2271 = some suffix2272 := by decide +kernel

private theorem ok_root_2_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_7.l suffix2272 = some suffix2285 := by decide +kernel

private theorem ok_root_2_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_7.r suffix2285 = some suffix2285 := by decide +kernel

private theorem ok_root_2_3_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l suffix2286 = some suffix2319 := by decide +kernel

private theorem ok_root_2_3_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r suffix2319 = some suffix2320 := by decide +kernel

private theorem ok_root_2_3_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l suffix2320 = some suffix2353 := by decide +kernel

private theorem ok_root_2_3_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r suffix2353 = some suffix2354 := by decide +kernel

private theorem ok_root_2_3_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l suffix2354 = some suffix2383 := by decide +kernel

private theorem ok_root_2_3_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r suffix2383 = some suffix2384 := by decide +kernel

private theorem ok_root_2_3_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l suffix2384 = some suffix2417 := by decide +kernel

private theorem ok_root_2_3_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2417 = some suffix2418 := by decide +kernel

private theorem ok_root_2_3_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2418 = some suffix2451 := by decide +kernel

private theorem ok_root_2_3_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2451 = some suffix2452 := by decide +kernel

private theorem ok_root_2_3_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2452 = some suffix2485 := by decide +kernel

private theorem ok_root_2_3_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2485 = some suffix2486 := by decide +kernel

private theorem ok_root_2_3_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2486 = some suffix2519 := by decide +kernel

private theorem ok_root_2_3_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2519 = some suffix2520 := by decide +kernel

private theorem ok_root_2_3_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2520 = some suffix2553 := by decide +kernel

private theorem ok_root_2_3_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2553 = some suffix2586 := by decide +kernel

private theorem ok_root_2_3_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l suffix2586 = some suffix2587 := by decide +kernel

private theorem ok_root_2_3_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r suffix2587 = some suffix2588 := by decide +kernel

private theorem ok_root_2_3_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l suffix2588 = some suffix2589 := by decide +kernel

private theorem ok_root_2_3_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r suffix2589 = some suffix2590 := by decide +kernel

private theorem ok_root_2_3_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_2_3_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r suffix2591 = some suffix2591 := by decide +kernel

private theorem ok_root_2_3_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l suffix2591 = some suffix2592 := by decide +kernel

private theorem ok_root_2_3_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2592 = some suffix2593 := by decide +kernel

private theorem ok_root_2_3_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2593 = some suffix2594 := by decide +kernel

private theorem ok_root_2_3_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2594 = some suffix2595 := by decide +kernel

private theorem ok_root_2_3_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2595 = some suffix2596 := by decide +kernel

private theorem ok_root_2_3_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2596 = some suffix2597 := by decide +kernel

private theorem ok_root_2_3_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2597 = some suffix2598 := by decide +kernel

private theorem ok_root_2_3_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2598 = some suffix2599 := by decide +kernel

private theorem ok_root_2_3_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2599 = some suffix2632 := by decide +kernel

private theorem ok_root_2_3_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2632 = some suffix2633 := by decide +kernel

private theorem ok_root_2_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.l suffix2285 = some suffix2633 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.l suffix2286 = some suffix2633
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_2_3_7_b14_b0
            · exact ok_root_2_3_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
            · exact ok_root_2_3_7_b14_b2
            · exact ok_root_2_3_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
            · exact ok_root_2_3_7_b14_b4
            · exact ok_root_2_3_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2417)
            · exact ok_root_2_3_7_b14_b6
            · exact ok_root_2_3_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2451)
            · exact ok_root_2_3_7_b14_b8
            · exact ok_root_2_3_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2485)
            · exact ok_root_2_3_7_b14_b10
            · exact ok_root_2_3_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2519)
            · exact ok_root_2_3_7_b14_b12
            · exact ok_root_2_3_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_2_3_7_b14_b14
            · exact ok_root_2_3_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
            · exact ok_root_2_3_7_b14_b16
            · exact ok_root_2_3_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_2_3_7_b14_b18
            · exact ok_root_2_3_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_2_3_7_b14_b20
            · exact ok_root_2_3_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_2_3_7_b14_b22
            · exact ok_root_2_3_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_2_3_7_b14_b24
            · exact ok_root_2_3_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2596)
            · exact ok_root_2_3_7_b14_b26
            · exact ok_root_2_3_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
            · exact ok_root_2_3_7_b14_b28
            · exact ok_root_2_3_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_2_3_7_b14_b30
            · exact ok_root_2_3_7_b14_b31

private theorem ok_root_2_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.r suffix2633 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_7.l suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_7.r suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_7.l suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_7.r suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_7.l suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_7.r suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_7.l suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_7.r suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_7.l suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_2_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_7.r suffix2635 = some suffix2635 := by decide +kernel

private theorem ok_root_2_3_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_7.l suffix2635 = some suffix2636 := by decide +kernel

private theorem ok_root_2_3_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_7.r suffix2636 = some suffix2636 := by decide +kernel

private theorem ok_root_2_3_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_7.l suffix2636 = some suffix2637 := by decide +kernel

private theorem ok_root_2_3_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_7.r suffix2637 = some suffix2637 := by decide +kernel

private theorem ok_root_2_3_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_7.l suffix2637 = some suffix2638 := by decide +kernel

private theorem ok_root_2_3_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_7.r suffix2638 = some suffix2639 := by decide +kernel

private theorem ok_root_2_3_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_3.v).add T5_7.v) T1_7 T2_3 T3_2 T4_3 T5_7 suffix2123 = some suffix2639 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_2 T4_3 T5_7 suffix2124 = some suffix2639
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
            · exact ok_root_2_3_7_b0
            · exact ok_root_2_3_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_2_3_7_b2
            · exact ok_root_2_3_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
            · exact ok_root_2_3_7_b4
            · exact ok_root_2_3_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2153)
            · exact ok_root_2_3_7_b6
            · exact ok_root_2_3_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_2_3_7_b8
            · exact ok_root_2_3_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_3_7_b10
            · exact ok_root_2_3_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_2_3_7_b12
            · exact ok_root_2_3_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
            · exact ok_root_2_3_7_b14
            · exact ok_root_2_3_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b16
            · exact ok_root_2_3_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b18
            · exact ok_root_2_3_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b20
            · exact ok_root_2_3_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b22
            · exact ok_root_2_3_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_2_3_7_b24
            · exact ok_root_2_3_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
            · exact ok_root_2_3_7_b26
            · exact ok_root_2_3_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_2_3_7_b28
            · exact ok_root_2_3_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
            · exact ok_root_2_3_7_b30
            · exact ok_root_2_3_7_b31

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2639 = some suffix2640 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix83 = some suffix2640 := by
  have h12 : allH [] run_root_2_3 suffix2640 = some suffix2640 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

private noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_3 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix2640 = some suffix2640 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix2640 = some suffix2641 := by decide +kernel

private theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix2641 = some suffix2849 := by decide +kernel

private theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_4.l T5_7.l suffix2850 = some suffix2853 := by decide +kernel

private theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_4.l T5_7.r suffix2853 = some suffix2854 := by decide +kernel

private theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_4.r T5_7.l suffix2854 = some suffix2854 := by decide +kernel

private theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_4.r T5_7.r suffix2854 = some suffix2854 := by decide +kernel

private theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_4.l T5_7.l suffix2854 = some suffix2864 := by decide +kernel

private theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_4.l T5_7.r suffix2864 = some suffix2865 := by decide +kernel

private theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_4.r T5_7.l suffix2865 = some suffix2866 := by decide +kernel

private theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_4.r T5_7.r suffix2866 = some suffix2867 := by decide +kernel

private theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_4.l T5_7.l suffix2867 = some suffix2878 := by decide +kernel

private theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_4.l T5_7.r suffix2878 = some suffix2879 := by decide +kernel

private theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_4.r T5_7.l suffix2879 = some suffix2880 := by decide +kernel

private theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_4.r T5_7.r suffix2880 = some suffix2880 := by decide +kernel

private theorem ok_root_2_4_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix2881 = some suffix2913 := by decide +kernel

private theorem ok_root_2_4_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix2913 = some suffix2914 := by decide +kernel

private theorem ok_root_2_4_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix2914 = some suffix2915 := by decide +kernel

private theorem ok_root_2_4_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix2915 = some suffix2916 := by decide +kernel

private theorem ok_root_2_4_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix2916 = some suffix2949 := by decide +kernel

private theorem ok_root_2_4_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix2949 = some suffix2981 := by decide +kernel

private theorem ok_root_2_4_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix2981 = some suffix3010 := by decide +kernel

private theorem ok_root_2_4_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix3010 = some suffix3035 := by decide +kernel

private theorem ok_root_2_4_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix3035 = some suffix3068 := by decide +kernel

private theorem ok_root_2_4_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix3068 = some suffix3069 := by decide +kernel

private theorem ok_root_2_4_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix3069 = some suffix3070 := by decide +kernel

private theorem ok_root_2_4_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix3070 = some suffix3071 := by decide +kernel

private theorem ok_root_2_4_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix3071 = some suffix3104 := by decide +kernel

private theorem ok_root_2_4_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix3104 = some suffix3137 := by decide +kernel

private theorem ok_root_2_4_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix3137 = some suffix3170 := by decide +kernel

private theorem ok_root_2_4_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r suffix3170 = some suffix3203 := by decide +kernel

private theorem ok_root_2_4_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix3203 = some suffix3204 := by decide +kernel

private theorem ok_root_2_4_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix3204 = some suffix3205 := by decide +kernel

private theorem ok_root_2_4_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix3205 = some suffix3206 := by decide +kernel

private theorem ok_root_2_4_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix3206 = some suffix3207 := by decide +kernel

private theorem ok_root_2_4_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix3207 = some suffix3208 := by decide +kernel

private theorem ok_root_2_4_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix3208 = some suffix3209 := by decide +kernel

private theorem ok_root_2_4_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix3209 = some suffix3210 := by decide +kernel

private theorem ok_root_2_4_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix3210 = some suffix3211 := by decide +kernel

private theorem ok_root_2_4_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix3211 = some suffix3212 := by decide +kernel

private theorem ok_root_2_4_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix3212 = some suffix3213 := by decide +kernel

private theorem ok_root_2_4_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix3213 = some suffix3214 := by decide +kernel

private theorem ok_root_2_4_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix3214 = some suffix3215 := by decide +kernel

private theorem ok_root_2_4_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix3215 = some suffix3216 := by decide +kernel

private theorem ok_root_2_4_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix3216 = some suffix3217 := by decide +kernel

private theorem ok_root_2_4_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix3217 = some suffix3218 := by decide +kernel

private theorem ok_root_2_4_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r suffix3218 = some suffix3219 := by decide +kernel

private theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.l suffix2880 = some suffix3219 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.l suffix2881 = some suffix3219
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
            · exact ok_root_2_4_7_b12_b0
            · exact ok_root_2_4_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
            · exact ok_root_2_4_7_b12_b2
            · exact ok_root_2_4_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2949)
            · exact ok_root_2_4_7_b12_b4
            · exact ok_root_2_4_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_2_4_7_b12_b6
            · exact ok_root_2_4_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_2_4_7_b12_b8
            · exact ok_root_2_4_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_2_4_7_b12_b10
            · exact ok_root_2_4_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_2_4_7_b12_b12
            · exact ok_root_2_4_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
            · exact ok_root_2_4_7_b12_b14
            · exact ok_root_2_4_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3211)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_2_4_7_b12_b16
            · exact ok_root_2_4_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
            · exact ok_root_2_4_7_b12_b18
            · exact ok_root_2_4_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3208)
            · exact ok_root_2_4_7_b12_b20
            · exact ok_root_2_4_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_2_4_7_b12_b22
            · exact ok_root_2_4_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3212)
            · exact ok_root_2_4_7_b12_b24
            · exact ok_root_2_4_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
            · exact ok_root_2_4_7_b12_b26
            · exact ok_root_2_4_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_2_4_7_b12_b28
            · exact ok_root_2_4_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
            · exact ok_root_2_4_7_b12_b30
            · exact ok_root_2_4_7_b12_b31

private theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.r suffix3219 = some suffix3234 := by decide +kernel

private theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_4.r T5_7.l suffix3234 = some suffix3244 := by decide +kernel

private theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_4.r T5_7.r suffix3244 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_4.l T5_7.l suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_4.l T5_7.r suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_4.r T5_7.l suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_4.r T5_7.r suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_4.l T5_7.l suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_4.l T5_7.r suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_4.r T5_7.l suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_4.r T5_7.r suffix3245 = some suffix3245 := by decide +kernel

private theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_4.l T5_7.l suffix3245 = some suffix3246 := by decide +kernel

private theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_4.l T5_7.r suffix3246 = some suffix3246 := by decide +kernel

private theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_4.r T5_7.l suffix3246 = some suffix3246 := by decide +kernel

private theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_4.r T5_7.r suffix3246 = some suffix3246 := by decide +kernel

private theorem ok_root_2_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_4.l T5_7.l suffix3246 = some suffix3247 := by decide +kernel

private theorem ok_root_2_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_4.l T5_7.r suffix3247 = some suffix3248 := by decide +kernel

private theorem ok_root_2_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_4.r T5_7.l suffix3248 = some suffix3248 := by decide +kernel

private theorem ok_root_2_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_4.r T5_7.r suffix3248 = some suffix3248 := by decide +kernel

private theorem ok_root_2_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_4.v).add T5_7.v) T1_7 T2_3 T3_2 T4_4 T5_7 suffix2849 = some suffix3248 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_2 T4_4 T5_7 suffix2850 = some suffix3248
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_2_4_7_b0
            · exact ok_root_2_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
            · exact ok_root_2_4_7_b2
            · exact ok_root_2_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_2_4_7_b4
            · exact ok_root_2_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
            · exact ok_root_2_4_7_b6
            · exact ok_root_2_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_2_4_7_b8
            · exact ok_root_2_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
            · exact ok_root_2_4_7_b10
            · exact ok_root_2_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
            · exact ok_root_2_4_7_b12
            · exact ok_root_2_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_2_4_7_b14
            · exact ok_root_2_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b16
            · exact ok_root_2_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b18
            · exact ok_root_2_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b20
            · exact ok_root_2_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b22
            · exact ok_root_2_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
            · exact ok_root_2_4_7_b24
            · exact ok_root_2_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
            · exact ok_root_2_4_7_b26
            · exact ok_root_2_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_2_4_7_b28
            · exact ok_root_2_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_2_4_7_b30
            · exact ok_root_2_4_7_b31

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix3248 = some suffix3251 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix3251 = some suffix3252 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix3252 = some suffix3253 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix3253 = some suffix3254 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2640 = some suffix3254 := by
  have h12 : allH [] run_root_2_4 suffix3254 = some suffix3254 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

private theorem ok_root_2_5 : run_root_2 T4_5 suffix3254 = some suffix3256 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix50 = some suffix3256 := by
  have h12 : allH [] run_root_2 suffix3256 = some suffix3256 := rfl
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

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add v.v) T1_7 T2_3 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix3256 = some suffix3256 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix3256 = some suffix3258 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add T4_3.v).add v.v) T1_7 T2_3 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix3258 = some suffix3258 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix3258 = some suffix3258 := by decide +kernel

private theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix3258 = some suffix3258 := by decide +kernel

private theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix3258 = some suffix3258 := by decide +kernel

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix3258 = some suffix3258 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix3258 = some suffix3260 := by decide +kernel

private theorem ok_root_3_3_6 : run_root_3_3 T5_6 suffix3260 = some suffix3444 := by decide +kernel

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix3444 = some suffix3562 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3258 = some suffix3562 := by
  have h12 : allH [] run_root_3_3 suffix3562 = some suffix3562 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

private noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add T4_4.v).add v.v) T1_7 T2_3 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix3562 = some suffix3563 := by decide +kernel

private theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix3563 = some suffix3714 := by decide +kernel

private theorem ok_root_3_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.l T4_4.l T5_7.l suffix3715 = some suffix3720 := by decide +kernel

private theorem ok_root_3_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.l T4_4.l T5_7.r suffix3720 = some suffix3721 := by decide +kernel

private theorem ok_root_3_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.l T4_4.r T5_7.l suffix3721 = some suffix3722 := by decide +kernel

private theorem ok_root_3_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.l T4_4.r T5_7.r suffix3722 = some suffix3723 := by decide +kernel

private theorem ok_root_3_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.r T4_4.l T5_7.l suffix3723 = some suffix3723 := by decide +kernel

private theorem ok_root_3_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.r T4_4.l T5_7.r suffix3723 = some suffix3723 := by decide +kernel

private theorem ok_root_3_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_3.r T4_4.r T5_7.l suffix3723 = some suffix3724 := by decide +kernel

private theorem ok_root_3_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_3.r T4_4.r T5_7.r suffix3724 = some suffix3724 := by decide +kernel

private theorem ok_root_3_4_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix3725 = some suffix3758 := by decide +kernel

private theorem ok_root_3_4_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix3758 = some suffix3759 := by decide +kernel

private theorem ok_root_3_4_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix3759 = some suffix3788 := by decide +kernel

private theorem ok_root_3_4_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix3788 = some suffix3789 := by decide +kernel

private theorem ok_root_3_4_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix3789 = some suffix3790 := by decide +kernel

private theorem ok_root_3_4_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix3790 = some suffix3791 := by decide +kernel

private theorem ok_root_3_4_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix3791 = some suffix3792 := by decide +kernel

private theorem ok_root_3_4_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix3792 = some suffix3793 := by decide +kernel

private theorem ok_root_3_4_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix3793 = some suffix3826 := by decide +kernel

private theorem ok_root_3_4_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix3826 = some suffix3859 := by decide +kernel

private theorem ok_root_3_4_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix3859 = some suffix3892 := by decide +kernel

private theorem ok_root_3_4_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix3892 = some suffix3925 := by decide +kernel

private theorem ok_root_3_4_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix3925 = some suffix3958 := by decide +kernel

private theorem ok_root_3_4_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix3958 = some suffix3989 := by decide +kernel

private theorem ok_root_3_4_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix3989 = some suffix4022 := by decide +kernel

private theorem ok_root_3_4_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix4022 = some suffix4055 := by decide +kernel

private theorem ok_root_3_4_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix4055 = some suffix4056 := by decide +kernel

private theorem ok_root_3_4_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix4056 = some suffix4057 := by decide +kernel

private theorem ok_root_3_4_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix4057 = some suffix4058 := by decide +kernel

private theorem ok_root_3_4_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix4058 = some suffix4059 := by decide +kernel

private theorem ok_root_3_4_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix4059 = some suffix4060 := by decide +kernel

private theorem ok_root_3_4_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix4060 = some suffix4060 := by decide +kernel

private theorem ok_root_3_4_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix4060 = some suffix4061 := by decide +kernel

private theorem ok_root_3_4_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix4061 = some suffix4062 := by decide +kernel

private theorem ok_root_3_4_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix4062 = some suffix4063 := by decide +kernel

private theorem ok_root_3_4_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix4063 = some suffix4064 := by decide +kernel

private theorem ok_root_3_4_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix4064 = some suffix4065 := by decide +kernel

private theorem ok_root_3_4_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix4065 = some suffix4066 := by decide +kernel

private theorem ok_root_3_4_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix4066 = some suffix4067 := by decide +kernel

private theorem ok_root_3_4_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix4067 = some suffix4068 := by decide +kernel

private theorem ok_root_3_4_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix4068 = some suffix4069 := by decide +kernel

private theorem ok_root_3_4_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix4069 = some suffix4070 := by decide +kernel

private theorem ok_root_3_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.l suffix3724 = some suffix4070 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.l suffix3725 = some suffix4070
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
            · exact ok_root_3_4_7_b8_b0
            · exact ok_root_3_4_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_3_4_7_b8_b2
            · exact ok_root_3_4_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3790)
            · exact ok_root_3_4_7_b8_b4
            · exact ok_root_3_4_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3792)
            · exact ok_root_3_4_7_b8_b6
            · exact ok_root_3_4_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
            · exact ok_root_3_4_7_b8_b8
            · exact ok_root_3_4_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
            · exact ok_root_3_4_7_b8_b10
            · exact ok_root_3_4_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_3_4_7_b8_b12
            · exact ok_root_3_4_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
            · exact ok_root_3_4_7_b8_b14
            · exact ok_root_3_4_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4062)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_3_4_7_b8_b16
            · exact ok_root_3_4_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
            · exact ok_root_3_4_7_b8_b18
            · exact ok_root_3_4_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_3_4_7_b8_b20
            · exact ok_root_3_4_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
            · exact ok_root_3_4_7_b8_b22
            · exact ok_root_3_4_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4063)
            · exact ok_root_3_4_7_b8_b24
            · exact ok_root_3_4_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_3_4_7_b8_b26
            · exact ok_root_3_4_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
            · exact ok_root_3_4_7_b8_b28
            · exact ok_root_3_4_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_3_4_7_b8_b30
            · exact ok_root_3_4_7_b8_b31

private theorem ok_root_3_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.l T4_4.l T5_7.r suffix4070 = some suffix4086 := by decide +kernel

private theorem ok_root_3_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.l T4_4.r T5_7.l suffix4086 = some suffix4201 := by decide +kernel

private theorem ok_root_3_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.l T4_4.r T5_7.r suffix4201 = some suffix4218 := by decide +kernel

private theorem ok_root_3_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.r T4_4.l T5_7.l suffix4218 = some suffix4231 := by decide +kernel

private theorem ok_root_3_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.r T4_4.l T5_7.r suffix4231 = some suffix4234 := by decide +kernel

private theorem ok_root_3_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_3.r T4_4.r T5_7.l suffix4234 = some suffix4247 := by decide +kernel

private theorem ok_root_3_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_3.r T4_4.r T5_7.r suffix4247 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.l T4_4.l T5_7.l suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.l T4_4.l T5_7.r suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.l T4_4.r T5_7.l suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.l T4_4.r T5_7.r suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.r T4_4.l T5_7.l suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.r T4_4.l T5_7.r suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_3.r T4_4.r T5_7.l suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_3.r T4_4.r T5_7.r suffix4255 = some suffix4255 := by decide +kernel

private theorem ok_root_3_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.l T4_4.l T5_7.l suffix4255 = some suffix4256 := by decide +kernel

private theorem ok_root_3_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.l T4_4.l T5_7.r suffix4256 = some suffix4257 := by decide +kernel

private theorem ok_root_3_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.l T4_4.r T5_7.l suffix4257 = some suffix4258 := by decide +kernel

private theorem ok_root_3_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.l T4_4.r T5_7.r suffix4258 = some suffix4259 := by decide +kernel

private theorem ok_root_3_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.r T4_4.l T5_7.l suffix4259 = some suffix4260 := by decide +kernel

private theorem ok_root_3_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.r T4_4.l T5_7.r suffix4260 = some suffix4260 := by decide +kernel

private theorem ok_root_3_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_3.r T4_4.r T5_7.l suffix4260 = some suffix4261 := by decide +kernel

private theorem ok_root_3_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_3.r T4_4.r T5_7.r suffix4261 = some suffix4262 := by decide +kernel

private theorem ok_root_3_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add T4_4.v).add T5_7.v) T1_7 T2_3 T3_3 T4_4 T5_7 suffix3714 = some suffix4262 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_3 T4_4 T5_7 suffix3715 = some suffix4262
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3720)
            · exact ok_root_3_4_7_b0
            · exact ok_root_3_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
            · exact ok_root_3_4_7_b2
            · exact ok_root_3_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
            · exact ok_root_3_4_7_b4
            · exact ok_root_3_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
            · exact ok_root_3_4_7_b6
            · exact ok_root_3_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_3_4_7_b8
            · exact ok_root_3_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
            · exact ok_root_3_4_7_b10
            · exact ok_root_3_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
            · exact ok_root_3_4_7_b12
            · exact ok_root_3_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_3_4_7_b14
            · exact ok_root_3_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b16
            · exact ok_root_3_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b18
            · exact ok_root_3_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b20
            · exact ok_root_3_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_3_4_7_b22
            · exact ok_root_3_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
            · exact ok_root_3_4_7_b24
            · exact ok_root_3_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_3_4_7_b26
            · exact ok_root_3_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
            · exact ok_root_3_4_7_b28
            · exact ok_root_3_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_3_4_7_b30
            · exact ok_root_3_4_7_b31

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix4262 = some suffix4266 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix4266 = some suffix4266 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix4266 = some suffix4266 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix4266 = some suffix4266 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3562 = some suffix4266 := by
  have h12 : allH [] run_root_3_4 suffix4266 = some suffix4266 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

private theorem ok_root_3_5 : run_root_3 T4_5 suffix4266 = some suffix4276 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix4276 = some suffix4278 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix4278 = some suffix4278 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix4278 = some suffix4278 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix4278 = some suffix4278 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix4278 = some suffix4280 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix4280 = some suffix4280 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3256 = some suffix4280 := by
  have h12 : allH [] run_root_3 suffix4280 = some suffix4280 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

private theorem ok_root_4 : run_root T3_4 suffix4280 = some suffix4301 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix4301 = some suffix4312 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4312 = some suffix4322 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4322 = some suffix4337 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4337 = some suffix4369 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4369 = some suffix4385 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4385 = some suffix4389 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4389 = some suffix4390 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_3.v) T1_7 T2_3 L3 L4 L5 suffix0 = some suffix4390 := by
  have h12 : allH [] run_root suffix4390 = some suffix4390 := rfl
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

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_3 L3 L4 L5 hs_7_3 = true := by
  rw [Replay07_03.original]
  exact Replay07_03.checked
#print axioms sub2_7_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
