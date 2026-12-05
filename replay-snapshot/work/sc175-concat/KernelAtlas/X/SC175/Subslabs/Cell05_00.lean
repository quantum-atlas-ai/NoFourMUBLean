import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_0.v).add v.v) T1_5 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix13 = some suffix24 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix24 = some suffix31 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix31 = some suffix46 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix46 = some suffix83 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix96 = some suffix98 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix98 = some suffix110 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add v.v) T1_5 T2_0 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix110 = some suffix123 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_0 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix123 = some suffix123 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix123 = some suffix129 := by decide +kernel

private theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_8.l suffix130 = some suffix141 := by decide +kernel

private theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_8.r suffix141 = some suffix182 := by decide +kernel

private theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_8.l suffix182 = some suffix187 := by decide +kernel

private theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_8.r suffix187 = some suffix256 := by decide +kernel

private theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.l suffix256 = some suffix362 := by decide +kernel

private theorem ok_root_8_7_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.l suffix363 = some suffix364 := by decide +kernel

private theorem ok_root_8_7_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.r suffix364 = some suffix365 := by decide +kernel

private theorem ok_root_8_7_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.l suffix365 = some suffix398 := by decide +kernel

private theorem ok_root_8_7_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.r suffix398 = some suffix429 := by decide +kernel

private theorem ok_root_8_7_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.l suffix429 = some suffix430 := by decide +kernel

private theorem ok_root_8_7_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.r suffix430 = some suffix431 := by decide +kernel

private theorem ok_root_8_7_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.l suffix431 = some suffix464 := by decide +kernel

private theorem ok_root_8_7_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.r suffix464 = some suffix497 := by decide +kernel

private theorem ok_root_8_7_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.l suffix497 = some suffix498 := by decide +kernel

private theorem ok_root_8_7_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.r suffix498 = some suffix498 := by decide +kernel

private theorem ok_root_8_7_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.l suffix498 = some suffix499 := by decide +kernel

private theorem ok_root_8_7_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.r suffix499 = some suffix500 := by decide +kernel

private theorem ok_root_8_7_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.l suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_8_7_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.r suffix501 = some suffix502 := by decide +kernel

private theorem ok_root_8_7_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.l suffix502 = some suffix522 := by decide +kernel

private theorem ok_root_8_7_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.r suffix522 = some suffix541 := by decide +kernel

private theorem ok_root_8_7_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.l suffix541 = some suffix542 := by decide +kernel

private theorem ok_root_8_7_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.r suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_8_7_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.l suffix543 = some suffix573 := by decide +kernel

private theorem ok_root_8_7_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.r suffix573 = some suffix595 := by decide +kernel

private theorem ok_root_8_7_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.l suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_8_7_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.r suffix596 = some suffix597 := by decide +kernel

private theorem ok_root_8_7_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.l suffix597 = some suffix624 := by decide +kernel

private theorem ok_root_8_7_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.r suffix624 = some suffix647 := by decide +kernel

private theorem ok_root_8_7_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.l suffix647 = some suffix648 := by decide +kernel

private theorem ok_root_8_7_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.r suffix648 = some suffix648 := by decide +kernel

private theorem ok_root_8_7_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.l suffix648 = some suffix649 := by decide +kernel

private theorem ok_root_8_7_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.r suffix649 = some suffix650 := by decide +kernel

private theorem ok_root_8_7_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.l suffix650 = some suffix651 := by decide +kernel

private theorem ok_root_8_7_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.r suffix651 = some suffix651 := by decide +kernel

private theorem ok_root_8_7_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.l suffix651 = some suffix670 := by decide +kernel

private theorem ok_root_8_7_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.r suffix670 = some suffix684 := by decide +kernel

private theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.r suffix362 = some suffix684 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.r suffix363 = some suffix684
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
            · exact ok_root_8_7_8_b5_b0
            · exact ok_root_8_7_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix398)
            · exact ok_root_8_7_8_b5_b2
            · exact ok_root_8_7_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_8_7_8_b5_b4
            · exact ok_root_8_7_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
            · exact ok_root_8_7_8_b5_b6
            · exact ok_root_8_7_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
            · exact ok_root_8_7_8_b5_b8
            · exact ok_root_8_7_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_8_7_8_b5_b10
            · exact ok_root_8_7_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_8_7_8_b5_b12
            · exact ok_root_8_7_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_8_7_8_b5_b14
            · exact ok_root_8_7_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_8_7_8_b5_b16
            · exact ok_root_8_7_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_8_7_8_b5_b18
            · exact ok_root_8_7_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_8_7_8_b5_b20
            · exact ok_root_8_7_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
            · exact ok_root_8_7_8_b5_b22
            · exact ok_root_8_7_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
            · exact ok_root_8_7_8_b5_b24
            · exact ok_root_8_7_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_7_8_b5_b26
            · exact ok_root_8_7_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_8_7_8_b5_b28
            · exact ok_root_8_7_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
            · exact ok_root_8_7_8_b5_b30
            · exact ok_root_8_7_8_b5_b31

private theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_8.l suffix684 = some suffix893 := by decide +kernel

private theorem ok_root_8_7_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix894 = some suffix927 := by decide +kernel

private theorem ok_root_8_7_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix927 = some suffix960 := by decide +kernel

private theorem ok_root_8_7_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix960 = some suffix991 := by decide +kernel

private theorem ok_root_8_7_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix991 = some suffix1024 := by decide +kernel

private theorem ok_root_8_7_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix1024 = some suffix1057 := by decide +kernel

private theorem ok_root_8_7_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix1057 = some suffix1090 := by decide +kernel

private theorem ok_root_8_7_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix1090 = some suffix1123 := by decide +kernel

private theorem ok_root_8_7_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix1123 = some suffix1156 := by decide +kernel

private theorem ok_root_8_7_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix1156 = some suffix1179 := by decide +kernel

private theorem ok_root_8_7_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix1179 = some suffix1180 := by decide +kernel

private theorem ok_root_8_7_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix1180 = some suffix1181 := by decide +kernel

private theorem ok_root_8_7_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix1181 = some suffix1182 := by decide +kernel

private theorem ok_root_8_7_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix1182 = some suffix1215 := by decide +kernel

private theorem ok_root_8_7_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix1215 = some suffix1248 := by decide +kernel

private theorem ok_root_8_7_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix1248 = some suffix1281 := by decide +kernel

private theorem ok_root_8_7_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix1281 = some suffix1314 := by decide +kernel

private theorem ok_root_8_7_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix1314 = some suffix1345 := by decide +kernel

private theorem ok_root_8_7_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix1345 = some suffix1378 := by decide +kernel

private theorem ok_root_8_7_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix1378 = some suffix1399 := by decide +kernel

private theorem ok_root_8_7_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix1399 = some suffix1432 := by decide +kernel

private theorem ok_root_8_7_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix1432 = some suffix1465 := by decide +kernel

private theorem ok_root_8_7_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix1465 = some suffix1498 := by decide +kernel

private theorem ok_root_8_7_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix1498 = some suffix1531 := by decide +kernel

private theorem ok_root_8_7_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix1531 = some suffix1564 := by decide +kernel

private theorem ok_root_8_7_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix1564 = some suffix1585 := by decide +kernel

private theorem ok_root_8_7_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix1585 = some suffix1586 := by decide +kernel

private theorem ok_root_8_7_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix1586 = some suffix1587 := by decide +kernel

private theorem ok_root_8_7_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix1587 = some suffix1588 := by decide +kernel

private theorem ok_root_8_7_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix1588 = some suffix1621 := by decide +kernel

private theorem ok_root_8_7_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix1621 = some suffix1654 := by decide +kernel

private theorem ok_root_8_7_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix1654 = some suffix1686 := by decide +kernel

private theorem ok_root_8_7_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix1686 = some suffix1719 := by decide +kernel

private theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_8.r suffix893 = some suffix1719 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_7.r T5_8.r suffix894 = some suffix1719
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_8_7_8_b7_b0
            · exact ok_root_8_7_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_7_8_b7_b2
            · exact ok_root_8_7_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_8_7_8_b7_b4
            · exact ok_root_8_7_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
            · exact ok_root_8_7_8_b7_b6
            · exact ok_root_8_7_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
            · exact ok_root_8_7_8_b7_b8
            · exact ok_root_8_7_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
            · exact ok_root_8_7_8_b7_b10
            · exact ok_root_8_7_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
            · exact ok_root_8_7_8_b7_b12
            · exact ok_root_8_7_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
            · exact ok_root_8_7_8_b7_b14
            · exact ok_root_8_7_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1564)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_8_7_8_b7_b16
            · exact ok_root_8_7_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_8_7_8_b7_b18
            · exact ok_root_8_7_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
            · exact ok_root_8_7_8_b7_b20
            · exact ok_root_8_7_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_8_7_8_b7_b22
            · exact ok_root_8_7_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
            · exact ok_root_8_7_8_b7_b24
            · exact ok_root_8_7_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
            · exact ok_root_8_7_8_b7_b26
            · exact ok_root_8_7_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_8_7_8_b7_b28
            · exact ok_root_8_7_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_8_7_8_b7_b30
            · exact ok_root_8_7_8_b7_b31

private theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_8.l suffix1719 = some suffix1720 := by decide +kernel

private theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_8.r suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_8.l suffix1721 = some suffix1721 := by decide +kernel

private theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_8.r suffix1721 = some suffix1722 := by decide +kernel

private theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_8.l suffix1722 = some suffix1723 := by decide +kernel

private theorem ok_root_8_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_8.r suffix1723 = some suffix1729 := by decide +kernel

private theorem ok_root_8_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_8.l suffix1729 = some suffix1734 := by decide +kernel

private theorem ok_root_8_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_8.r suffix1734 = some suffix1752 := by decide +kernel

private theorem ok_root_8_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_8.l suffix1752 = some suffix1753 := by decide +kernel

private theorem ok_root_8_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_8.r suffix1753 = some suffix1754 := by decide +kernel

private theorem ok_root_8_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_8.l suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_8_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_8.r suffix1755 = some suffix1756 := by decide +kernel

private theorem ok_root_8_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_8.l suffix1756 = some suffix1757 := by decide +kernel

private theorem ok_root_8_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_8.r suffix1757 = some suffix1766 := by decide +kernel

private theorem ok_root_8_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_8.l suffix1766 = some suffix1773 := by decide +kernel

private theorem ok_root_8_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_8.r suffix1773 = some suffix1795 := by decide +kernel

private theorem ok_root_8_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_8.l suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_8_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_8.r suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_8_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_8.l suffix1797 = some suffix1797 := by decide +kernel

private theorem ok_root_8_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_8.r suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_8_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_8.l suffix1798 = some suffix1799 := by decide +kernel

private theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_8.r suffix1799 = some suffix1800 := by decide +kernel

private theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_8.l suffix1800 = some suffix1802 := by decide +kernel

private theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_8.r suffix1802 = some suffix1813 := by decide +kernel

private theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_5 T2_0 T3_8 T4_7 T5_8 suffix129 = some suffix1813 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_8 T4_7 T5_8 suffix130 = some suffix1813
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix141)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix187)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

private theorem ok_root_8_7_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_9.l suffix1814 = some suffix1817 := by decide +kernel

private theorem ok_root_8_7_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_9.r suffix1817 = some suffix1817 := by decide +kernel

private theorem ok_root_8_7_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_9.l suffix1817 = some suffix1828 := by decide +kernel

private theorem ok_root_8_7_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_9.r suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_8_7_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_9.l suffix1829 = some suffix1839 := by decide +kernel

private theorem ok_root_8_7_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_9.r suffix1839 = some suffix1839 := by decide +kernel

private theorem ok_root_8_7_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_9.l.l suffix1840 = some suffix1872 := by decide +kernel

private theorem ok_root_8_7_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_9.l.r suffix1872 = some suffix1873 := by decide +kernel

private theorem ok_root_8_7_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_9.l.l suffix1873 = some suffix1906 := by decide +kernel

private theorem ok_root_8_7_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_9.l.r suffix1906 = some suffix1907 := by decide +kernel

private theorem ok_root_8_7_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_9.l.l suffix1907 = some suffix1940 := by decide +kernel

private theorem ok_root_8_7_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_9.l.r suffix1940 = some suffix1941 := by decide +kernel

private theorem ok_root_8_7_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_9.l.l suffix1941 = some suffix1974 := by decide +kernel

private theorem ok_root_8_7_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_9.l.r suffix1974 = some suffix1975 := by decide +kernel

private theorem ok_root_8_7_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_9.l.l suffix1975 = some suffix1976 := by decide +kernel

private theorem ok_root_8_7_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_9.l.r suffix1976 = some suffix1977 := by decide +kernel

private theorem ok_root_8_7_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_9.l.l suffix1977 = some suffix1978 := by decide +kernel

private theorem ok_root_8_7_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_9.l.r suffix1978 = some suffix1979 := by decide +kernel

private theorem ok_root_8_7_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_9.l.l suffix1979 = some suffix2008 := by decide +kernel

private theorem ok_root_8_7_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2008 = some suffix2009 := by decide +kernel

private theorem ok_root_8_7_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2009 = some suffix2042 := by decide +kernel

private theorem ok_root_8_7_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2042 = some suffix2043 := by decide +kernel

private theorem ok_root_8_7_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_9.l.l suffix2043 = some suffix2044 := by decide +kernel

private theorem ok_root_8_7_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_9.l.r suffix2044 = some suffix2045 := by decide +kernel

private theorem ok_root_8_7_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_9.l.l suffix2045 = some suffix2046 := by decide +kernel

private theorem ok_root_8_7_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_9.l.r suffix2046 = some suffix2047 := by decide +kernel

private theorem ok_root_8_7_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.l T5_9.l.l suffix2047 = some suffix2079 := by decide +kernel

private theorem ok_root_8_7_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.l T5_9.l.r suffix2079 = some suffix2080 := by decide +kernel

private theorem ok_root_8_7_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.r T5_9.l.l suffix2080 = some suffix2113 := by decide +kernel

private theorem ok_root_8_7_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.r T5_9.l.r suffix2113 = some suffix2114 := by decide +kernel

private theorem ok_root_8_7_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.l T5_9.l.l suffix2114 = some suffix2115 := by decide +kernel

private theorem ok_root_8_7_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.l T5_9.l.r suffix2115 = some suffix2116 := by decide +kernel

private theorem ok_root_8_7_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.r T5_9.l.l suffix2116 = some suffix2117 := by decide +kernel

private theorem ok_root_8_7_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.r.r T5_9.l.r suffix2117 = some suffix2118 := by decide +kernel

private theorem ok_root_8_7_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.l T5_9.l.l suffix2118 = some suffix2143 := by decide +kernel

private theorem ok_root_8_7_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2143 = some suffix2144 := by decide +kernel

private theorem ok_root_8_7_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2144 = some suffix2177 := by decide +kernel

private theorem ok_root_8_7_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2177 = some suffix2178 := by decide +kernel

private theorem ok_root_8_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.l suffix1839 = some suffix2178 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.l suffix1840 = some suffix2178
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_8_7_9_b6_b0
            · exact ok_root_8_7_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
            · exact ok_root_8_7_9_b6_b2
            · exact ok_root_8_7_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_8_7_9_b6_b4
            · exact ok_root_8_7_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
            · exact ok_root_8_7_9_b6_b6
            · exact ok_root_8_7_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_8_7_9_b6_b8
            · exact ok_root_8_7_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
            · exact ok_root_8_7_9_b6_b10
            · exact ok_root_8_7_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
            · exact ok_root_8_7_9_b6_b12
            · exact ok_root_8_7_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_8_7_9_b6_b14
            · exact ok_root_8_7_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
            · exact ok_root_8_7_9_b6_b16
            · exact ok_root_8_7_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
            · exact ok_root_8_7_9_b6_b18
            · exact ok_root_8_7_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_8_7_9_b6_b20
            · exact ok_root_8_7_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
            · exact ok_root_8_7_9_b6_b22
            · exact ok_root_8_7_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
            · exact ok_root_8_7_9_b6_b24
            · exact ok_root_8_7_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
            · exact ok_root_8_7_9_b6_b26
            · exact ok_root_8_7_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2143)
            · exact ok_root_8_7_9_b6_b28
            · exact ok_root_8_7_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2177)
            · exact ok_root_8_7_9_b6_b30
            · exact ok_root_8_7_9_b6_b31

private theorem ok_root_8_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_9.r suffix2178 = some suffix2179 := by decide +kernel

private theorem ok_root_8_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_9.l suffix2179 = some suffix2179 := by decide +kernel

private theorem ok_root_8_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_7.l T5_9.r suffix2179 = some suffix2179 := by decide +kernel

private theorem ok_root_8_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_9.l suffix2179 = some suffix2180 := by decide +kernel

private theorem ok_root_8_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_7.r T5_9.r suffix2180 = some suffix2180 := by decide +kernel

private theorem ok_root_8_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_9.l suffix2180 = some suffix2181 := by decide +kernel

private theorem ok_root_8_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_7.l T5_9.r suffix2181 = some suffix2181 := by decide +kernel

private theorem ok_root_8_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_9.l suffix2181 = some suffix2191 := by decide +kernel

private theorem ok_root_8_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_7.r T5_9.r suffix2191 = some suffix2191 := by decide +kernel

private theorem ok_root_8_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_9.l suffix2191 = some suffix2192 := by decide +kernel

private theorem ok_root_8_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_7.l T5_9.r suffix2192 = some suffix2192 := by decide +kernel

private theorem ok_root_8_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_9.l suffix2192 = some suffix2193 := by decide +kernel

private theorem ok_root_8_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_7.r T5_9.r suffix2193 = some suffix2193 := by decide +kernel

private theorem ok_root_8_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_9.l suffix2193 = some suffix2194 := by decide +kernel

private theorem ok_root_8_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_7.l T5_9.r suffix2194 = some suffix2194 := by decide +kernel

private theorem ok_root_8_7_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_9.l suffix2194 = some suffix2209 := by decide +kernel

private theorem ok_root_8_7_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_7.r T5_9.r suffix2209 = some suffix2210 := by decide +kernel

private theorem ok_root_8_7_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_9.l suffix2210 = some suffix2210 := by decide +kernel

private theorem ok_root_8_7_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_7.l T5_9.r suffix2210 = some suffix2210 := by decide +kernel

private theorem ok_root_8_7_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_9.l suffix2210 = some suffix2210 := by decide +kernel

private theorem ok_root_8_7_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_7.r T5_9.r suffix2210 = some suffix2210 := by decide +kernel

private theorem ok_root_8_7_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_9.l suffix2210 = some suffix2211 := by decide +kernel

private theorem ok_root_8_7_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_7.l T5_9.r suffix2211 = some suffix2211 := by decide +kernel

private theorem ok_root_8_7_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_9.l suffix2211 = some suffix2212 := by decide +kernel

private theorem ok_root_8_7_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_7.r T5_9.r suffix2212 = some suffix2212 := by decide +kernel

private theorem ok_root_8_7_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_7.v).add T5_9.v) T1_5 T2_0 T3_8 T4_7 T5_9 suffix1813 = some suffix2212 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_8 T4_7 T5_9 suffix1814 = some suffix2212
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_8_7_9_b0
            · exact ok_root_8_7_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_8_7_9_b2
            · exact ok_root_8_7_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
            · exact ok_root_8_7_9_b4
            · exact ok_root_8_7_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
            · exact ok_root_8_7_9_b6
            · exact ok_root_8_7_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
            · exact ok_root_8_7_9_b8
            · exact ok_root_8_7_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_8_7_9_b10
            · exact ok_root_8_7_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
            · exact ok_root_8_7_9_b12
            · exact ok_root_8_7_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_8_7_9_b14
            · exact ok_root_8_7_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
            · exact ok_root_8_7_9_b16
            · exact ok_root_8_7_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_8_7_9_b18
            · exact ok_root_8_7_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_8_7_9_b20
            · exact ok_root_8_7_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
            · exact ok_root_8_7_9_b22
            · exact ok_root_8_7_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_8_7_9_b24
            · exact ok_root_8_7_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_8_7_9_b26
            · exact ok_root_8_7_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_8_7_9_b28
            · exact ok_root_8_7_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_8_7_9_b30
            · exact ok_root_8_7_9_b31

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix2212 = some suffix2213 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix123 = some suffix2213 := by
  have h12 : allH [] run_root_8_7 suffix2213 = some suffix2213 := rfl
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

private noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_8.v).add v.v) T1_5 T2_0 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix2213 = some suffix2214 := by decide +kernel

private theorem ok_root_8_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_8.l suffix2215 = some suffix2215 := by decide +kernel

private theorem ok_root_8_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_8.r suffix2215 = some suffix2219 := by decide +kernel

private theorem ok_root_8_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_8.l suffix2219 = some suffix2219 := by decide +kernel

private theorem ok_root_8_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_8.r suffix2219 = some suffix2219 := by decide +kernel

private theorem ok_root_8_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.l suffix2219 = some suffix2225 := by decide +kernel

private theorem ok_root_8_8_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.l suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_8_8_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.r suffix2227 = some suffix2258 := by decide +kernel

private theorem ok_root_8_8_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.l suffix2258 = some suffix2258 := by decide +kernel

private theorem ok_root_8_8_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.r suffix2258 = some suffix2259 := by decide +kernel

private theorem ok_root_8_8_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.l suffix2259 = some suffix2292 := by decide +kernel

private theorem ok_root_8_8_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.r suffix2292 = some suffix2325 := by decide +kernel

private theorem ok_root_8_8_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.l suffix2325 = some suffix2326 := by decide +kernel

private theorem ok_root_8_8_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.r suffix2326 = some suffix2327 := by decide +kernel

private theorem ok_root_8_8_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.l suffix2327 = some suffix2328 := by decide +kernel

private theorem ok_root_8_8_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.r suffix2328 = some suffix2329 := by decide +kernel

private theorem ok_root_8_8_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.l suffix2329 = some suffix2329 := by decide +kernel

private theorem ok_root_8_8_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.r suffix2329 = some suffix2330 := by decide +kernel

private theorem ok_root_8_8_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.l suffix2330 = some suffix2331 := by decide +kernel

private theorem ok_root_8_8_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.r suffix2331 = some suffix2364 := by decide +kernel

private theorem ok_root_8_8_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.l suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_8_8_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.r suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_8_8_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.l suffix2366 = some suffix2367 := by decide +kernel

private theorem ok_root_8_8_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_8.r.r suffix2367 = some suffix2368 := by decide +kernel

private theorem ok_root_8_8_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.l suffix2368 = some suffix2368 := by decide +kernel

private theorem ok_root_8_8_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_8.r.r suffix2368 = some suffix2369 := by decide +kernel

private theorem ok_root_8_8_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.l suffix2369 = some suffix2392 := by decide +kernel

private theorem ok_root_8_8_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_8.r.r suffix2392 = some suffix2425 := by decide +kernel

private theorem ok_root_8_8_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.l suffix2425 = some suffix2426 := by decide +kernel

private theorem ok_root_8_8_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_8.r.r suffix2426 = some suffix2427 := by decide +kernel

private theorem ok_root_8_8_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.l suffix2427 = some suffix2428 := by decide +kernel

private theorem ok_root_8_8_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_8.r.r suffix2428 = some suffix2429 := by decide +kernel

private theorem ok_root_8_8_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.l suffix2429 = some suffix2429 := by decide +kernel

private theorem ok_root_8_8_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_8.r.r suffix2429 = some suffix2430 := by decide +kernel

private theorem ok_root_8_8_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.l suffix2430 = some suffix2450 := by decide +kernel

private theorem ok_root_8_8_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_8.r.r suffix2450 = some suffix2483 := by decide +kernel

private theorem ok_root_8_8_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.l suffix2483 = some suffix2484 := by decide +kernel

private theorem ok_root_8_8_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_8.r.r suffix2484 = some suffix2485 := by decide +kernel

private theorem ok_root_8_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.r suffix2225 = some suffix2485 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_8.l T5_8.r suffix2226 = some suffix2485
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_8_8_8_b5_b0
            · exact ok_root_8_8_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
            · exact ok_root_8_8_8_b5_b2
            · exact ok_root_8_8_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_8_8_8_b5_b4
            · exact ok_root_8_8_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_8_8_8_b5_b6
            · exact ok_root_8_8_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_8_8_8_b5_b8
            · exact ok_root_8_8_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
            · exact ok_root_8_8_8_b5_b10
            · exact ok_root_8_8_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
            · exact ok_root_8_8_8_b5_b12
            · exact ok_root_8_8_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_8_8_8_b5_b14
            · exact ok_root_8_8_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
            · exact ok_root_8_8_8_b5_b16
            · exact ok_root_8_8_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_8_8_8_b5_b18
            · exact ok_root_8_8_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_8_8_8_b5_b20
            · exact ok_root_8_8_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
            · exact ok_root_8_8_8_b5_b22
            · exact ok_root_8_8_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
            · exact ok_root_8_8_8_b5_b24
            · exact ok_root_8_8_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_8_8_8_b5_b26
            · exact ok_root_8_8_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2450)
            · exact ok_root_8_8_8_b5_b28
            · exact ok_root_8_8_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
            · exact ok_root_8_8_8_b5_b30
            · exact ok_root_8_8_8_b5_b31

private theorem ok_root_8_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_8.l suffix2485 = some suffix2485 := by decide +kernel

private theorem ok_root_8_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_8.r suffix2485 = some suffix2488 := by decide +kernel

private theorem ok_root_8_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_8.l suffix2488 = some suffix2488 := by decide +kernel

private theorem ok_root_8_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_8.r suffix2488 = some suffix2488 := by decide +kernel

private theorem ok_root_8_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_8.l suffix2488 = some suffix2488 := by decide +kernel

private theorem ok_root_8_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_8.r suffix2488 = some suffix2488 := by decide +kernel

private theorem ok_root_8_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_8.l suffix2488 = some suffix2489 := by decide +kernel

private theorem ok_root_8_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_8.r suffix2489 = some suffix2498 := by decide +kernel

private theorem ok_root_8_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_8.l suffix2498 = some suffix2498 := by decide +kernel

private theorem ok_root_8_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_8.r suffix2498 = some suffix2498 := by decide +kernel

private theorem ok_root_8_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_8.l suffix2498 = some suffix2498 := by decide +kernel

private theorem ok_root_8_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_8.r suffix2498 = some suffix2499 := by decide +kernel

private theorem ok_root_8_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_8.l suffix2499 = some suffix2499 := by decide +kernel

private theorem ok_root_8_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_8.r suffix2499 = some suffix2499 := by decide +kernel

private theorem ok_root_8_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_8.l suffix2499 = some suffix2500 := by decide +kernel

private theorem ok_root_8_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_8.r suffix2500 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_8.l suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_8.r suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_8.l suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_8.r suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_8.l suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_8.r suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_8.l suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_8_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_8.r suffix2510 = some suffix2515 := by decide +kernel

private theorem ok_root_8_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_8.l suffix2515 = some suffix2515 := by decide +kernel

private theorem ok_root_8_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_8.r suffix2515 = some suffix2515 := by decide +kernel

private theorem ok_root_8_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_8.v).add T5_8.v) T1_5 T2_0 T3_8 T4_8 T5_8 suffix2214 = some suffix2515 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_8 T4_8 T5_8 suffix2215 = some suffix2515
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_8_8_8_b0
            · exact ok_root_8_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_8_8_8_b2
            · exact ok_root_8_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_8_8_8_b4
            · exact ok_root_8_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2485)
            · exact ok_root_8_8_8_b6
            · exact ok_root_8_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_8_8_b8
            · exact ok_root_8_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_8_8_8_b10
            · exact ok_root_8_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
            · exact ok_root_8_8_8_b12
            · exact ok_root_8_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_8_8_8_b14
            · exact ok_root_8_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_8_8_8_b16
            · exact ok_root_8_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
            · exact ok_root_8_8_8_b18
            · exact ok_root_8_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_8_8_8_b20
            · exact ok_root_8_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b22
            · exact ok_root_8_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b24
            · exact ok_root_8_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b26
            · exact ok_root_8_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_8_8_8_b28
            · exact ok_root_8_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_8_8_8_b30
            · exact ok_root_8_8_8_b31

private theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_9.l suffix2516 = some suffix2521 := by decide +kernel

private theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_8.l T5_9.r suffix2521 = some suffix2522 := by decide +kernel

private theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_9.l suffix2522 = some suffix2522 := by decide +kernel

private theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.l T4_8.r T5_9.r suffix2522 = some suffix2522 := by decide +kernel

private theorem ok_root_8_8_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix2523 = some suffix2556 := by decide +kernel

private theorem ok_root_8_8_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix2556 = some suffix2557 := by decide +kernel

private theorem ok_root_8_8_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix2557 = some suffix2558 := by decide +kernel

private theorem ok_root_8_8_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix2558 = some suffix2559 := by decide +kernel

private theorem ok_root_8_8_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix2559 = some suffix2592 := by decide +kernel

private theorem ok_root_8_8_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix2592 = some suffix2625 := by decide +kernel

private theorem ok_root_8_8_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix2625 = some suffix2658 := by decide +kernel

private theorem ok_root_8_8_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_8_8_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_8_8_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix2660 = some suffix2661 := by decide +kernel

private theorem ok_root_8_8_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_8_8_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix2662 = some suffix2663 := by decide +kernel

private theorem ok_root_8_8_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix2663 = some suffix2696 := by decide +kernel

private theorem ok_root_8_8_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix2696 = some suffix2697 := by decide +kernel

private theorem ok_root_8_8_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix2697 = some suffix2698 := by decide +kernel

private theorem ok_root_8_8_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix2698 = some suffix2699 := by decide +kernel

private theorem ok_root_8_8_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix2699 = some suffix2700 := by decide +kernel

private theorem ok_root_8_8_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix2700 = some suffix2701 := by decide +kernel

private theorem ok_root_8_8_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix2701 = some suffix2702 := by decide +kernel

private theorem ok_root_8_8_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix2702 = some suffix2703 := by decide +kernel

private theorem ok_root_8_8_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix2703 = some suffix2736 := by decide +kernel

private theorem ok_root_8_8_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix2736 = some suffix2737 := by decide +kernel

private theorem ok_root_8_8_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix2737 = some suffix2738 := by decide +kernel

private theorem ok_root_8_8_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix2738 = some suffix2739 := by decide +kernel

private theorem ok_root_8_8_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix2739 = some suffix2740 := by decide +kernel

private theorem ok_root_8_8_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix2740 = some suffix2741 := by decide +kernel

private theorem ok_root_8_8_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix2741 = some suffix2742 := by decide +kernel

private theorem ok_root_8_8_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_8_8_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix2743 = some suffix2776 := by decide +kernel

private theorem ok_root_8_8_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix2776 = some suffix2777 := by decide +kernel

private theorem ok_root_8_8_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix2777 = some suffix2778 := by decide +kernel

private theorem ok_root_8_8_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix2778 = some suffix2779 := by decide +kernel

private theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.l suffix2522 = some suffix2779 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.l suffix2523 = some suffix2779
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_8_8_9_b4_b0
            · exact ok_root_8_8_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2558)
            · exact ok_root_8_8_9_b4_b2
            · exact ok_root_8_8_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_8_9_b4_b4
            · exact ok_root_8_8_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_8_8_9_b4_b6
            · exact ok_root_8_8_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_8_8_9_b4_b8
            · exact ok_root_8_8_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_8_8_9_b4_b10
            · exact ok_root_8_8_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_8_8_9_b4_b12
            · exact ok_root_8_8_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_8_9_b4_b14
            · exact ok_root_8_8_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
            · exact ok_root_8_8_9_b4_b16
            · exact ok_root_8_8_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
            · exact ok_root_8_8_9_b4_b18
            · exact ok_root_8_8_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
            · exact ok_root_8_8_9_b4_b20
            · exact ok_root_8_8_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_8_8_9_b4_b22
            · exact ok_root_8_8_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
            · exact ok_root_8_8_9_b4_b24
            · exact ok_root_8_8_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_8_8_9_b4_b26
            · exact ok_root_8_8_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_8_8_9_b4_b28
            · exact ok_root_8_8_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
            · exact ok_root_8_8_9_b4_b30
            · exact ok_root_8_8_9_b4_b31

private theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_8.l T5_9.r suffix2779 = some suffix2793 := by decide +kernel

private theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_9.l suffix2793 = some suffix2804 := by decide +kernel

private theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_8.r T4_8.r T5_9.r suffix2804 = some suffix2805 := by decide +kernel

private theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_9.l suffix2805 = some suffix2805 := by decide +kernel

private theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_8.l T5_9.r suffix2805 = some suffix2805 := by decide +kernel

private theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_9.l suffix2805 = some suffix2805 := by decide +kernel

private theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.l T4_8.r T5_9.r suffix2805 = some suffix2805 := by decide +kernel

private theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_9.l suffix2805 = some suffix2816 := by decide +kernel

private theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_8.l T5_9.r suffix2816 = some suffix2817 := by decide +kernel

private theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_9.l suffix2817 = some suffix2818 := by decide +kernel

private theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_8.r T4_8.r T5_9.r suffix2818 = some suffix2819 := by decide +kernel

private theorem ok_root_8_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_9.l suffix2819 = some suffix2820 := by decide +kernel

private theorem ok_root_8_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_8.l T5_9.r suffix2820 = some suffix2820 := by decide +kernel

private theorem ok_root_8_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_9.l suffix2820 = some suffix2820 := by decide +kernel

private theorem ok_root_8_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.l T4_8.r T5_9.r suffix2820 = some suffix2820 := by decide +kernel

private theorem ok_root_8_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_9.l suffix2820 = some suffix2834 := by decide +kernel

private theorem ok_root_8_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_8.l T5_9.r suffix2834 = some suffix2835 := by decide +kernel

private theorem ok_root_8_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_9.l suffix2835 = some suffix2836 := by decide +kernel

private theorem ok_root_8_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_8.r T4_8.r T5_9.r suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_8_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_9.l suffix2837 = some suffix2837 := by decide +kernel

private theorem ok_root_8_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_8.l T5_9.r suffix2837 = some suffix2837 := by decide +kernel

private theorem ok_root_8_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_9.l suffix2837 = some suffix2837 := by decide +kernel

private theorem ok_root_8_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.l T4_8.r T5_9.r suffix2837 = some suffix2837 := by decide +kernel

private theorem ok_root_8_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_9.l suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_8_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_8.l T5_9.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_8_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_9.l suffix2839 = some suffix2840 := by decide +kernel

private theorem ok_root_8_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_8.r T4_8.r T5_9.r suffix2840 = some suffix2841 := by decide +kernel

private theorem ok_root_8_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_8.v).add T5_9.v) T1_5 T2_0 T3_8 T4_8 T5_9 suffix2515 = some suffix2841 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_8 T4_8 T5_9 suffix2516 = some suffix2841
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
            · exact ok_root_8_8_9_b0
            · exact ok_root_8_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_8_8_9_b2
            · exact ok_root_8_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
            · exact ok_root_8_8_9_b4
            · exact ok_root_8_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
            · exact ok_root_8_8_9_b6
            · exact ok_root_8_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_8_8_9_b8
            · exact ok_root_8_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_8_8_9_b10
            · exact ok_root_8_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2816)
            · exact ok_root_8_8_9_b12
            · exact ok_root_8_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_8_8_9_b14
            · exact ok_root_8_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_8_8_9_b16
            · exact ok_root_8_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_8_8_9_b18
            · exact ok_root_8_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_8_8_9_b20
            · exact ok_root_8_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_8_8_9_b22
            · exact ok_root_8_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
            · exact ok_root_8_8_9_b24
            · exact ok_root_8_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
            · exact ok_root_8_8_9_b26
            · exact ok_root_8_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_8_8_9_b28
            · exact ok_root_8_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_8_8_9_b30
            · exact ok_root_8_8_9_b31

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix2841 = some suffix2844 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2213 = some suffix2844 := by
  have h12 : allH [] run_root_8_8 suffix2844 = some suffix2844 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2844 = some suffix2847 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix110 = some suffix2847 := by
  have h12 : allH [] run_root_8 suffix2847 = some suffix2847 := rfl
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

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add v.v) T1_5 T2_0 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix2847 = some suffix2847 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix2847 = some suffix2851 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add T4_7.v).add v.v) T1_5 T2_0 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix2851 = some suffix2851 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix2851 = some suffix2854 := by decide +kernel

private theorem ok_root_9_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.l T4_7.l T5_8.l suffix2855 = some suffix2861 := by decide +kernel

private theorem ok_root_9_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.l T4_7.l T5_8.r suffix2861 = some suffix2968 := by decide +kernel

private theorem ok_root_9_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.l T4_7.r T5_8.l suffix2968 = some suffix3127 := by decide +kernel

private theorem ok_root_9_7_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l suffix3128 = some suffix3161 := by decide +kernel

private theorem ok_root_9_7_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r suffix3161 = some suffix3194 := by decide +kernel

private theorem ok_root_9_7_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l suffix3194 = some suffix3227 := by decide +kernel

private theorem ok_root_9_7_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r suffix3227 = some suffix3260 := by decide +kernel

private theorem ok_root_9_7_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l suffix3260 = some suffix3281 := by decide +kernel

private theorem ok_root_9_7_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r suffix3281 = some suffix3306 := by decide +kernel

private theorem ok_root_9_7_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l suffix3306 = some suffix3337 := by decide +kernel

private theorem ok_root_9_7_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r suffix3337 = some suffix3370 := by decide +kernel

private theorem ok_root_9_7_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l suffix3370 = some suffix3403 := by decide +kernel

private theorem ok_root_9_7_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r suffix3403 = some suffix3436 := by decide +kernel

private theorem ok_root_9_7_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l suffix3436 = some suffix3469 := by decide +kernel

private theorem ok_root_9_7_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r suffix3469 = some suffix3502 := by decide +kernel

private theorem ok_root_9_7_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l suffix3502 = some suffix3525 := by decide +kernel

private theorem ok_root_9_7_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r suffix3525 = some suffix3550 := by decide +kernel

private theorem ok_root_9_7_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l suffix3550 = some suffix3583 := by decide +kernel

private theorem ok_root_9_7_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r suffix3583 = some suffix3616 := by decide +kernel

private theorem ok_root_9_7_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.l suffix3616 = some suffix3645 := by decide +kernel

private theorem ok_root_9_7_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.l T5_8.r.r suffix3645 = some suffix3678 := by decide +kernel

private theorem ok_root_9_7_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.l suffix3678 = some suffix3709 := by decide +kernel

private theorem ok_root_9_7_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.r T5_8.r.r suffix3709 = some suffix3742 := by decide +kernel

private theorem ok_root_9_7_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.l suffix3742 = some suffix3747 := by decide +kernel

private theorem ok_root_9_7_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.l T5_8.r.r suffix3747 = some suffix3748 := by decide +kernel

private theorem ok_root_9_7_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.l suffix3748 = some suffix3759 := by decide +kernel

private theorem ok_root_9_7_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.r T5_8.r.r suffix3759 = some suffix3788 := by decide +kernel

private theorem ok_root_9_7_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.l suffix3788 = some suffix3821 := by decide +kernel

private theorem ok_root_9_7_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.l T5_8.r.r suffix3821 = some suffix3854 := by decide +kernel

private theorem ok_root_9_7_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.l suffix3854 = some suffix3887 := by decide +kernel

private theorem ok_root_9_7_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.r T5_8.r.r suffix3887 = some suffix3920 := by decide +kernel

private theorem ok_root_9_7_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.l suffix3920 = some suffix3937 := by decide +kernel

private theorem ok_root_9_7_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.l T5_8.r.r suffix3937 = some suffix3962 := by decide +kernel

private theorem ok_root_9_7_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.l suffix3962 = some suffix3993 := by decide +kernel

private theorem ok_root_9_7_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.r T5_8.r.r suffix3993 = some suffix4026 := by decide +kernel

private theorem ok_root_9_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.l T4_7.r T5_8.r suffix3127 = some suffix4026 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.l T4_7.r T5_8.r suffix3128 = some suffix4026
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3260)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_9_7_8_b3_b0
            · exact ok_root_9_7_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_9_7_8_b3_b2
            · exact ok_root_9_7_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_9_7_8_b3_b4
            · exact ok_root_9_7_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
            · exact ok_root_9_7_8_b3_b6
            · exact ok_root_9_7_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
            · exact ok_root_9_7_8_b3_b8
            · exact ok_root_9_7_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3469)
            · exact ok_root_9_7_8_b3_b10
            · exact ok_root_9_7_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3525)
            · exact ok_root_9_7_8_b3_b12
            · exact ok_root_9_7_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
            · exact ok_root_9_7_8_b3_b14
            · exact ok_root_9_7_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
            · exact ok_root_9_7_8_b3_b16
            · exact ok_root_9_7_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3709)
            · exact ok_root_9_7_8_b3_b18
            · exact ok_root_9_7_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
            · exact ok_root_9_7_8_b3_b20
            · exact ok_root_9_7_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
            · exact ok_root_9_7_8_b3_b22
            · exact ok_root_9_7_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
            · exact ok_root_9_7_8_b3_b24
            · exact ok_root_9_7_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_9_7_8_b3_b26
            · exact ok_root_9_7_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
            · exact ok_root_9_7_8_b3_b28
            · exact ok_root_9_7_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3993)
            · exact ok_root_9_7_8_b3_b30
            · exact ok_root_9_7_8_b3_b31

private theorem ok_root_9_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.r T4_7.l T5_8.l suffix4026 = some suffix4026 := by decide +kernel

private theorem ok_root_9_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.r T4_7.l T5_8.r suffix4026 = some suffix4027 := by decide +kernel

private theorem ok_root_9_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.r T4_7.r T5_8.l suffix4027 = some suffix4031 := by decide +kernel

private theorem ok_root_9_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.r T4_7.r T5_8.r suffix4031 = some suffix4110 := by decide +kernel

private theorem ok_root_9_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.l T4_7.l T5_8.l suffix4110 = some suffix4113 := by decide +kernel

private theorem ok_root_9_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.l T4_7.l T5_8.r suffix4113 = some suffix4122 := by decide +kernel

private theorem ok_root_9_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.l T4_7.r T5_8.l suffix4122 = some suffix4131 := by decide +kernel

private theorem ok_root_9_7_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_7.r.l T5_8.r.l suffix4132 = some suffix4146 := by decide +kernel

private theorem ok_root_9_7_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_7.r.l T5_8.r.r suffix4146 = some suffix4147 := by decide +kernel

private theorem ok_root_9_7_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_7.r.r T5_8.r.l suffix4147 = some suffix4170 := by decide +kernel

private theorem ok_root_9_7_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_7.r.r T5_8.r.r suffix4170 = some suffix4203 := by decide +kernel

private theorem ok_root_9_7_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_7.r.l T5_8.r.l suffix4203 = some suffix4208 := by decide +kernel

private theorem ok_root_9_7_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_7.r.l T5_8.r.r suffix4208 = some suffix4209 := by decide +kernel

private theorem ok_root_9_7_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_7.r.r T5_8.r.l suffix4209 = some suffix4233 := by decide +kernel

private theorem ok_root_9_7_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_7.r.r T5_8.r.r suffix4233 = some suffix4266 := by decide +kernel

private theorem ok_root_9_7_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_7.r.l T5_8.r.l suffix4266 = some suffix4266 := by decide +kernel

private theorem ok_root_9_7_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_7.r.l T5_8.r.r suffix4266 = some suffix4267 := by decide +kernel

private theorem ok_root_9_7_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_7.r.r T5_8.r.l suffix4267 = some suffix4268 := by decide +kernel

private theorem ok_root_9_7_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_7.r.r T5_8.r.r suffix4268 = some suffix4269 := by decide +kernel

private theorem ok_root_9_7_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_7.r.l T5_8.r.l suffix4269 = some suffix4269 := by decide +kernel

private theorem ok_root_9_7_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_7.r.l T5_8.r.r suffix4269 = some suffix4270 := by decide +kernel

private theorem ok_root_9_7_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_7.r.r T5_8.r.l suffix4270 = some suffix4271 := by decide +kernel

private theorem ok_root_9_7_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_7.r.r T5_8.r.r suffix4271 = some suffix4272 := by decide +kernel

private theorem ok_root_9_7_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_7.r.l T5_8.r.l suffix4272 = some suffix4291 := by decide +kernel

private theorem ok_root_9_7_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_7.r.l T5_8.r.r suffix4291 = some suffix4316 := by decide +kernel

private theorem ok_root_9_7_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_7.r.r T5_8.r.l suffix4316 = some suffix4343 := by decide +kernel

private theorem ok_root_9_7_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_7.r.r T5_8.r.r suffix4343 = some suffix4376 := by decide +kernel

private theorem ok_root_9_7_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_7.r.l T5_8.r.l suffix4376 = some suffix4386 := by decide +kernel

private theorem ok_root_9_7_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_7.r.l T5_8.r.r suffix4386 = some suffix4403 := by decide +kernel

private theorem ok_root_9_7_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_7.r.r T5_8.r.l suffix4403 = some suffix4432 := by decide +kernel

private theorem ok_root_9_7_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_7.r.r T5_8.r.r suffix4432 = some suffix4465 := by decide +kernel

private theorem ok_root_9_7_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_7.r.l T5_8.r.l suffix4465 = some suffix4466 := by decide +kernel

private theorem ok_root_9_7_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_7.r.l T5_8.r.r suffix4466 = some suffix4467 := by decide +kernel

private theorem ok_root_9_7_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_7.r.r T5_8.r.l suffix4467 = some suffix4468 := by decide +kernel

private theorem ok_root_9_7_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_7.r.r T5_8.r.r suffix4468 = some suffix4469 := by decide +kernel

private theorem ok_root_9_7_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_7.r.l T5_8.r.l suffix4469 = some suffix4470 := by decide +kernel

private theorem ok_root_9_7_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_7.r.l T5_8.r.r suffix4470 = some suffix4471 := by decide +kernel

private theorem ok_root_9_7_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_7.r.r T5_8.r.l suffix4471 = some suffix4472 := by decide +kernel

private theorem ok_root_9_7_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_7.r.r T5_8.r.r suffix4472 = some suffix4473 := by decide +kernel

private theorem ok_root_9_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.l T4_7.r T5_8.r suffix4131 = some suffix4473 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.r T3_9.l T4_7.r T5_8.r suffix4132 = some suffix4473
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_9_7_8_b11_b0
            · exact ok_root_9_7_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
            · exact ok_root_9_7_8_b11_b2
            · exact ok_root_9_7_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4208)
            · exact ok_root_9_7_8_b11_b4
            · exact ok_root_9_7_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4233)
            · exact ok_root_9_7_8_b11_b6
            · exact ok_root_9_7_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
            · exact ok_root_9_7_8_b11_b8
            · exact ok_root_9_7_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_9_7_8_b11_b10
            · exact ok_root_9_7_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
            · exact ok_root_9_7_8_b11_b12
            · exact ok_root_9_7_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
            · exact ok_root_9_7_8_b11_b14
            · exact ok_root_9_7_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
            · exact ok_root_9_7_8_b11_b16
            · exact ok_root_9_7_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
            · exact ok_root_9_7_8_b11_b18
            · exact ok_root_9_7_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4386)
            · exact ok_root_9_7_8_b11_b20
            · exact ok_root_9_7_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4432)
            · exact ok_root_9_7_8_b11_b22
            · exact ok_root_9_7_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
            · exact ok_root_9_7_8_b11_b24
            · exact ok_root_9_7_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
            · exact ok_root_9_7_8_b11_b26
            · exact ok_root_9_7_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
            · exact ok_root_9_7_8_b11_b28
            · exact ok_root_9_7_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4472)
            · exact ok_root_9_7_8_b11_b30
            · exact ok_root_9_7_8_b11_b31

private theorem ok_root_9_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.r T4_7.l T5_8.l suffix4473 = some suffix4473 := by decide +kernel

private theorem ok_root_9_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.r T4_7.l T5_8.r suffix4473 = some suffix4474 := by decide +kernel

private theorem ok_root_9_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.r T4_7.r T5_8.l suffix4474 = some suffix4477 := by decide +kernel

private theorem ok_root_9_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.r T4_7.r T5_8.r suffix4477 = some suffix4549 := by decide +kernel

private theorem ok_root_9_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.l T4_7.l T5_8.l suffix4549 = some suffix4550 := by decide +kernel

private theorem ok_root_9_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.l T4_7.l T5_8.r suffix4550 = some suffix4555 := by decide +kernel

private theorem ok_root_9_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.l T4_7.r T5_8.l suffix4555 = some suffix4561 := by decide +kernel

private theorem ok_root_9_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.l T4_7.r T5_8.r suffix4561 = some suffix4683 := by decide +kernel

private theorem ok_root_9_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.r T4_7.l T5_8.l suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.r T4_7.l T5_8.r suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.r T4_7.r T5_8.l suffix4683 = some suffix4683 := by decide +kernel

private theorem ok_root_9_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.r T4_7.r T5_8.r suffix4683 = some suffix4685 := by decide +kernel

private theorem ok_root_9_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.l T4_7.l T5_8.l suffix4685 = some suffix4686 := by decide +kernel

private theorem ok_root_9_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.l T4_7.l T5_8.r suffix4686 = some suffix4689 := by decide +kernel

private theorem ok_root_9_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.l T4_7.r T5_8.l suffix4689 = some suffix4693 := by decide +kernel

private theorem ok_root_9_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.l T4_7.r T5_8.r suffix4693 = some suffix4800 := by decide +kernel

private theorem ok_root_9_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.r T4_7.l T5_8.l suffix4800 = some suffix4800 := by decide +kernel

private theorem ok_root_9_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.r T4_7.l T5_8.r suffix4800 = some suffix4801 := by decide +kernel

private theorem ok_root_9_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.r T4_7.r T5_8.l suffix4801 = some suffix4802 := by decide +kernel

private theorem ok_root_9_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.r T4_7.r T5_8.r suffix4802 = some suffix4822 := by decide +kernel

private theorem ok_root_9_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add T4_7.v).add T5_8.v) T1_5 T2_0 T3_9 T4_7 T5_8 suffix2854 = some suffix4822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_9 T4_7 T5_8 suffix2855 = some suffix4822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4549)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2861)
            · exact ok_root_9_7_8_b0
            · exact ok_root_9_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_9_7_8_b2
            · exact ok_root_9_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4026)
            · exact ok_root_9_7_8_b4
            · exact ok_root_9_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
            · exact ok_root_9_7_8_b6
            · exact ok_root_9_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
            · exact ok_root_9_7_8_b8
            · exact ok_root_9_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_9_7_8_b10
            · exact ok_root_9_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4473)
            · exact ok_root_9_7_8_b12
            · exact ok_root_9_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4477)
            · exact ok_root_9_7_8_b14
            · exact ok_root_9_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4550)
            · exact ok_root_9_7_8_b16
            · exact ok_root_9_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4561)
            · exact ok_root_9_7_8_b18
            · exact ok_root_9_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
            · exact ok_root_9_7_8_b20
            · exact ok_root_9_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
            · exact ok_root_9_7_8_b22
            · exact ok_root_9_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4686)
            · exact ok_root_9_7_8_b24
            · exact ok_root_9_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
            · exact ok_root_9_7_8_b26
            · exact ok_root_9_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4800)
            · exact ok_root_9_7_8_b28
            · exact ok_root_9_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
            · exact ok_root_9_7_8_b30
            · exact ok_root_9_7_8_b31

private theorem ok_root_9_7_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.l T4_7.l T5_9.l suffix4823 = some suffix4828 := by decide +kernel

private theorem ok_root_9_7_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.l T4_7.l T5_9.r suffix4828 = some suffix4828 := by decide +kernel

private theorem ok_root_9_7_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.l T5_9.l.l suffix4829 = some suffix4862 := by decide +kernel

private theorem ok_root_9_7_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.l T5_9.l.r suffix4862 = some suffix4863 := by decide +kernel

private theorem ok_root_9_7_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.r T5_9.l.l suffix4863 = some suffix4896 := by decide +kernel

private theorem ok_root_9_7_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_7.r.r T5_9.l.r suffix4896 = some suffix4897 := by decide +kernel

private theorem ok_root_9_7_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.l T5_9.l.l suffix4897 = some suffix4898 := by decide +kernel

private theorem ok_root_9_7_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.l T5_9.l.r suffix4898 = some suffix4899 := by decide +kernel

private theorem ok_root_9_7_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.r T5_9.l.l suffix4899 = some suffix4932 := by decide +kernel

private theorem ok_root_9_7_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_7.r.r T5_9.l.r suffix4932 = some suffix4933 := by decide +kernel

private theorem ok_root_9_7_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.l T5_9.l.l suffix4933 = some suffix4962 := by decide +kernel

private theorem ok_root_9_7_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.l T5_9.l.r suffix4962 = some suffix4963 := by decide +kernel

private theorem ok_root_9_7_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.r T5_9.l.l suffix4963 = some suffix4996 := by decide +kernel

private theorem ok_root_9_7_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_7.r.r T5_9.l.r suffix4996 = some suffix4997 := by decide +kernel

private theorem ok_root_9_7_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.l T5_9.l.l suffix4997 = some suffix4998 := by decide +kernel

private theorem ok_root_9_7_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.l T5_9.l.r suffix4998 = some suffix4999 := by decide +kernel

private theorem ok_root_9_7_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.r T5_9.l.l suffix4999 = some suffix5032 := by decide +kernel

private theorem ok_root_9_7_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_7.r.r T5_9.l.r suffix5032 = some suffix5033 := by decide +kernel

private theorem ok_root_9_7_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.l T5_9.l.l suffix5033 = some suffix5034 := by decide +kernel

private theorem ok_root_9_7_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.l T5_9.l.r suffix5034 = some suffix5035 := by decide +kernel

private theorem ok_root_9_7_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.r T5_9.l.l suffix5035 = some suffix5068 := by decide +kernel

private theorem ok_root_9_7_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_7.r.r T5_9.l.r suffix5068 = some suffix5069 := by decide +kernel

private theorem ok_root_9_7_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.l T5_9.l.l suffix5069 = some suffix5070 := by decide +kernel

private theorem ok_root_9_7_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.l T5_9.l.r suffix5070 = some suffix5070 := by decide +kernel

private theorem ok_root_9_7_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.r T5_9.l.l suffix5070 = some suffix5101 := by decide +kernel

private theorem ok_root_9_7_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_7.r.r T5_9.l.r suffix5101 = some suffix5102 := by decide +kernel

private theorem ok_root_9_7_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.l T5_9.l.l suffix5102 = some suffix5103 := by decide +kernel

private theorem ok_root_9_7_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.l T5_9.l.r suffix5103 = some suffix5104 := by decide +kernel

private theorem ok_root_9_7_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.r T5_9.l.l suffix5104 = some suffix5137 := by decide +kernel

private theorem ok_root_9_7_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_7.r.r T5_9.l.r suffix5137 = some suffix5138 := by decide +kernel

private theorem ok_root_9_7_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.l T5_9.l.l suffix5138 = some suffix5139 := by decide +kernel

private theorem ok_root_9_7_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.l T5_9.l.r suffix5139 = some suffix5140 := by decide +kernel

private theorem ok_root_9_7_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.r T5_9.l.l suffix5140 = some suffix5173 := by decide +kernel

private theorem ok_root_9_7_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_7.r.r T5_9.l.r suffix5173 = some suffix5174 := by decide +kernel

private theorem ok_root_9_7_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.l T4_7.r T5_9.l suffix4828 = some suffix5174 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.l T4_7.r T5_9.l suffix4829 = some suffix5174
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5033)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4862)
            · exact ok_root_9_7_9_b2_b0
            · exact ok_root_9_7_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
            · exact ok_root_9_7_9_b2_b2
            · exact ok_root_9_7_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_9_7_9_b2_b4
            · exact ok_root_9_7_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
            · exact ok_root_9_7_9_b2_b6
            · exact ok_root_9_7_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4962)
            · exact ok_root_9_7_9_b2_b8
            · exact ok_root_9_7_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4996)
            · exact ok_root_9_7_9_b2_b10
            · exact ok_root_9_7_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4998)
            · exact ok_root_9_7_9_b2_b12
            · exact ok_root_9_7_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
            · exact ok_root_9_7_9_b2_b14
            · exact ok_root_9_7_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5034)
            · exact ok_root_9_7_9_b2_b16
            · exact ok_root_9_7_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
            · exact ok_root_9_7_9_b2_b18
            · exact ok_root_9_7_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_9_7_9_b2_b20
            · exact ok_root_9_7_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5101)
            · exact ok_root_9_7_9_b2_b22
            · exact ok_root_9_7_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5103)
            · exact ok_root_9_7_9_b2_b24
            · exact ok_root_9_7_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_9_7_9_b2_b26
            · exact ok_root_9_7_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5139)
            · exact ok_root_9_7_9_b2_b28
            · exact ok_root_9_7_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_9_7_9_b2_b30
            · exact ok_root_9_7_9_b2_b31

private theorem ok_root_9_7_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.l T4_7.r T5_9.r suffix5174 = some suffix5175 := by decide +kernel

private theorem ok_root_9_7_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.r T4_7.l T5_9.l suffix5175 = some suffix5175 := by decide +kernel

private theorem ok_root_9_7_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.r T4_7.l T5_9.r suffix5175 = some suffix5175 := by decide +kernel

private theorem ok_root_9_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.r T4_7.r T5_9.l suffix5175 = some suffix5188 := by decide +kernel

private theorem ok_root_9_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.r T4_7.r T5_9.r suffix5188 = some suffix5189 := by decide +kernel

private theorem ok_root_9_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.l T4_7.l T5_9.l suffix5189 = some suffix5190 := by decide +kernel

private theorem ok_root_9_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.l T4_7.l T5_9.r suffix5190 = some suffix5190 := by decide +kernel

private theorem ok_root_9_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.l T4_7.r T5_9.l suffix5190 = some suffix5305 := by decide +kernel

private theorem ok_root_9_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.l T4_7.r T5_9.r suffix5305 = some suffix5306 := by decide +kernel

private theorem ok_root_9_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.r T4_7.l T5_9.l suffix5306 = some suffix5307 := by decide +kernel

private theorem ok_root_9_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.r T4_7.l T5_9.r suffix5307 = some suffix5307 := by decide +kernel

private theorem ok_root_9_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.r T4_7.r T5_9.l suffix5307 = some suffix5320 := by decide +kernel

private theorem ok_root_9_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.r T4_7.r T5_9.r suffix5320 = some suffix5321 := by decide +kernel

private theorem ok_root_9_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.l T4_7.l T5_9.l suffix5321 = some suffix5322 := by decide +kernel

private theorem ok_root_9_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.l T4_7.l T5_9.r suffix5322 = some suffix5322 := by decide +kernel

private theorem ok_root_9_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.l T4_7.r T5_9.l suffix5322 = some suffix5338 := by decide +kernel

private theorem ok_root_9_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.l T4_7.r T5_9.r suffix5338 = some suffix5339 := by decide +kernel

private theorem ok_root_9_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.r T4_7.l T5_9.l suffix5339 = some suffix5339 := by decide +kernel

private theorem ok_root_9_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.r T4_7.l T5_9.r suffix5339 = some suffix5339 := by decide +kernel

private theorem ok_root_9_7_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.r T4_7.r T5_9.l suffix5339 = some suffix5342 := by decide +kernel

private theorem ok_root_9_7_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.r T4_7.r T5_9.r suffix5342 = some suffix5342 := by decide +kernel

private theorem ok_root_9_7_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.l T4_7.l T5_9.l suffix5342 = some suffix5343 := by decide +kernel

private theorem ok_root_9_7_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.l T4_7.l T5_9.r suffix5343 = some suffix5343 := by decide +kernel

private theorem ok_root_9_7_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.l T4_7.r T5_9.l suffix5343 = some suffix5360 := by decide +kernel

private theorem ok_root_9_7_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.l T4_7.r T5_9.r suffix5360 = some suffix5361 := by decide +kernel

private theorem ok_root_9_7_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.r T4_7.l T5_9.l suffix5361 = some suffix5361 := by decide +kernel

private theorem ok_root_9_7_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.r T4_7.l T5_9.r suffix5361 = some suffix5361 := by decide +kernel

private theorem ok_root_9_7_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.r T4_7.r T5_9.l suffix5361 = some suffix5369 := by decide +kernel

private theorem ok_root_9_7_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.r T4_7.r T5_9.r suffix5369 = some suffix5370 := by decide +kernel

private theorem ok_root_9_7_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add T4_7.v).add T5_9.v) T1_5 T2_0 T3_9 T4_7 T5_9 suffix4822 = some suffix5370 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_9 T4_7 T5_9 suffix4823 = some suffix5370
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5321)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4828)
            · exact ok_root_9_7_9_b0
            · exact ok_root_9_7_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_9_7_9_b2
            · exact ok_root_9_7_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
            · exact ok_root_9_7_9_b4
            · exact ok_root_9_7_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5188)
            · exact ok_root_9_7_9_b6
            · exact ok_root_9_7_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
            · exact ok_root_9_7_9_b8
            · exact ok_root_9_7_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5305)
            · exact ok_root_9_7_9_b10
            · exact ok_root_9_7_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
            · exact ok_root_9_7_9_b12
            · exact ok_root_9_7_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
            · exact ok_root_9_7_9_b14
            · exact ok_root_9_7_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5322)
            · exact ok_root_9_7_9_b16
            · exact ok_root_9_7_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_9_7_9_b18
            · exact ok_root_9_7_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
            · exact ok_root_9_7_9_b20
            · exact ok_root_9_7_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5342)
            · exact ok_root_9_7_9_b22
            · exact ok_root_9_7_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5343)
            · exact ok_root_9_7_9_b24
            · exact ok_root_9_7_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
            · exact ok_root_9_7_9_b26
            · exact ok_root_9_7_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
            · exact ok_root_9_7_9_b28
            · exact ok_root_9_7_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5369)
            · exact ok_root_9_7_9_b30
            · exact ok_root_9_7_9_b31

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix5370 = some suffix5371 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix2851 = some suffix5371 := by
  have h12 : allH [] run_root_9_7 suffix5371 = some suffix5371 := rfl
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

private noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add T4_8.v).add v.v) T1_5 T2_0 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix5371 = some suffix5371 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix5371 = some suffix5372 := by decide +kernel

private theorem ok_root_9_8_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.l T4_8.l T5_8.l suffix5373 = some suffix5386 := by decide +kernel

private theorem ok_root_9_8_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l suffix5387 = some suffix5420 := by decide +kernel

private theorem ok_root_9_8_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r suffix5420 = some suffix5453 := by decide +kernel

private theorem ok_root_9_8_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l suffix5453 = some suffix5454 := by decide +kernel

private theorem ok_root_9_8_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r suffix5454 = some suffix5487 := by decide +kernel

private theorem ok_root_9_8_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l suffix5487 = some suffix5520 := by decide +kernel

private theorem ok_root_9_8_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r suffix5520 = some suffix5553 := by decide +kernel

private theorem ok_root_9_8_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l suffix5553 = some suffix5554 := by decide +kernel

private theorem ok_root_9_8_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r suffix5554 = some suffix5587 := by decide +kernel

private theorem ok_root_9_8_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l suffix5587 = some suffix5620 := by decide +kernel

private theorem ok_root_9_8_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r suffix5620 = some suffix5653 := by decide +kernel

private theorem ok_root_9_8_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l suffix5653 = some suffix5654 := by decide +kernel

private theorem ok_root_9_8_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r suffix5654 = some suffix5687 := by decide +kernel

private theorem ok_root_9_8_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l suffix5687 = some suffix5720 := by decide +kernel

private theorem ok_root_9_8_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r suffix5720 = some suffix5753 := by decide +kernel

private theorem ok_root_9_8_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l suffix5753 = some suffix5778 := by decide +kernel

private theorem ok_root_9_8_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r suffix5778 = some suffix5811 := by decide +kernel

private theorem ok_root_9_8_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.l suffix5811 = some suffix5842 := by decide +kernel

private theorem ok_root_9_8_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.l T5_8.r.r suffix5842 = some suffix5875 := by decide +kernel

private theorem ok_root_9_8_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.l suffix5875 = some suffix5876 := by decide +kernel

private theorem ok_root_9_8_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.r T5_8.r.r suffix5876 = some suffix5908 := by decide +kernel

private theorem ok_root_9_8_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.l suffix5908 = some suffix5925 := by decide +kernel

private theorem ok_root_9_8_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.l T5_8.r.r suffix5925 = some suffix5956 := by decide +kernel

private theorem ok_root_9_8_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.l suffix5956 = some suffix5957 := by decide +kernel

private theorem ok_root_9_8_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.r T5_8.r.r suffix5957 = some suffix5989 := by decide +kernel

private theorem ok_root_9_8_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.l suffix5989 = some suffix6021 := by decide +kernel

private theorem ok_root_9_8_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.l T5_8.r.r suffix6021 = some suffix6054 := by decide +kernel

private theorem ok_root_9_8_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.l suffix6054 = some suffix6055 := by decide +kernel

private theorem ok_root_9_8_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.r T5_8.r.r suffix6055 = some suffix6087 := by decide +kernel

private theorem ok_root_9_8_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.l suffix6087 = some suffix6118 := by decide +kernel

private theorem ok_root_9_8_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.l T5_8.r.r suffix6118 = some suffix6151 := by decide +kernel

private theorem ok_root_9_8_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.l suffix6151 = some suffix6170 := by decide +kernel

private theorem ok_root_9_8_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.r T5_8.r.r suffix6170 = some suffix6203 := by decide +kernel

private theorem ok_root_9_8_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.l T4_8.l T5_8.r suffix5386 = some suffix6203 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.l T4_8.l T5_8.r suffix5387 = some suffix6203
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5587)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5420)
            · exact ok_root_9_8_8_b1_b0
            · exact ok_root_9_8_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5454)
            · exact ok_root_9_8_8_b1_b2
            · exact ok_root_9_8_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5520)
            · exact ok_root_9_8_8_b1_b4
            · exact ok_root_9_8_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5554)
            · exact ok_root_9_8_8_b1_b6
            · exact ok_root_9_8_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5620)
            · exact ok_root_9_8_8_b1_b8
            · exact ok_root_9_8_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5654)
            · exact ok_root_9_8_8_b1_b10
            · exact ok_root_9_8_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5720)
            · exact ok_root_9_8_8_b1_b12
            · exact ok_root_9_8_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5778)
            · exact ok_root_9_8_8_b1_b14
            · exact ok_root_9_8_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5989)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5842)
            · exact ok_root_9_8_8_b1_b16
            · exact ok_root_9_8_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
            · exact ok_root_9_8_8_b1_b18
            · exact ok_root_9_8_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
            · exact ok_root_9_8_8_b1_b20
            · exact ok_root_9_8_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5957)
            · exact ok_root_9_8_8_b1_b22
            · exact ok_root_9_8_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6021)
            · exact ok_root_9_8_8_b1_b24
            · exact ok_root_9_8_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
            · exact ok_root_9_8_8_b1_b26
            · exact ok_root_9_8_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6118)
            · exact ok_root_9_8_8_b1_b28
            · exact ok_root_9_8_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6170)
            · exact ok_root_9_8_8_b1_b30
            · exact ok_root_9_8_8_b1_b31

private theorem ok_root_9_8_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.l T4_8.r T5_8.l suffix6203 = some suffix6204 := by decide +kernel

private theorem ok_root_9_8_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.l T4_8.r T5_8.r suffix6204 = some suffix6241 := by decide +kernel

private theorem ok_root_9_8_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.r T4_8.l T5_8.l suffix6241 = some suffix6246 := by decide +kernel

private theorem ok_root_9_8_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.l T5_8.r.l suffix6247 = some suffix6248 := by decide +kernel

private theorem ok_root_9_8_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.l T5_8.r.r suffix6248 = some suffix6278 := by decide +kernel

private theorem ok_root_9_8_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.r T5_8.r.l suffix6278 = some suffix6279 := by decide +kernel

private theorem ok_root_9_8_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.r T5_8.r.r suffix6279 = some suffix6312 := by decide +kernel

private theorem ok_root_9_8_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.l T5_8.r.l suffix6312 = some suffix6312 := by decide +kernel

private theorem ok_root_9_8_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.l T5_8.r.r suffix6312 = some suffix6313 := by decide +kernel

private theorem ok_root_9_8_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.r T5_8.r.l suffix6313 = some suffix6314 := by decide +kernel

private theorem ok_root_9_8_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.r T5_8.r.r suffix6314 = some suffix6315 := by decide +kernel

private theorem ok_root_9_8_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.l T5_8.r.l suffix6315 = some suffix6340 := by decide +kernel

private theorem ok_root_9_8_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.l T5_8.r.r suffix6340 = some suffix6373 := by decide +kernel

private theorem ok_root_9_8_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.r T5_8.r.l suffix6373 = some suffix6390 := by decide +kernel

private theorem ok_root_9_8_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.r T5_8.r.r suffix6390 = some suffix6423 := by decide +kernel

private theorem ok_root_9_8_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.l T5_8.r.l suffix6423 = some suffix6424 := by decide +kernel

private theorem ok_root_9_8_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.l T5_8.r.r suffix6424 = some suffix6425 := by decide +kernel

private theorem ok_root_9_8_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.r T5_8.r.l suffix6425 = some suffix6426 := by decide +kernel

private theorem ok_root_9_8_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.r T5_8.r.r suffix6426 = some suffix6427 := by decide +kernel

private theorem ok_root_9_8_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.l T5_8.r.l suffix6427 = some suffix6428 := by decide +kernel

private theorem ok_root_9_8_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.l T5_8.r.r suffix6428 = some suffix6429 := by decide +kernel

private theorem ok_root_9_8_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.r T5_8.r.l suffix6429 = some suffix6430 := by decide +kernel

private theorem ok_root_9_8_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.r T5_8.r.r suffix6430 = some suffix6431 := by decide +kernel

private theorem ok_root_9_8_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.l T5_8.r.l suffix6431 = some suffix6431 := by decide +kernel

private theorem ok_root_9_8_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.l T5_8.r.r suffix6431 = some suffix6432 := by decide +kernel

private theorem ok_root_9_8_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.r T5_8.r.l suffix6432 = some suffix6432 := by decide +kernel

private theorem ok_root_9_8_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.r T5_8.r.r suffix6432 = some suffix6433 := by decide +kernel

private theorem ok_root_9_8_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.l T5_8.r.l suffix6433 = some suffix6444 := by decide +kernel

private theorem ok_root_9_8_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.l T5_8.r.r suffix6444 = some suffix6474 := by decide +kernel

private theorem ok_root_9_8_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.r T5_8.r.l suffix6474 = some suffix6483 := by decide +kernel

private theorem ok_root_9_8_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.r T5_8.r.r suffix6483 = some suffix6514 := by decide +kernel

private theorem ok_root_9_8_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.l T5_8.r.l suffix6514 = some suffix6515 := by decide +kernel

private theorem ok_root_9_8_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.l T5_8.r.r suffix6515 = some suffix6516 := by decide +kernel

private theorem ok_root_9_8_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.r T5_8.r.l suffix6516 = some suffix6517 := by decide +kernel

private theorem ok_root_9_8_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.r T5_8.r.r suffix6517 = some suffix6518 := by decide +kernel

private theorem ok_root_9_8_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.r T4_8.l T5_8.r suffix6246 = some suffix6518 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.r T4_8.l T5_8.r suffix6247 = some suffix6518
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6427)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6248)
            · exact ok_root_9_8_8_b5_b0
            · exact ok_root_9_8_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6279)
            · exact ok_root_9_8_8_b5_b2
            · exact ok_root_9_8_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
            · exact ok_root_9_8_8_b5_b4
            · exact ok_root_9_8_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6314)
            · exact ok_root_9_8_8_b5_b6
            · exact ok_root_9_8_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
            · exact ok_root_9_8_8_b5_b8
            · exact ok_root_9_8_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
            · exact ok_root_9_8_8_b5_b10
            · exact ok_root_9_8_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6424)
            · exact ok_root_9_8_8_b5_b12
            · exact ok_root_9_8_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6426)
            · exact ok_root_9_8_8_b5_b14
            · exact ok_root_9_8_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6428)
            · exact ok_root_9_8_8_b5_b16
            · exact ok_root_9_8_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6430)
            · exact ok_root_9_8_8_b5_b18
            · exact ok_root_9_8_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
            · exact ok_root_9_8_8_b5_b20
            · exact ok_root_9_8_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_9_8_8_b5_b22
            · exact ok_root_9_8_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_9_8_8_b5_b24
            · exact ok_root_9_8_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
            · exact ok_root_9_8_8_b5_b26
            · exact ok_root_9_8_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
            · exact ok_root_9_8_8_b5_b28
            · exact ok_root_9_8_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
            · exact ok_root_9_8_8_b5_b30
            · exact ok_root_9_8_8_b5_b31

private theorem ok_root_9_8_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_9.r T4_8.r T5_8.l suffix6518 = some suffix6519 := by decide +kernel

private theorem ok_root_9_8_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_9.r T4_8.r T5_8.r suffix6519 = some suffix6583 := by decide +kernel

private theorem ok_root_9_8_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.l T4_8.l T5_8.l suffix6583 = some suffix6588 := by decide +kernel

private theorem ok_root_9_8_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.l T5_8.r.l suffix6589 = some suffix6605 := by decide +kernel

private theorem ok_root_9_8_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.l T5_8.r.r suffix6605 = some suffix6637 := by decide +kernel

private theorem ok_root_9_8_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.r T5_8.r.l suffix6637 = some suffix6638 := by decide +kernel

private theorem ok_root_9_8_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.r T5_8.r.r suffix6638 = some suffix6639 := by decide +kernel

private theorem ok_root_9_8_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.l T5_8.r.l suffix6639 = some suffix6664 := by decide +kernel

private theorem ok_root_9_8_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.l T5_8.r.r suffix6664 = some suffix6697 := by decide +kernel

private theorem ok_root_9_8_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.r T5_8.r.l suffix6697 = some suffix6705 := by decide +kernel

private theorem ok_root_9_8_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.r T5_8.r.r suffix6705 = some suffix6737 := by decide +kernel

private theorem ok_root_9_8_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.l T5_8.r.l suffix6737 = some suffix6737 := by decide +kernel

private theorem ok_root_9_8_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.l T5_8.r.r suffix6737 = some suffix6738 := by decide +kernel

private theorem ok_root_9_8_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.r T5_8.r.l suffix6738 = some suffix6738 := by decide +kernel

private theorem ok_root_9_8_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.r T5_8.r.r suffix6738 = some suffix6739 := by decide +kernel

private theorem ok_root_9_8_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.l T5_8.r.l suffix6739 = some suffix6740 := by decide +kernel

private theorem ok_root_9_8_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.l T5_8.r.r suffix6740 = some suffix6741 := by decide +kernel

private theorem ok_root_9_8_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.r T5_8.r.l suffix6741 = some suffix6742 := by decide +kernel

private theorem ok_root_9_8_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.r T5_8.r.r suffix6742 = some suffix6743 := by decide +kernel

private theorem ok_root_9_8_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.l T5_8.r.l suffix6743 = some suffix6763 := by decide +kernel

private theorem ok_root_9_8_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.l T5_8.r.r suffix6763 = some suffix6796 := by decide +kernel

private theorem ok_root_9_8_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.r T5_8.r.l suffix6796 = some suffix6797 := by decide +kernel

private theorem ok_root_9_8_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.r T5_8.r.r suffix6797 = some suffix6798 := by decide +kernel

private theorem ok_root_9_8_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.l T5_8.r.l suffix6798 = some suffix6825 := by decide +kernel

private theorem ok_root_9_8_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.l T5_8.r.r suffix6825 = some suffix6858 := by decide +kernel

private theorem ok_root_9_8_8_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.r T5_8.r.l suffix6858 = some suffix6868 := by decide +kernel

private theorem ok_root_9_8_8_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.r T5_8.r.r suffix6868 = some suffix6901 := by decide +kernel

private theorem ok_root_9_8_8_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.l T5_8.r.l suffix6901 = some suffix6902 := by decide +kernel

private theorem ok_root_9_8_8_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.l T5_8.r.r suffix6902 = some suffix6903 := by decide +kernel

private theorem ok_root_9_8_8_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.r T5_8.r.l suffix6903 = some suffix6903 := by decide +kernel

private theorem ok_root_9_8_8_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.r T5_8.r.r suffix6903 = some suffix6904 := by decide +kernel

private theorem ok_root_9_8_8_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.l T5_8.r.l suffix6904 = some suffix6905 := by decide +kernel

private theorem ok_root_9_8_8_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.l T5_8.r.r suffix6905 = some suffix6926 := by decide +kernel

private theorem ok_root_9_8_8_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.r T5_8.r.l suffix6926 = some suffix6927 := by decide +kernel

private theorem ok_root_9_8_8_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.r T5_8.r.r suffix6927 = some suffix6939 := by decide +kernel

private theorem ok_root_9_8_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.l T4_8.l T5_8.r suffix6588 = some suffix6939 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.r T3_9.l T4_8.l T5_8.r suffix6589 = some suffix6939
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6743)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
            · exact ok_root_9_8_8_b9_b0
            · exact ok_root_9_8_8_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6638)
            · exact ok_root_9_8_8_b9_b2
            · exact ok_root_9_8_8_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6664)
            · exact ok_root_9_8_8_b9_b4
            · exact ok_root_9_8_8_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
            · exact ok_root_9_8_8_b9_b6
            · exact ok_root_9_8_8_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
            · exact ok_root_9_8_8_b9_b8
            · exact ok_root_9_8_8_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6738)
            · exact ok_root_9_8_8_b9_b10
            · exact ok_root_9_8_8_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6740)
            · exact ok_root_9_8_8_b9_b12
            · exact ok_root_9_8_8_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6742)
            · exact ok_root_9_8_8_b9_b14
            · exact ok_root_9_8_8_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6763)
            · exact ok_root_9_8_8_b9_b16
            · exact ok_root_9_8_8_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6797)
            · exact ok_root_9_8_8_b9_b18
            · exact ok_root_9_8_8_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6825)
            · exact ok_root_9_8_8_b9_b20
            · exact ok_root_9_8_8_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_9_8_8_b9_b22
            · exact ok_root_9_8_8_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6902)
            · exact ok_root_9_8_8_b9_b24
            · exact ok_root_9_8_8_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
            · exact ok_root_9_8_8_b9_b26
            · exact ok_root_9_8_8_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6905)
            · exact ok_root_9_8_8_b9_b28
            · exact ok_root_9_8_8_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6927)
            · exact ok_root_9_8_8_b9_b30
            · exact ok_root_9_8_8_b9_b31

private theorem ok_root_9_8_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.l T4_8.r T5_8.l suffix6939 = some suffix6939 := by decide +kernel

private theorem ok_root_9_8_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.l T4_8.r T5_8.r suffix6939 = some suffix6948 := by decide +kernel

private theorem ok_root_9_8_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.r T4_8.l T5_8.l suffix6948 = some suffix6951 := by decide +kernel

private theorem ok_root_9_8_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.l T5_8.r.l suffix6952 = some suffix6968 := by decide +kernel

private theorem ok_root_9_8_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.l T5_8.r.r suffix6968 = some suffix7001 := by decide +kernel

private theorem ok_root_9_8_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.r T5_8.r.l suffix7001 = some suffix7010 := by decide +kernel

private theorem ok_root_9_8_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.r T5_8.r.r suffix7010 = some suffix7043 := by decide +kernel

private theorem ok_root_9_8_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.l T5_8.r.l suffix7043 = some suffix7044 := by decide +kernel

private theorem ok_root_9_8_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.l T5_8.r.r suffix7044 = some suffix7045 := by decide +kernel

private theorem ok_root_9_8_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.r T5_8.r.l suffix7045 = some suffix7046 := by decide +kernel

private theorem ok_root_9_8_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.r T5_8.r.r suffix7046 = some suffix7065 := by decide +kernel

private theorem ok_root_9_8_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.l T5_8.r.l suffix7065 = some suffix7066 := by decide +kernel

private theorem ok_root_9_8_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.l T5_8.r.r suffix7066 = some suffix7067 := by decide +kernel

private theorem ok_root_9_8_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.r T5_8.r.l suffix7067 = some suffix7068 := by decide +kernel

private theorem ok_root_9_8_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.r T5_8.r.r suffix7068 = some suffix7069 := by decide +kernel

private theorem ok_root_9_8_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.l T5_8.r.l suffix7069 = some suffix7069 := by decide +kernel

private theorem ok_root_9_8_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.l T5_8.r.r suffix7069 = some suffix7070 := by decide +kernel

private theorem ok_root_9_8_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.r T5_8.r.l suffix7070 = some suffix7071 := by decide +kernel

private theorem ok_root_9_8_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.r T5_8.r.r suffix7071 = some suffix7072 := by decide +kernel

private theorem ok_root_9_8_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.l T5_8.r.l suffix7072 = some suffix7090 := by decide +kernel

private theorem ok_root_9_8_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.l T5_8.r.r suffix7090 = some suffix7123 := by decide +kernel

private theorem ok_root_9_8_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.r T5_8.r.l suffix7123 = some suffix7135 := by decide +kernel

private theorem ok_root_9_8_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.r T5_8.r.r suffix7135 = some suffix7168 := by decide +kernel

private theorem ok_root_9_8_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.l T5_8.r.l suffix7168 = some suffix7169 := by decide +kernel

private theorem ok_root_9_8_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.l T5_8.r.r suffix7169 = some suffix7183 := by decide +kernel

private theorem ok_root_9_8_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.r T5_8.r.l suffix7183 = some suffix7184 := by decide +kernel

private theorem ok_root_9_8_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.r T5_8.r.r suffix7184 = some suffix7209 := by decide +kernel

private theorem ok_root_9_8_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.l T5_8.r.l suffix7209 = some suffix7210 := by decide +kernel

private theorem ok_root_9_8_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.l T5_8.r.r suffix7210 = some suffix7234 := by decide +kernel

private theorem ok_root_9_8_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.r T5_8.r.l suffix7234 = some suffix7235 := by decide +kernel

private theorem ok_root_9_8_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.r T5_8.r.r suffix7235 = some suffix7259 := by decide +kernel

private theorem ok_root_9_8_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.l T5_8.r.l suffix7259 = some suffix7260 := by decide +kernel

private theorem ok_root_9_8_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.l T5_8.r.r suffix7260 = some suffix7261 := by decide +kernel

private theorem ok_root_9_8_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.r T5_8.r.l suffix7261 = some suffix7262 := by decide +kernel

private theorem ok_root_9_8_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.r T5_8.r.r suffix7262 = some suffix7277 := by decide +kernel

private theorem ok_root_9_8_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.r T4_8.l T5_8.r suffix6951 = some suffix7277 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.r T3_9.r T4_8.l T5_8.r suffix6952 = some suffix7277
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6968)
            · exact ok_root_9_8_8_b13_b0
            · exact ok_root_9_8_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7010)
            · exact ok_root_9_8_8_b13_b2
            · exact ok_root_9_8_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
            · exact ok_root_9_8_8_b13_b4
            · exact ok_root_9_8_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
            · exact ok_root_9_8_8_b13_b6
            · exact ok_root_9_8_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_9_8_8_b13_b8
            · exact ok_root_9_8_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_9_8_8_b13_b10
            · exact ok_root_9_8_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_9_8_8_b13_b12
            · exact ok_root_9_8_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7071)
            · exact ok_root_9_8_8_b13_b14
            · exact ok_root_9_8_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7209)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7090)
            · exact ok_root_9_8_8_b13_b16
            · exact ok_root_9_8_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
            · exact ok_root_9_8_8_b13_b18
            · exact ok_root_9_8_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_9_8_8_b13_b20
            · exact ok_root_9_8_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7184)
            · exact ok_root_9_8_8_b13_b22
            · exact ok_root_9_8_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7210)
            · exact ok_root_9_8_8_b13_b24
            · exact ok_root_9_8_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
            · exact ok_root_9_8_8_b13_b26
            · exact ok_root_9_8_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7260)
            · exact ok_root_9_8_8_b13_b28
            · exact ok_root_9_8_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7262)
            · exact ok_root_9_8_8_b13_b30
            · exact ok_root_9_8_8_b13_b31

private theorem ok_root_9_8_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.l T2_0.r T3_9.r T4_8.r T5_8.l suffix7277 = some suffix7278 := by decide +kernel

private theorem ok_root_9_8_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.l T2_0.r T3_9.r T4_8.r T5_8.r suffix7278 = some suffix7368 := by decide +kernel

private theorem ok_root_9_8_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.l T4_8.l T5_8.l suffix7368 = some suffix7371 := by decide +kernel

private theorem ok_root_9_8_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.l T4_8.l T5_8.r suffix7371 = some suffix7454 := by decide +kernel

private theorem ok_root_9_8_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.l T4_8.r T5_8.l suffix7454 = some suffix7454 := by decide +kernel

private theorem ok_root_9_8_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.l T4_8.r T5_8.r suffix7454 = some suffix7458 := by decide +kernel

private theorem ok_root_9_8_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.r T4_8.l T5_8.l suffix7458 = some suffix7458 := by decide +kernel

private theorem ok_root_9_8_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.r T4_8.l T5_8.r suffix7458 = some suffix7482 := by decide +kernel

private theorem ok_root_9_8_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.l T3_9.r T4_8.r T5_8.l suffix7482 = some suffix7482 := by decide +kernel

private theorem ok_root_9_8_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.l T3_9.r T4_8.r T5_8.r suffix7482 = some suffix7486 := by decide +kernel

private theorem ok_root_9_8_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.l T4_8.l T5_8.l suffix7486 = some suffix7488 := by decide +kernel

private theorem ok_root_9_8_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.l T4_8.l T5_8.r suffix7488 = some suffix7629 := by decide +kernel

private theorem ok_root_9_8_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.l T4_8.r T5_8.l suffix7629 = some suffix7629 := by decide +kernel

private theorem ok_root_9_8_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.l T4_8.r T5_8.r suffix7629 = some suffix7632 := by decide +kernel

private theorem ok_root_9_8_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.r T4_8.l T5_8.l suffix7632 = some suffix7633 := by decide +kernel

private theorem ok_root_9_8_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.r T4_8.l T5_8.r suffix7633 = some suffix7740 := by decide +kernel

private theorem ok_root_9_8_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.l.v) T1_5.r T2_0.r T3_9.r T4_8.r T5_8.l suffix7740 = some suffix7740 := by decide +kernel

private theorem ok_root_9_8_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_8.r.v) T1_5.r T2_0.r T3_9.r T4_8.r T5_8.r suffix7740 = some suffix7747 := by decide +kernel

private theorem ok_root_9_8_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add T4_8.v).add T5_8.v) T1_5 T2_0 T3_9 T4_8 T5_8 suffix5372 = some suffix7747 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_9 T4_8 T5_8 suffix5373 = some suffix7747
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6583)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6241)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5386)
            · exact ok_root_9_8_8_b0
            · exact ok_root_9_8_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
            · exact ok_root_9_8_8_b2
            · exact ok_root_9_8_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6246)
            · exact ok_root_9_8_8_b4
            · exact ok_root_9_8_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
            · exact ok_root_9_8_8_b6
            · exact ok_root_9_8_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6588)
            · exact ok_root_9_8_8_b8
            · exact ok_root_9_8_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6939)
            · exact ok_root_9_8_8_b10
            · exact ok_root_9_8_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_9_8_8_b12
            · exact ok_root_9_8_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7278)
            · exact ok_root_9_8_8_b14
            · exact ok_root_9_8_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7486)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_9_8_8_b16
            · exact ok_root_9_8_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
            · exact ok_root_9_8_8_b18
            · exact ok_root_9_8_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
            · exact ok_root_9_8_8_b20
            · exact ok_root_9_8_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7482)
            · exact ok_root_9_8_8_b22
            · exact ok_root_9_8_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7488)
            · exact ok_root_9_8_8_b24
            · exact ok_root_9_8_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
            · exact ok_root_9_8_8_b26
            · exact ok_root_9_8_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
            · exact ok_root_9_8_8_b28
            · exact ok_root_9_8_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
            · exact ok_root_9_8_8_b30
            · exact ok_root_9_8_8_b31

private theorem ok_root_9_8_9_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l suffix7749 = some suffix7782 := by decide +kernel

private theorem ok_root_9_8_9_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r suffix7782 = some suffix7815 := by decide +kernel

private theorem ok_root_9_8_9_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l suffix7815 = some suffix7848 := by decide +kernel

private theorem ok_root_9_8_9_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r suffix7848 = some suffix7881 := by decide +kernel

private theorem ok_root_9_8_9_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l suffix7881 = some suffix7914 := by decide +kernel

private theorem ok_root_9_8_9_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r suffix7914 = some suffix7947 := by decide +kernel

private theorem ok_root_9_8_9_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l suffix7947 = some suffix7980 := by decide +kernel

private theorem ok_root_9_8_9_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r suffix7980 = some suffix8013 := by decide +kernel

private theorem ok_root_9_8_9_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l suffix8013 = some suffix8046 := by decide +kernel

private theorem ok_root_9_8_9_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r suffix8046 = some suffix8079 := by decide +kernel

private theorem ok_root_9_8_9_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l suffix8079 = some suffix8112 := by decide +kernel

private theorem ok_root_9_8_9_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r suffix8112 = some suffix8145 := by decide +kernel

private theorem ok_root_9_8_9_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l suffix8145 = some suffix8178 := by decide +kernel

private theorem ok_root_9_8_9_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r suffix8178 = some suffix8211 := by decide +kernel

private theorem ok_root_9_8_9_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l suffix8211 = some suffix8244 := by decide +kernel

private theorem ok_root_9_8_9_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r suffix8244 = some suffix8277 := by decide +kernel

private theorem ok_root_9_8_9_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.l suffix8277 = some suffix8310 := by decide +kernel

private theorem ok_root_9_8_9_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.l T5_9.l.r suffix8310 = some suffix8311 := by decide +kernel

private theorem ok_root_9_8_9_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.l suffix8311 = some suffix8344 := by decide +kernel

private theorem ok_root_9_8_9_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.l.r T5_9.l.r suffix8344 = some suffix8345 := by decide +kernel

private theorem ok_root_9_8_9_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.l suffix8345 = some suffix8378 := by decide +kernel

private theorem ok_root_9_8_9_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.l T5_9.l.r suffix8378 = some suffix8379 := by decide +kernel

private theorem ok_root_9_8_9_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.l suffix8379 = some suffix8412 := by decide +kernel

private theorem ok_root_9_8_9_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.l.r T5_9.l.r suffix8412 = some suffix8445 := by decide +kernel

private theorem ok_root_9_8_9_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.l suffix8445 = some suffix8478 := by decide +kernel

private theorem ok_root_9_8_9_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.l T5_9.l.r suffix8478 = some suffix8479 := by decide +kernel

private theorem ok_root_9_8_9_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.l suffix8479 = some suffix8512 := by decide +kernel

private theorem ok_root_9_8_9_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.l.r T5_9.l.r suffix8512 = some suffix8513 := by decide +kernel

private theorem ok_root_9_8_9_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.l suffix8513 = some suffix8546 := by decide +kernel

private theorem ok_root_9_8_9_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.l T5_9.l.r suffix8546 = some suffix8579 := by decide +kernel

private theorem ok_root_9_8_9_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.l suffix8579 = some suffix8612 := by decide +kernel

private theorem ok_root_9_8_9_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.l.r T5_9.l.r suffix8612 = some suffix8645 := by decide +kernel

private theorem ok_root_9_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.l T4_8.l T5_9.l suffix7748 = some suffix8645 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.l T4_8.l T5_9.l suffix7749 = some suffix8645
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8013)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7782)
            · exact ok_root_9_8_9_b0_b0
            · exact ok_root_9_8_9_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7848)
            · exact ok_root_9_8_9_b0_b2
            · exact ok_root_9_8_9_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7914)
            · exact ok_root_9_8_9_b0_b4
            · exact ok_root_9_8_9_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7980)
            · exact ok_root_9_8_9_b0_b6
            · exact ok_root_9_8_9_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8046)
            · exact ok_root_9_8_9_b0_b8
            · exact ok_root_9_8_9_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8112)
            · exact ok_root_9_8_9_b0_b10
            · exact ok_root_9_8_9_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8178)
            · exact ok_root_9_8_9_b0_b12
            · exact ok_root_9_8_9_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
            · exact ok_root_9_8_9_b0_b14
            · exact ok_root_9_8_9_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8445)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
            · exact ok_root_9_8_9_b0_b16
            · exact ok_root_9_8_9_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
            · exact ok_root_9_8_9_b0_b18
            · exact ok_root_9_8_9_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8378)
            · exact ok_root_9_8_9_b0_b20
            · exact ok_root_9_8_9_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
            · exact ok_root_9_8_9_b0_b22
            · exact ok_root_9_8_9_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8478)
            · exact ok_root_9_8_9_b0_b24
            · exact ok_root_9_8_9_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
            · exact ok_root_9_8_9_b0_b26
            · exact ok_root_9_8_9_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
            · exact ok_root_9_8_9_b0_b28
            · exact ok_root_9_8_9_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8612)
            · exact ok_root_9_8_9_b0_b30
            · exact ok_root_9_8_9_b0_b31

private theorem ok_root_9_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.l T4_8.l T5_9.r suffix8645 = some suffix8671 := by decide +kernel

private theorem ok_root_9_8_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.l suffix8672 = some suffix8705 := by decide +kernel

private theorem ok_root_9_8_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.r suffix8705 = some suffix8738 := by decide +kernel

private theorem ok_root_9_8_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.l suffix8738 = some suffix8739 := by decide +kernel

private theorem ok_root_9_8_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.r suffix8739 = some suffix8740 := by decide +kernel

private theorem ok_root_9_8_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.l suffix8740 = some suffix8773 := by decide +kernel

private theorem ok_root_9_8_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.r suffix8773 = some suffix8806 := by decide +kernel

private theorem ok_root_9_8_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.l suffix8806 = some suffix8807 := by decide +kernel

private theorem ok_root_9_8_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.r suffix8807 = some suffix8808 := by decide +kernel

private theorem ok_root_9_8_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.l suffix8808 = some suffix8809 := by decide +kernel

private theorem ok_root_9_8_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.r suffix8809 = some suffix8810 := by decide +kernel

private theorem ok_root_9_8_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.l suffix8810 = some suffix8811 := by decide +kernel

private theorem ok_root_9_8_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.r suffix8811 = some suffix8812 := by decide +kernel

private theorem ok_root_9_8_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.l suffix8812 = some suffix8845 := by decide +kernel

private theorem ok_root_9_8_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.r suffix8845 = some suffix8878 := by decide +kernel

private theorem ok_root_9_8_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.l suffix8878 = some suffix8879 := by decide +kernel

private theorem ok_root_9_8_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.r suffix8879 = some suffix8880 := by decide +kernel

private theorem ok_root_9_8_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.l suffix8880 = some suffix8881 := by decide +kernel

private theorem ok_root_9_8_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.r.l T5_9.l.r suffix8881 = some suffix8882 := by decide +kernel

private theorem ok_root_9_8_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.l suffix8882 = some suffix8883 := by decide +kernel

private theorem ok_root_9_8_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.l T4_8.r.r T5_9.l.r suffix8883 = some suffix8884 := by decide +kernel

private theorem ok_root_9_8_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.l suffix8884 = some suffix8915 := by decide +kernel

private theorem ok_root_9_8_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.r.l T5_9.l.r suffix8915 = some suffix8947 := by decide +kernel

private theorem ok_root_9_8_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.l suffix8947 = some suffix8948 := by decide +kernel

private theorem ok_root_9_8_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.l.r T4_8.r.r T5_9.l.r suffix8948 = some suffix8949 := by decide +kernel

private theorem ok_root_9_8_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.l suffix8949 = some suffix8950 := by decide +kernel

private theorem ok_root_9_8_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.r.l T5_9.l.r suffix8950 = some suffix8951 := by decide +kernel

private theorem ok_root_9_8_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.l suffix8951 = some suffix8952 := by decide +kernel

private theorem ok_root_9_8_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.l T4_8.r.r T5_9.l.r suffix8952 = some suffix8953 := by decide +kernel

private theorem ok_root_9_8_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.l suffix8953 = some suffix8986 := by decide +kernel

private theorem ok_root_9_8_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.r.l T5_9.l.r suffix8986 = some suffix9019 := by decide +kernel

private theorem ok_root_9_8_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.l suffix9019 = some suffix9020 := by decide +kernel

private theorem ok_root_9_8_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.l.r T4_8.r.r T5_9.l.r suffix9020 = some suffix9021 := by decide +kernel

private theorem ok_root_9_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.l T4_8.r T5_9.l suffix8671 = some suffix9021 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.l T4_8.r T5_9.l suffix8672 = some suffix9021
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8880)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8705)
            · exact ok_root_9_8_9_b2_b0
            · exact ok_root_9_8_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
            · exact ok_root_9_8_9_b2_b2
            · exact ok_root_9_8_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8773)
            · exact ok_root_9_8_9_b2_b4
            · exact ok_root_9_8_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
            · exact ok_root_9_8_9_b2_b6
            · exact ok_root_9_8_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
            · exact ok_root_9_8_9_b2_b8
            · exact ok_root_9_8_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8811)
            · exact ok_root_9_8_9_b2_b10
            · exact ok_root_9_8_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8845)
            · exact ok_root_9_8_9_b2_b12
            · exact ok_root_9_8_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8879)
            · exact ok_root_9_8_9_b2_b14
            · exact ok_root_9_8_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8949)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8881)
            · exact ok_root_9_8_9_b2_b16
            · exact ok_root_9_8_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
            · exact ok_root_9_8_9_b2_b18
            · exact ok_root_9_8_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
            · exact ok_root_9_8_9_b2_b20
            · exact ok_root_9_8_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_9_8_9_b2_b22
            · exact ok_root_9_8_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8950)
            · exact ok_root_9_8_9_b2_b24
            · exact ok_root_9_8_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
            · exact ok_root_9_8_9_b2_b26
            · exact ok_root_9_8_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8986)
            · exact ok_root_9_8_9_b2_b28
            · exact ok_root_9_8_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
            · exact ok_root_9_8_9_b2_b30
            · exact ok_root_9_8_9_b2_b31

private theorem ok_root_9_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.l T4_8.r T5_9.r suffix9021 = some suffix9118 := by decide +kernel

private theorem ok_root_9_8_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.l T5_9.l.l suffix9119 = some suffix9151 := by decide +kernel

private theorem ok_root_9_8_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.l T5_9.l.r suffix9151 = some suffix9152 := by decide +kernel

private theorem ok_root_9_8_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.r T5_9.l.l suffix9152 = some suffix9185 := by decide +kernel

private theorem ok_root_9_8_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.l.r T5_9.l.r suffix9185 = some suffix9218 := by decide +kernel

private theorem ok_root_9_8_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.l T5_9.l.l suffix9218 = some suffix9219 := by decide +kernel

private theorem ok_root_9_8_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.l T5_9.l.r suffix9219 = some suffix9220 := by decide +kernel

private theorem ok_root_9_8_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.r T5_9.l.l suffix9220 = some suffix9221 := by decide +kernel

private theorem ok_root_9_8_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.l.r T5_9.l.r suffix9221 = some suffix9222 := by decide +kernel

private theorem ok_root_9_8_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.l T5_9.l.l suffix9222 = some suffix9255 := by decide +kernel

private theorem ok_root_9_8_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.l T5_9.l.r suffix9255 = some suffix9285 := by decide +kernel

private theorem ok_root_9_8_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.r T5_9.l.l suffix9285 = some suffix9318 := by decide +kernel

private theorem ok_root_9_8_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.l.r T5_9.l.r suffix9318 = some suffix9351 := by decide +kernel

private theorem ok_root_9_8_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.l T5_9.l.l suffix9351 = some suffix9352 := by decide +kernel

private theorem ok_root_9_8_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.l T5_9.l.r suffix9352 = some suffix9353 := by decide +kernel

private theorem ok_root_9_8_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.r T5_9.l.l suffix9353 = some suffix9383 := by decide +kernel

private theorem ok_root_9_8_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.l.r T5_9.l.r suffix9383 = some suffix9409 := by decide +kernel

private theorem ok_root_9_8_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.l T5_9.l.l suffix9409 = some suffix9410 := by decide +kernel

private theorem ok_root_9_8_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.l T5_9.l.r suffix9410 = some suffix9411 := by decide +kernel

private theorem ok_root_9_8_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.r T5_9.l.l suffix9411 = some suffix9441 := by decide +kernel

private theorem ok_root_9_8_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.l.r T5_9.l.r suffix9441 = some suffix9471 := by decide +kernel

private theorem ok_root_9_8_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.l T5_9.l.l suffix9471 = some suffix9472 := by decide +kernel

private theorem ok_root_9_8_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.l T5_9.l.r suffix9472 = some suffix9472 := by decide +kernel

private theorem ok_root_9_8_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.r T5_9.l.l suffix9472 = some suffix9473 := by decide +kernel

private theorem ok_root_9_8_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.l.r T5_9.l.r suffix9473 = some suffix9474 := by decide +kernel

private theorem ok_root_9_8_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.l T5_9.l.l suffix9474 = some suffix9507 := by decide +kernel

private theorem ok_root_9_8_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.l T5_9.l.r suffix9507 = some suffix9508 := by decide +kernel

private theorem ok_root_9_8_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.r T5_9.l.l suffix9508 = some suffix9541 := by decide +kernel

private theorem ok_root_9_8_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.l.r T5_9.l.r suffix9541 = some suffix9574 := by decide +kernel

private theorem ok_root_9_8_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.l T5_9.l.l suffix9574 = some suffix9575 := by decide +kernel

private theorem ok_root_9_8_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.l T5_9.l.r suffix9575 = some suffix9576 := by decide +kernel

private theorem ok_root_9_8_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.r T5_9.l.l suffix9576 = some suffix9602 := by decide +kernel

private theorem ok_root_9_8_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.l.r T5_9.l.r suffix9602 = some suffix9624 := by decide +kernel

private theorem ok_root_9_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.r T4_8.l T5_9.l suffix9118 = some suffix9624 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.r T4_8.l T5_9.l suffix9119 = some suffix9624
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9409)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
            · exact ok_root_9_8_9_b4_b0
            · exact ok_root_9_8_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
            · exact ok_root_9_8_9_b4_b2
            · exact ok_root_9_8_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9219)
            · exact ok_root_9_8_9_b4_b4
            · exact ok_root_9_8_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9221)
            · exact ok_root_9_8_9_b4_b6
            · exact ok_root_9_8_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9255)
            · exact ok_root_9_8_9_b4_b8
            · exact ok_root_9_8_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
            · exact ok_root_9_8_9_b4_b10
            · exact ok_root_9_8_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
            · exact ok_root_9_8_9_b4_b12
            · exact ok_root_9_8_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9383)
            · exact ok_root_9_8_9_b4_b14
            · exact ok_root_9_8_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9474)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9410)
            · exact ok_root_9_8_9_b4_b16
            · exact ok_root_9_8_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9441)
            · exact ok_root_9_8_9_b4_b18
            · exact ok_root_9_8_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9472)
            · exact ok_root_9_8_9_b4_b20
            · exact ok_root_9_8_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9473)
            · exact ok_root_9_8_9_b4_b22
            · exact ok_root_9_8_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9574)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9507)
            · exact ok_root_9_8_9_b4_b24
            · exact ok_root_9_8_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9541)
            · exact ok_root_9_8_9_b4_b26
            · exact ok_root_9_8_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9575)
            · exact ok_root_9_8_9_b4_b28
            · exact ok_root_9_8_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9602)
            · exact ok_root_9_8_9_b4_b30
            · exact ok_root_9_8_9_b4_b31

private theorem ok_root_9_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.r T4_8.l T5_9.r suffix9624 = some suffix9640 := by decide +kernel

private theorem ok_root_9_8_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.r.l T5_9.l.l suffix9641 = some suffix9674 := by decide +kernel

private theorem ok_root_9_8_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.r.l T5_9.l.r suffix9674 = some suffix9707 := by decide +kernel

private theorem ok_root_9_8_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.r.r T5_9.l.l suffix9707 = some suffix9708 := by decide +kernel

private theorem ok_root_9_8_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.l T4_8.r.r T5_9.l.r suffix9708 = some suffix9735 := by decide +kernel

private theorem ok_root_9_8_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.r.l T5_9.l.l suffix9735 = some suffix9736 := by decide +kernel

private theorem ok_root_9_8_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.r.l T5_9.l.r suffix9736 = some suffix9737 := by decide +kernel

private theorem ok_root_9_8_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.r.r T5_9.l.l suffix9737 = some suffix9738 := by decide +kernel

private theorem ok_root_9_8_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.l T3_9.r.r T4_8.r.r T5_9.l.r suffix9738 = some suffix9739 := by decide +kernel

private theorem ok_root_9_8_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.r.l T5_9.l.l suffix9739 = some suffix9772 := by decide +kernel

private theorem ok_root_9_8_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.r.l T5_9.l.r suffix9772 = some suffix9805 := by decide +kernel

private theorem ok_root_9_8_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.r.r T5_9.l.l suffix9805 = some suffix9806 := by decide +kernel

private theorem ok_root_9_8_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.l T4_8.r.r T5_9.l.r suffix9806 = some suffix9839 := by decide +kernel

private theorem ok_root_9_8_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.r.l T5_9.l.l suffix9839 = some suffix9872 := by decide +kernel

private theorem ok_root_9_8_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.r.l T5_9.l.r suffix9872 = some suffix9905 := by decide +kernel

private theorem ok_root_9_8_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.r.r T5_9.l.l suffix9905 = some suffix9906 := by decide +kernel

private theorem ok_root_9_8_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.l.r T3_9.r.r T4_8.r.r T5_9.l.r suffix9906 = some suffix9937 := by decide +kernel

private theorem ok_root_9_8_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.r.l T5_9.l.l suffix9937 = some suffix9938 := by decide +kernel

private theorem ok_root_9_8_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.r.l T5_9.l.r suffix9938 = some suffix9966 := by decide +kernel

private theorem ok_root_9_8_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.r.r T5_9.l.l suffix9966 = some suffix9967 := by decide +kernel

private theorem ok_root_9_8_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.l T4_8.r.r T5_9.l.r suffix9967 = some suffix9968 := by decide +kernel

private theorem ok_root_9_8_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.r.l T5_9.l.l suffix9968 = some suffix9969 := by decide +kernel

private theorem ok_root_9_8_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.r.l T5_9.l.r suffix9969 = some suffix9970 := by decide +kernel

private theorem ok_root_9_8_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.r.r T5_9.l.l suffix9970 = some suffix9971 := by decide +kernel

private theorem ok_root_9_8_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.l T3_9.r.r T4_8.r.r T5_9.l.r suffix9971 = some suffix9972 := by decide +kernel

private theorem ok_root_9_8_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.r.l T5_9.l.l suffix9972 = some suffix10005 := by decide +kernel

private theorem ok_root_9_8_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.r.l T5_9.l.r suffix10005 = some suffix10038 := by decide +kernel

private theorem ok_root_9_8_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.r.r T5_9.l.l suffix10038 = some suffix10039 := by decide +kernel

private theorem ok_root_9_8_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.l T4_8.r.r T5_9.l.r suffix10039 = some suffix10070 := by decide +kernel

private theorem ok_root_9_8_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.r.l T5_9.l.l suffix10070 = some suffix10097 := by decide +kernel

private theorem ok_root_9_8_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.r.l T5_9.l.r suffix10097 = some suffix10129 := by decide +kernel

private theorem ok_root_9_8_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.r.r T5_9.l.l suffix10129 = some suffix10130 := by decide +kernel

private theorem ok_root_9_8_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.l.r T3_9.r.r T4_8.r.r T5_9.l.r suffix10130 = some suffix10154 := by decide +kernel

private theorem ok_root_9_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.l T3_9.r T4_8.r T5_9.l suffix9640 = some suffix10154 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_9.r T4_8.r T5_9.l suffix9641 = some suffix10154
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9674)
            · exact ok_root_9_8_9_b6_b0
            · exact ok_root_9_8_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
            · exact ok_root_9_8_9_b6_b2
            · exact ok_root_9_8_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9736)
            · exact ok_root_9_8_9_b6_b4
            · exact ok_root_9_8_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9738)
            · exact ok_root_9_8_9_b6_b6
            · exact ok_root_9_8_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9772)
            · exact ok_root_9_8_9_b6_b8
            · exact ok_root_9_8_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
            · exact ok_root_9_8_9_b6_b10
            · exact ok_root_9_8_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9872)
            · exact ok_root_9_8_9_b6_b12
            · exact ok_root_9_8_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9906)
            · exact ok_root_9_8_9_b6_b14
            · exact ok_root_9_8_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9972)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
            · exact ok_root_9_8_9_b6_b16
            · exact ok_root_9_8_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
            · exact ok_root_9_8_9_b6_b18
            · exact ok_root_9_8_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9969)
            · exact ok_root_9_8_9_b6_b20
            · exact ok_root_9_8_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
            · exact ok_root_9_8_9_b6_b22
            · exact ok_root_9_8_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10005)
            · exact ok_root_9_8_9_b6_b24
            · exact ok_root_9_8_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10039)
            · exact ok_root_9_8_9_b6_b26
            · exact ok_root_9_8_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10097)
            · exact ok_root_9_8_9_b6_b28
            · exact ok_root_9_8_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10130)
            · exact ok_root_9_8_9_b6_b30
            · exact ok_root_9_8_9_b6_b31

private theorem ok_root_9_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.l T3_9.r T4_8.r T5_9.r suffix10154 = some suffix10376 := by decide +kernel

private theorem ok_root_9_8_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix10377 = some suffix10410 := by decide +kernel

private theorem ok_root_9_8_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix10410 = some suffix10411 := by decide +kernel

private theorem ok_root_9_8_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix10411 = some suffix10412 := by decide +kernel

private theorem ok_root_9_8_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix10412 = some suffix10413 := by decide +kernel

private theorem ok_root_9_8_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix10413 = some suffix10446 := by decide +kernel

private theorem ok_root_9_8_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix10446 = some suffix10477 := by decide +kernel

private theorem ok_root_9_8_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix10477 = some suffix10510 := by decide +kernel

private theorem ok_root_9_8_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix10510 = some suffix10543 := by decide +kernel

private theorem ok_root_9_8_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix10543 = some suffix10544 := by decide +kernel

private theorem ok_root_9_8_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix10544 = some suffix10545 := by decide +kernel

private theorem ok_root_9_8_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix10545 = some suffix10546 := by decide +kernel

private theorem ok_root_9_8_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix10546 = some suffix10547 := by decide +kernel

private theorem ok_root_9_8_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix10547 = some suffix10548 := by decide +kernel

private theorem ok_root_9_8_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix10548 = some suffix10549 := by decide +kernel

private theorem ok_root_9_8_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix10549 = some suffix10550 := by decide +kernel

private theorem ok_root_9_8_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix10550 = some suffix10551 := by decide +kernel

private theorem ok_root_9_8_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix10551 = some suffix10584 := by decide +kernel

private theorem ok_root_9_8_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix10584 = some suffix10585 := by decide +kernel

private theorem ok_root_9_8_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix10585 = some suffix10615 := by decide +kernel

private theorem ok_root_9_8_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix10615 = some suffix10616 := by decide +kernel

private theorem ok_root_9_8_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix10616 = some suffix10649 := by decide +kernel

private theorem ok_root_9_8_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix10649 = some suffix10681 := by decide +kernel

private theorem ok_root_9_8_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix10681 = some suffix10714 := by decide +kernel

private theorem ok_root_9_8_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix10714 = some suffix10747 := by decide +kernel

private theorem ok_root_9_8_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix10747 = some suffix10748 := by decide +kernel

private theorem ok_root_9_8_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix10748 = some suffix10749 := by decide +kernel

private theorem ok_root_9_8_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix10749 = some suffix10750 := by decide +kernel

private theorem ok_root_9_8_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix10750 = some suffix10751 := by decide +kernel

private theorem ok_root_9_8_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix10751 = some suffix10752 := by decide +kernel

private theorem ok_root_9_8_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix10752 = some suffix10753 := by decide +kernel

private theorem ok_root_9_8_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix10753 = some suffix10754 := by decide +kernel

private theorem ok_root_9_8_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix10754 = some suffix10755 := by decide +kernel

private theorem ok_root_9_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.l T4_8.l T5_9.l suffix10376 = some suffix10755 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.r T3_9.l T4_8.l T5_9.l suffix10377 = some suffix10755
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10551)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10410)
            · exact ok_root_9_8_9_b8_b0
            · exact ok_root_9_8_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10412)
            · exact ok_root_9_8_9_b8_b2
            · exact ok_root_9_8_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10446)
            · exact ok_root_9_8_9_b8_b4
            · exact ok_root_9_8_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
            · exact ok_root_9_8_9_b8_b6
            · exact ok_root_9_8_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10544)
            · exact ok_root_9_8_9_b8_b8
            · exact ok_root_9_8_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10546)
            · exact ok_root_9_8_9_b8_b10
            · exact ok_root_9_8_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_9_8_9_b8_b12
            · exact ok_root_9_8_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10550)
            · exact ok_root_9_8_9_b8_b14
            · exact ok_root_9_8_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10584)
            · exact ok_root_9_8_9_b8_b16
            · exact ok_root_9_8_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10615)
            · exact ok_root_9_8_9_b8_b18
            · exact ok_root_9_8_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10649)
            · exact ok_root_9_8_9_b8_b20
            · exact ok_root_9_8_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10714)
            · exact ok_root_9_8_9_b8_b22
            · exact ok_root_9_8_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10748)
            · exact ok_root_9_8_9_b8_b24
            · exact ok_root_9_8_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10750)
            · exact ok_root_9_8_9_b8_b26
            · exact ok_root_9_8_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10752)
            · exact ok_root_9_8_9_b8_b28
            · exact ok_root_9_8_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
            · exact ok_root_9_8_9_b8_b30
            · exact ok_root_9_8_9_b8_b31

private theorem ok_root_9_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.l T4_8.l T5_9.r suffix10755 = some suffix10770 := by decide +kernel

private theorem ok_root_9_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.l T4_8.r T5_9.l suffix10770 = some suffix10879 := by decide +kernel

private theorem ok_root_9_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.l T4_8.r T5_9.r suffix10879 = some suffix10894 := by decide +kernel

private theorem ok_root_9_8_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.l suffix10895 = some suffix10928 := by decide +kernel

private theorem ok_root_9_8_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.r suffix10928 = some suffix10954 := by decide +kernel

private theorem ok_root_9_8_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.l suffix10954 = some suffix10987 := by decide +kernel

private theorem ok_root_9_8_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.r suffix10987 = some suffix11020 := by decide +kernel

private theorem ok_root_9_8_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.l suffix11020 = some suffix11021 := by decide +kernel

private theorem ok_root_9_8_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.r suffix11021 = some suffix11022 := by decide +kernel

private theorem ok_root_9_8_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.l suffix11022 = some suffix11055 := by decide +kernel

private theorem ok_root_9_8_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.r suffix11055 = some suffix11082 := by decide +kernel

private theorem ok_root_9_8_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.l suffix11082 = some suffix11083 := by decide +kernel

private theorem ok_root_9_8_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.r suffix11083 = some suffix11084 := by decide +kernel

private theorem ok_root_9_8_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.l suffix11084 = some suffix11085 := by decide +kernel

private theorem ok_root_9_8_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.r suffix11085 = some suffix11086 := by decide +kernel

private theorem ok_root_9_8_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.l suffix11086 = some suffix11087 := by decide +kernel

private theorem ok_root_9_8_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.r suffix11087 = some suffix11088 := by decide +kernel

private theorem ok_root_9_8_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.l suffix11088 = some suffix11103 := by decide +kernel

private theorem ok_root_9_8_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.r suffix11103 = some suffix11104 := by decide +kernel

private theorem ok_root_9_8_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.l suffix11104 = some suffix11137 := by decide +kernel

private theorem ok_root_9_8_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.r suffix11137 = some suffix11138 := by decide +kernel

private theorem ok_root_9_8_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.l suffix11138 = some suffix11171 := by decide +kernel

private theorem ok_root_9_8_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.r suffix11171 = some suffix11204 := by decide +kernel

private theorem ok_root_9_8_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.l suffix11204 = some suffix11227 := by decide +kernel

private theorem ok_root_9_8_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.r suffix11227 = some suffix11228 := by decide +kernel

private theorem ok_root_9_8_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.l suffix11228 = some suffix11261 := by decide +kernel

private theorem ok_root_9_8_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.r suffix11261 = some suffix11293 := by decide +kernel

private theorem ok_root_9_8_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.l suffix11293 = some suffix11320 := by decide +kernel

private theorem ok_root_9_8_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.r suffix11320 = some suffix11321 := by decide +kernel

private theorem ok_root_9_8_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.l suffix11321 = some suffix11354 := by decide +kernel

private theorem ok_root_9_8_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.r suffix11354 = some suffix11385 := by decide +kernel

private theorem ok_root_9_8_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.l suffix11385 = some suffix11395 := by decide +kernel

private theorem ok_root_9_8_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.r suffix11395 = some suffix11396 := by decide +kernel

private theorem ok_root_9_8_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.l suffix11396 = some suffix11427 := by decide +kernel

private theorem ok_root_9_8_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.r suffix11427 = some suffix11451 := by decide +kernel

private theorem ok_root_9_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.r T4_8.l T5_9.l suffix10894 = some suffix11451 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.r T3_9.r T4_8.l T5_9.l suffix10895 = some suffix11451
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10928)
            · exact ok_root_9_8_9_b12_b0
            · exact ok_root_9_8_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10987)
            · exact ok_root_9_8_9_b12_b2
            · exact ok_root_9_8_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
            · exact ok_root_9_8_9_b12_b4
            · exact ok_root_9_8_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11055)
            · exact ok_root_9_8_9_b12_b6
            · exact ok_root_9_8_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_9_8_9_b12_b8
            · exact ok_root_9_8_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11085)
            · exact ok_root_9_8_9_b12_b10
            · exact ok_root_9_8_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
            · exact ok_root_9_8_9_b12_b12
            · exact ok_root_9_8_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11103)
            · exact ok_root_9_8_9_b12_b14
            · exact ok_root_9_8_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11137)
            · exact ok_root_9_8_9_b12_b16
            · exact ok_root_9_8_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11171)
            · exact ok_root_9_8_9_b12_b18
            · exact ok_root_9_8_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11227)
            · exact ok_root_9_8_9_b12_b20
            · exact ok_root_9_8_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11261)
            · exact ok_root_9_8_9_b12_b22
            · exact ok_root_9_8_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
            · exact ok_root_9_8_9_b12_b24
            · exact ok_root_9_8_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11354)
            · exact ok_root_9_8_9_b12_b26
            · exact ok_root_9_8_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11395)
            · exact ok_root_9_8_9_b12_b28
            · exact ok_root_9_8_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
            · exact ok_root_9_8_9_b12_b30
            · exact ok_root_9_8_9_b12_b31

private theorem ok_root_9_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.r T4_8.l T5_9.r suffix11451 = some suffix11466 := by decide +kernel

private theorem ok_root_9_8_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.r.l T5_9.l.l suffix11467 = some suffix11500 := by decide +kernel

private theorem ok_root_9_8_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.r.l T5_9.l.r suffix11500 = some suffix11533 := by decide +kernel

private theorem ok_root_9_8_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.r.r T5_9.l.l suffix11533 = some suffix11534 := by decide +kernel

private theorem ok_root_9_8_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.l T4_8.r.r T5_9.l.r suffix11534 = some suffix11551 := by decide +kernel

private theorem ok_root_9_8_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.r.l T5_9.l.l suffix11551 = some suffix11583 := by decide +kernel

private theorem ok_root_9_8_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.r.l T5_9.l.r suffix11583 = some suffix11616 := by decide +kernel

private theorem ok_root_9_8_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.r.r T5_9.l.l suffix11616 = some suffix11630 := by decide +kernel

private theorem ok_root_9_8_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.l T3_9.r.r T4_8.r.r T5_9.l.r suffix11630 = some suffix11660 := by decide +kernel

private theorem ok_root_9_8_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.r.l T5_9.l.l suffix11660 = some suffix11673 := by decide +kernel

private theorem ok_root_9_8_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.r.l T5_9.l.r suffix11673 = some suffix11674 := by decide +kernel

private theorem ok_root_9_8_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.r.r T5_9.l.l suffix11674 = some suffix11675 := by decide +kernel

private theorem ok_root_9_8_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.l T4_8.r.r T5_9.l.r suffix11675 = some suffix11676 := by decide +kernel

private theorem ok_root_9_8_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.r.l T5_9.l.l suffix11676 = some suffix11690 := by decide +kernel

private theorem ok_root_9_8_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.r.l T5_9.l.r suffix11690 = some suffix11691 := by decide +kernel

private theorem ok_root_9_8_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.r.r T5_9.l.l suffix11691 = some suffix11692 := by decide +kernel

private theorem ok_root_9_8_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_0.r.r T3_9.r.r T4_8.r.r T5_9.l.r suffix11692 = some suffix11693 := by decide +kernel

private theorem ok_root_9_8_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.r.l T5_9.l.l suffix11693 = some suffix11726 := by decide +kernel

private theorem ok_root_9_8_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.r.l T5_9.l.r suffix11726 = some suffix11759 := by decide +kernel

private theorem ok_root_9_8_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.r.r T5_9.l.l suffix11759 = some suffix11760 := by decide +kernel

private theorem ok_root_9_8_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.l T4_8.r.r T5_9.l.r suffix11760 = some suffix11784 := by decide +kernel

private theorem ok_root_9_8_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.r.l T5_9.l.l suffix11784 = some suffix11817 := by decide +kernel

private theorem ok_root_9_8_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.r.l T5_9.l.r suffix11817 = some suffix11850 := by decide +kernel

private theorem ok_root_9_8_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.r.r T5_9.l.l suffix11850 = some suffix11851 := by decide +kernel

private theorem ok_root_9_8_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.l T3_9.r.r T4_8.r.r T5_9.l.r suffix11851 = some suffix11884 := by decide +kernel

private theorem ok_root_9_8_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.r.l T5_9.l.l suffix11884 = some suffix11901 := by decide +kernel

private theorem ok_root_9_8_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.r.l T5_9.l.r suffix11901 = some suffix11925 := by decide +kernel

private theorem ok_root_9_8_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.r.r T5_9.l.l suffix11925 = some suffix11926 := by decide +kernel

private theorem ok_root_9_8_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.l T4_8.r.r T5_9.l.r suffix11926 = some suffix11927 := by decide +kernel

private theorem ok_root_9_8_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.r.l T5_9.l.l suffix11927 = some suffix11957 := by decide +kernel

private theorem ok_root_9_8_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.r.l T5_9.l.r suffix11957 = some suffix11990 := by decide +kernel

private theorem ok_root_9_8_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.r.r T5_9.l.l suffix11990 = some suffix11991 := by decide +kernel

private theorem ok_root_9_8_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_0.r.r T3_9.r.r T4_8.r.r T5_9.l.r suffix11991 = some suffix12010 := by decide +kernel

private theorem ok_root_9_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_0.r T3_9.r T4_8.r T5_9.l suffix11466 = some suffix12010 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.r T3_9.r T4_8.r T5_9.l suffix11467 = some suffix12010
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11693)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
            · exact ok_root_9_8_9_b14_b0
            · exact ok_root_9_8_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11534)
            · exact ok_root_9_8_9_b14_b2
            · exact ok_root_9_8_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11583)
            · exact ok_root_9_8_9_b14_b4
            · exact ok_root_9_8_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
            · exact ok_root_9_8_9_b14_b6
            · exact ok_root_9_8_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
            · exact ok_root_9_8_9_b14_b8
            · exact ok_root_9_8_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11675)
            · exact ok_root_9_8_9_b14_b10
            · exact ok_root_9_8_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11690)
            · exact ok_root_9_8_9_b14_b12
            · exact ok_root_9_8_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11692)
            · exact ok_root_9_8_9_b14_b14
            · exact ok_root_9_8_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11726)
            · exact ok_root_9_8_9_b14_b16
            · exact ok_root_9_8_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11760)
            · exact ok_root_9_8_9_b14_b18
            · exact ok_root_9_8_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11817)
            · exact ok_root_9_8_9_b14_b20
            · exact ok_root_9_8_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11851)
            · exact ok_root_9_8_9_b14_b22
            · exact ok_root_9_8_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11901)
            · exact ok_root_9_8_9_b14_b24
            · exact ok_root_9_8_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11926)
            · exact ok_root_9_8_9_b14_b26
            · exact ok_root_9_8_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
            · exact ok_root_9_8_9_b14_b28
            · exact ok_root_9_8_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11991)
            · exact ok_root_9_8_9_b14_b30
            · exact ok_root_9_8_9_b14_b31

private theorem ok_root_9_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_0.r T3_9.r T4_8.r T5_9.r suffix12010 = some suffix12107 := by decide +kernel

private theorem ok_root_9_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.l T4_8.l T5_9.l suffix12107 = some suffix12197 := by decide +kernel

private theorem ok_root_9_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.l T4_8.l T5_9.r suffix12197 = some suffix12198 := by decide +kernel

private theorem ok_root_9_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.l T4_8.r T5_9.l suffix12198 = some suffix12213 := by decide +kernel

private theorem ok_root_9_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.l T4_8.r T5_9.r suffix12213 = some suffix12214 := by decide +kernel

private theorem ok_root_9_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.r T4_8.l T5_9.l suffix12214 = some suffix12230 := by decide +kernel

private theorem ok_root_9_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.r T4_8.l T5_9.r suffix12230 = some suffix12231 := by decide +kernel

private theorem ok_root_9_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.l T3_9.r T4_8.r T5_9.l suffix12231 = some suffix12246 := by decide +kernel

private theorem ok_root_9_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.l T3_9.r T4_8.r T5_9.r suffix12246 = some suffix12257 := by decide +kernel

private theorem ok_root_9_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.l T4_8.l T5_9.l suffix12257 = some suffix12354 := by decide +kernel

private theorem ok_root_9_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.l T4_8.l T5_9.r suffix12354 = some suffix12355 := by decide +kernel

private theorem ok_root_9_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.l T4_8.r T5_9.l suffix12355 = some suffix12370 := by decide +kernel

private theorem ok_root_9_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.l T4_8.r T5_9.r suffix12370 = some suffix12371 := by decide +kernel

private theorem ok_root_9_8_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.l suffix12372 = some suffix12404 := by decide +kernel

private theorem ok_root_9_8_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.r suffix12404 = some suffix12405 := by decide +kernel

private theorem ok_root_9_8_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.l suffix12405 = some suffix12438 := by decide +kernel

private theorem ok_root_9_8_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.r suffix12438 = some suffix12471 := by decide +kernel

private theorem ok_root_9_8_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.l suffix12471 = some suffix12472 := by decide +kernel

private theorem ok_root_9_8_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.r suffix12472 = some suffix12473 := by decide +kernel

private theorem ok_root_9_8_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.l suffix12473 = some suffix12495 := by decide +kernel

private theorem ok_root_9_8_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.r suffix12495 = some suffix12516 := by decide +kernel

private theorem ok_root_9_8_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.l suffix12516 = some suffix12533 := by decide +kernel

private theorem ok_root_9_8_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.r suffix12533 = some suffix12534 := by decide +kernel

private theorem ok_root_9_8_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.l suffix12534 = some suffix12567 := by decide +kernel

private theorem ok_root_9_8_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.r suffix12567 = some suffix12596 := by decide +kernel

private theorem ok_root_9_8_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.l suffix12596 = some suffix12597 := by decide +kernel

private theorem ok_root_9_8_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.r suffix12597 = some suffix12598 := by decide +kernel

private theorem ok_root_9_8_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.l T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.l suffix12598 = some suffix12624 := by decide +kernel

private theorem ok_root_9_8_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.l T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.r suffix12624 = some suffix12644 := by decide +kernel

private theorem ok_root_9_8_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.l suffix12644 = some suffix12645 := by decide +kernel

private theorem ok_root_9_8_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.l T3_9.r.l T4_8.l.l T5_9.l.r suffix12645 = some suffix12646 := by decide +kernel

private theorem ok_root_9_8_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.l suffix12646 = some suffix12647 := by decide +kernel

private theorem ok_root_9_8_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.l T3_9.r.l T4_8.l.r T5_9.l.r suffix12647 = some suffix12648 := by decide +kernel

private theorem ok_root_9_8_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.l suffix12648 = some suffix12649 := by decide +kernel

private theorem ok_root_9_8_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.l T3_9.r.r T4_8.l.l T5_9.l.r suffix12649 = some suffix12649 := by decide +kernel

private theorem ok_root_9_8_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.l suffix12649 = some suffix12650 := by decide +kernel

private theorem ok_root_9_8_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.l T3_9.r.r T4_8.l.r T5_9.l.r suffix12650 = some suffix12651 := by decide +kernel

private theorem ok_root_9_8_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.l suffix12651 = some suffix12652 := by decide +kernel

private theorem ok_root_9_8_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.r T3_9.r.l T4_8.l.l T5_9.l.r suffix12652 = some suffix12653 := by decide +kernel

private theorem ok_root_9_8_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.l suffix12653 = some suffix12654 := by decide +kernel

private theorem ok_root_9_8_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.r T3_9.r.l T4_8.l.r T5_9.l.r suffix12654 = some suffix12655 := by decide +kernel

private theorem ok_root_9_8_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.l suffix12655 = some suffix12656 := by decide +kernel

private theorem ok_root_9_8_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.r T3_9.r.r T4_8.l.l T5_9.l.r suffix12656 = some suffix12657 := by decide +kernel

private theorem ok_root_9_8_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.r.r T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.l suffix12657 = some suffix12658 := by decide +kernel

private theorem ok_root_9_8_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.r.r T2_0.r.r T3_9.r.r T4_8.l.r T5_9.l.r suffix12658 = some suffix12659 := by decide +kernel

private theorem ok_root_9_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.r T4_8.l T5_9.l suffix12371 = some suffix12659 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_0.r T3_9.r T4_8.l T5_9.l suffix12372 = some suffix12659
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12644)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12516)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12404)
            · exact ok_root_9_8_9_b28_b0
            · exact ok_root_9_8_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12438)
            · exact ok_root_9_8_9_b28_b2
            · exact ok_root_9_8_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12472)
            · exact ok_root_9_8_9_b28_b4
            · exact ok_root_9_8_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
            · exact ok_root_9_8_9_b28_b6
            · exact ok_root_9_8_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12533)
            · exact ok_root_9_8_9_b28_b8
            · exact ok_root_9_8_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12567)
            · exact ok_root_9_8_9_b28_b10
            · exact ok_root_9_8_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12597)
            · exact ok_root_9_8_9_b28_b12
            · exact ok_root_9_8_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12624)
            · exact ok_root_9_8_9_b28_b14
            · exact ok_root_9_8_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12645)
            · exact ok_root_9_8_9_b28_b16
            · exact ok_root_9_8_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_9_8_9_b28_b18
            · exact ok_root_9_8_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12649)
            · exact ok_root_9_8_9_b28_b20
            · exact ok_root_9_8_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12650)
            · exact ok_root_9_8_9_b28_b22
            · exact ok_root_9_8_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12652)
            · exact ok_root_9_8_9_b28_b24
            · exact ok_root_9_8_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12654)
            · exact ok_root_9_8_9_b28_b26
            · exact ok_root_9_8_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12656)
            · exact ok_root_9_8_9_b28_b28
            · exact ok_root_9_8_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12658)
            · exact ok_root_9_8_9_b28_b30
            · exact ok_root_9_8_9_b28_b31

private theorem ok_root_9_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.r T4_8.l T5_9.r suffix12659 = some suffix12670 := by decide +kernel

private theorem ok_root_9_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_0.r T3_9.r T4_8.r T5_9.l suffix12670 = some suffix12910 := by decide +kernel

private theorem ok_root_9_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_0.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_0.r T3_9.r T4_8.r T5_9.r suffix12910 = some suffix12937 := by decide +kernel

private theorem ok_root_9_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_9.v).add T4_8.v).add T5_9.v) T1_5 T2_0 T3_9 T4_8 T5_9 suffix7747 = some suffix12937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_0 T3_9 T4_8 T5_9 suffix7748 = some suffix12937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12107)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10376)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
            · exact ok_root_9_8_9_b0
            · exact ok_root_9_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9021)
            · exact ok_root_9_8_9_b2
            · exact ok_root_9_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9624)
            · exact ok_root_9_8_9_b4
            · exact ok_root_9_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10154)
            · exact ok_root_9_8_9_b6
            · exact ok_root_9_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
            · exact ok_root_9_8_9_b8
            · exact ok_root_9_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10879)
            · exact ok_root_9_8_9_b10
            · exact ok_root_9_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
            · exact ok_root_9_8_9_b12
            · exact ok_root_9_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12010)
            · exact ok_root_9_8_9_b14
            · exact ok_root_9_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12257)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
            · exact ok_root_9_8_9_b16
            · exact ok_root_9_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
            · exact ok_root_9_8_9_b18
            · exact ok_root_9_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12230)
            · exact ok_root_9_8_9_b20
            · exact ok_root_9_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
            · exact ok_root_9_8_9_b22
            · exact ok_root_9_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12354)
            · exact ok_root_9_8_9_b24
            · exact ok_root_9_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12370)
            · exact ok_root_9_8_9_b26
            · exact ok_root_9_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12659)
            · exact ok_root_9_8_9_b28
            · exact ok_root_9_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12910)
            · exact ok_root_9_8_9_b30
            · exact ok_root_9_8_9_b31

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix12937 = some suffix12947 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix12947 = some suffix12947 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5371 = some suffix12947 := by
  have h12 : allH [] run_root_9_8 suffix12947 = some suffix12947 := rfl
  have h11 := prepend (f := run_root_9_8) ok_root_9_8_11 h12
  have h10 := prepend (f := run_root_9_8) ok_root_9_8_10 h11
  have h9 := prepend (f := run_root_9_8) ok_root_9_8_9 h10
  have h8 := prepend (f := run_root_9_8) ok_root_9_8_8 h9
  have h7 := prepend (f := run_root_9_8) ok_root_9_8_7 h8
  have h6 := prepend (f := run_root_9_8) ok_root_9_8_6 h7
  have h5 := prepend (f := run_root_9_8) ok_root_9_8_5 h6
  have h4 := prepend (f := run_root_9_8) ok_root_9_8_4 h5
  have h3 := prepend (f := run_root_9_8) ok_root_9_8_3 h4
  have h2 := prepend (f := run_root_9_8) ok_root_9_8_2 h3
  have h1 := prepend (f := run_root_9_8) ok_root_9_8_1 h2
  have h0 := prepend (f := run_root_9_8) ok_root_9_8_0 h1
  exact h0

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12947 = some suffix13041 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix13041 = some suffix13043 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix13043 = some suffix13043 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix2847 = some suffix13043 := by
  have h12 : allH [] run_root_9 suffix13043 = some suffix13043 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix13043 = some suffix13265 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix13265 = some suffix13289 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_0.v) T1_5 T2_0 L3 L4 L5 suffix0 = some suffix13289 := by
  have h12 : allH [] run_root suffix13289 = some suffix13289 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_0 L3 L4 L5 hs_5_0 = true := by
  rw [Replay05_00.original]
  exact Replay05_00.checked
#print axioms sub2_5_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
