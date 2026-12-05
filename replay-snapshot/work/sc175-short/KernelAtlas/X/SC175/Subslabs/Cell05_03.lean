import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_3.v).add v.v) T1_5 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix7 = some suffix26 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix26 = some suffix90 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix90 = some suffix228 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix228 = some suffix268 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix268 = some suffix283 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix283 = some suffix309 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_3.v).add T3_7.v).add v.v) T1_5 T2_3 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix309 = some suffix312 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix312 = some suffix460 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix460 = some suffix569 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix309 = some suffix570 := by
  have h12 : allH [] run_root_7 suffix570 = some suffix570 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix570 = some suffix596 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix596 = some suffix635 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add v.v) T1_5 T2_3 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix635 = some suffix660 := by decide +kernel

private noncomputable def run_root_10_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_1.v).add v.v) T1_5 T2_3 T3_10 T4_1 v

private theorem ok_root_10_1_0 : run_root_10_1 T5_0 suffix660 = some suffix666 := by decide +kernel

private theorem ok_root_10_1_1 : run_root_10_1 T5_1 suffix666 = some suffix667 := by decide +kernel

private theorem ok_root_10_1_2 : run_root_10_1 T5_2 suffix667 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_3 : run_root_10_1 T5_3 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_4 : run_root_10_1 T5_4 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_5 : run_root_10_1 T5_5 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_6 : run_root_10_1 T5_6 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_7 : run_root_10_1 T5_7 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_8 : run_root_10_1 T5_8 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_10_1_9 : run_root_10_1 T5_9 suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_10_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_10.l suffix670 = some suffix672 := by decide +kernel

private theorem ok_root_10_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_10.r suffix672 = some suffix790 := by decide +kernel

private theorem ok_root_10_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_10.l suffix790 = some suffix791 := by decide +kernel

private theorem ok_root_10_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_10.r suffix791 = some suffix932 := by decide +kernel

private theorem ok_root_10_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_10.l suffix932 = some suffix933 := by decide +kernel

private theorem ok_root_10_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_10.r suffix933 = some suffix1046 := by decide +kernel

private theorem ok_root_10_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_10.l suffix1046 = some suffix1047 := by decide +kernel

private theorem ok_root_10_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_10.r suffix1047 = some suffix1184 := by decide +kernel

private theorem ok_root_10_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_10.l suffix1184 = some suffix1185 := by decide +kernel

private theorem ok_root_10_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_10.r suffix1185 = some suffix1222 := by decide +kernel

private theorem ok_root_10_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_10.l suffix1222 = some suffix1222 := by decide +kernel

private theorem ok_root_10_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_10.r suffix1222 = some suffix1293 := by decide +kernel

private theorem ok_root_10_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_10.l suffix1293 = some suffix1294 := by decide +kernel

private theorem ok_root_10_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_10.r suffix1294 = some suffix1341 := by decide +kernel

private theorem ok_root_10_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_10.l suffix1341 = some suffix1341 := by decide +kernel

private theorem ok_root_10_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_10.r suffix1341 = some suffix1426 := by decide +kernel

private theorem ok_root_10_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_10.l suffix1426 = some suffix1426 := by decide +kernel

private theorem ok_root_10_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_10.r suffix1426 = some suffix1427 := by decide +kernel

private theorem ok_root_10_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_10.l suffix1427 = some suffix1427 := by decide +kernel

private theorem ok_root_10_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_10.r suffix1427 = some suffix1428 := by decide +kernel

private theorem ok_root_10_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_10.l suffix1428 = some suffix1428 := by decide +kernel

private theorem ok_root_10_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_10.r suffix1428 = some suffix1429 := by decide +kernel

private theorem ok_root_10_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_10.l suffix1429 = some suffix1429 := by decide +kernel

private theorem ok_root_10_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_10.r suffix1429 = some suffix1430 := by decide +kernel

private theorem ok_root_10_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_10.l suffix1430 = some suffix1430 := by decide +kernel

private theorem ok_root_10_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_10.r suffix1430 = some suffix1431 := by decide +kernel

private theorem ok_root_10_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_10.l suffix1431 = some suffix1431 := by decide +kernel

private theorem ok_root_10_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_10.r suffix1431 = some suffix1432 := by decide +kernel

private theorem ok_root_10_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_10.l suffix1432 = some suffix1432 := by decide +kernel

private theorem ok_root_10_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_10.r suffix1432 = some suffix1433 := by decide +kernel

private theorem ok_root_10_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_10.l suffix1433 = some suffix1433 := by decide +kernel

private theorem ok_root_10_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_10.r suffix1433 = some suffix1434 := by decide +kernel

private theorem ok_root_10_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_10.v) T1_5 T2_3 T3_10 T4_1 T5_10 suffix669 = some suffix1434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_3 T3_10 T4_1 T5_10 suffix670 = some suffix1434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_10_1_10_b0
            · exact ok_root_10_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
            · exact ok_root_10_1_10_b2
            · exact ok_root_10_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_10_1_10_b4
            · exact ok_root_10_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_10_1_10_b6
            · exact ok_root_10_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
            · exact ok_root_10_1_10_b8
            · exact ok_root_10_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_10_1_10_b10
            · exact ok_root_10_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1294)
            · exact ok_root_10_1_10_b12
            · exact ok_root_10_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
            · exact ok_root_10_1_10_b14
            · exact ok_root_10_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_10_1_10_b16
            · exact ok_root_10_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_10_1_10_b18
            · exact ok_root_10_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_10_1_10_b20
            · exact ok_root_10_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_10_1_10_b22
            · exact ok_root_10_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_10_1_10_b24
            · exact ok_root_10_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_10_1_10_b26
            · exact ok_root_10_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
            · exact ok_root_10_1_10_b28
            · exact ok_root_10_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
            · exact ok_root_10_1_10_b30
            · exact ok_root_10_1_10_b31

private theorem ok_root_10_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_11.l suffix1435 = some suffix1503 := by decide +kernel

private theorem ok_root_10_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_11.r suffix1503 = some suffix1504 := by decide +kernel

private theorem ok_root_10_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_11.l suffix1504 = some suffix1684 := by decide +kernel

private theorem ok_root_10_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_11.r suffix1684 = some suffix1691 := by decide +kernel

private theorem ok_root_10_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_11.l suffix1691 = some suffix1740 := by decide +kernel

private theorem ok_root_10_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_11.r suffix1740 = some suffix1741 := by decide +kernel

private theorem ok_root_10_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_11.l suffix1741 = some suffix1867 := by decide +kernel

private theorem ok_root_10_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_11.r suffix1867 = some suffix1868 := by decide +kernel

private theorem ok_root_10_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_11.l suffix1868 = some suffix1977 := by decide +kernel

private theorem ok_root_10_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_11.r suffix1977 = some suffix1983 := by decide +kernel

private theorem ok_root_10_1_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix1984 = some suffix2009 := by decide +kernel

private theorem ok_root_10_1_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix2009 = some suffix2032 := by decide +kernel

private theorem ok_root_10_1_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix2032 = some suffix2054 := by decide +kernel

private theorem ok_root_10_1_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix2054 = some suffix2078 := by decide +kernel

private theorem ok_root_10_1_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix2078 = some suffix2111 := by decide +kernel

private theorem ok_root_10_1_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix2111 = some suffix2144 := by decide +kernel

private theorem ok_root_10_1_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix2144 = some suffix2177 := by decide +kernel

private theorem ok_root_10_1_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix2177 = some suffix2210 := by decide +kernel

private theorem ok_root_10_1_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix2210 = some suffix2211 := by decide +kernel

private theorem ok_root_10_1_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix2211 = some suffix2222 := by decide +kernel

private theorem ok_root_10_1_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_10_1_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix2223 = some suffix2242 := by decide +kernel

private theorem ok_root_10_1_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix2242 = some suffix2273 := by decide +kernel

private theorem ok_root_10_1_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix2273 = some suffix2306 := by decide +kernel

private theorem ok_root_10_1_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix2306 = some suffix2331 := by decide +kernel

private theorem ok_root_10_1_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix2331 = some suffix2364 := by decide +kernel

private theorem ok_root_10_1_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_10_1_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_10_1_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix2366 = some suffix2367 := by decide +kernel

private theorem ok_root_10_1_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix2367 = some suffix2368 := by decide +kernel

private theorem ok_root_10_1_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix2368 = some suffix2392 := by decide +kernel

private theorem ok_root_10_1_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix2392 = some suffix2393 := by decide +kernel

private theorem ok_root_10_1_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix2393 = some suffix2394 := by decide +kernel

private theorem ok_root_10_1_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix2394 = some suffix2395 := by decide +kernel

private theorem ok_root_10_1_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix2395 = some suffix2396 := by decide +kernel

private theorem ok_root_10_1_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix2396 = some suffix2397 := by decide +kernel

private theorem ok_root_10_1_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix2397 = some suffix2397 := by decide +kernel

private theorem ok_root_10_1_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix2397 = some suffix2398 := by decide +kernel

private theorem ok_root_10_1_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix2398 = some suffix2409 := by decide +kernel

private theorem ok_root_10_1_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix2409 = some suffix2410 := by decide +kernel

private theorem ok_root_10_1_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix2410 = some suffix2411 := by decide +kernel

private theorem ok_root_10_1_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix2411 = some suffix2412 := by decide +kernel

private theorem ok_root_10_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.l suffix1983 = some suffix2412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.l suffix1984 = some suffix2412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
            · exact ok_root_10_1_11_b10_b0
            · exact ok_root_10_1_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
            · exact ok_root_10_1_11_b10_b2
            · exact ok_root_10_1_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2111)
            · exact ok_root_10_1_11_b10_b4
            · exact ok_root_10_1_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2177)
            · exact ok_root_10_1_11_b10_b6
            · exact ok_root_10_1_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_10_1_11_b10_b8
            · exact ok_root_10_1_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_10_1_11_b10_b10
            · exact ok_root_10_1_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_10_1_11_b10_b12
            · exact ok_root_10_1_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
            · exact ok_root_10_1_11_b10_b14
            · exact ok_root_10_1_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_10_1_11_b10_b16
            · exact ok_root_10_1_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
            · exact ok_root_10_1_11_b10_b18
            · exact ok_root_10_1_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_10_1_11_b10_b20
            · exact ok_root_10_1_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2394)
            · exact ok_root_10_1_11_b10_b22
            · exact ok_root_10_1_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_10_1_11_b10_b24
            · exact ok_root_10_1_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2397)
            · exact ok_root_10_1_11_b10_b26
            · exact ok_root_10_1_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
            · exact ok_root_10_1_11_b10_b28
            · exact ok_root_10_1_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
            · exact ok_root_10_1_11_b10_b30
            · exact ok_root_10_1_11_b10_b31

private theorem ok_root_10_1_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.r suffix2412 = some suffix2547 := by decide +kernel

private theorem ok_root_10_1_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_11.l suffix2547 = some suffix2683 := by decide +kernel

private theorem ok_root_10_1_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_11.r suffix2683 = some suffix2692 := by decide +kernel

private theorem ok_root_10_1_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix2693 = some suffix2726 := by decide +kernel

private theorem ok_root_10_1_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix2726 = some suffix2759 := by decide +kernel

private theorem ok_root_10_1_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix2759 = some suffix2792 := by decide +kernel

private theorem ok_root_10_1_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix2792 = some suffix2825 := by decide +kernel

private theorem ok_root_10_1_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix2825 = some suffix2826 := by decide +kernel

private theorem ok_root_10_1_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix2826 = some suffix2827 := by decide +kernel

private theorem ok_root_10_1_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix2827 = some suffix2828 := by decide +kernel

private theorem ok_root_10_1_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix2828 = some suffix2829 := by decide +kernel

private theorem ok_root_10_1_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix2829 = some suffix2862 := by decide +kernel

private theorem ok_root_10_1_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix2862 = some suffix2895 := by decide +kernel

private theorem ok_root_10_1_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix2895 = some suffix2928 := by decide +kernel

private theorem ok_root_10_1_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix2928 = some suffix2961 := by decide +kernel

private theorem ok_root_10_1_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix2961 = some suffix2962 := by decide +kernel

private theorem ok_root_10_1_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix2962 = some suffix2963 := by decide +kernel

private theorem ok_root_10_1_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix2963 = some suffix2964 := by decide +kernel

private theorem ok_root_10_1_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix2964 = some suffix2965 := by decide +kernel

private theorem ok_root_10_1_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix2965 = some suffix2998 := by decide +kernel

private theorem ok_root_10_1_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix2998 = some suffix3030 := by decide +kernel

private theorem ok_root_10_1_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix3030 = some suffix3062 := by decide +kernel

private theorem ok_root_10_1_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix3062 = some suffix3063 := by decide +kernel

private theorem ok_root_10_1_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix3063 = some suffix3064 := by decide +kernel

private theorem ok_root_10_1_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix3064 = some suffix3065 := by decide +kernel

private theorem ok_root_10_1_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix3065 = some suffix3066 := by decide +kernel

private theorem ok_root_10_1_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix3066 = some suffix3067 := by decide +kernel

private theorem ok_root_10_1_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix3067 = some suffix3091 := by decide +kernel

private theorem ok_root_10_1_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix3091 = some suffix3124 := by decide +kernel

private theorem ok_root_10_1_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix3124 = some suffix3125 := by decide +kernel

private theorem ok_root_10_1_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix3125 = some suffix3126 := by decide +kernel

private theorem ok_root_10_1_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix3126 = some suffix3127 := by decide +kernel

private theorem ok_root_10_1_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix3127 = some suffix3128 := by decide +kernel

private theorem ok_root_10_1_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix3128 = some suffix3129 := by decide +kernel

private theorem ok_root_10_1_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix3129 = some suffix3130 := by decide +kernel

private theorem ok_root_10_1_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.l suffix2692 = some suffix3130 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.l suffix2693 = some suffix3130
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2825)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_10_1_11_b14_b0
            · exact ok_root_10_1_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2792)
            · exact ok_root_10_1_11_b14_b2
            · exact ok_root_10_1_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
            · exact ok_root_10_1_11_b14_b4
            · exact ok_root_10_1_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
            · exact ok_root_10_1_11_b14_b6
            · exact ok_root_10_1_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_10_1_11_b14_b8
            · exact ok_root_10_1_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
            · exact ok_root_10_1_11_b14_b10
            · exact ok_root_10_1_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_10_1_11_b14_b12
            · exact ok_root_10_1_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_10_1_11_b14_b14
            · exact ok_root_10_1_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_10_1_11_b14_b16
            · exact ok_root_10_1_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_10_1_11_b14_b18
            · exact ok_root_10_1_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3064)
            · exact ok_root_10_1_11_b14_b20
            · exact ok_root_10_1_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_10_1_11_b14_b22
            · exact ok_root_10_1_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_10_1_11_b14_b24
            · exact ok_root_10_1_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_10_1_11_b14_b26
            · exact ok_root_10_1_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_10_1_11_b14_b28
            · exact ok_root_10_1_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_10_1_11_b14_b30
            · exact ok_root_10_1_11_b14_b31

private theorem ok_root_10_1_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.r suffix3130 = some suffix3251 := by decide +kernel

private theorem ok_root_10_1_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_11.l suffix3251 = some suffix3252 := by decide +kernel

private theorem ok_root_10_1_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_11.r suffix3252 = some suffix3252 := by decide +kernel

private theorem ok_root_10_1_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_11.l suffix3252 = some suffix3253 := by decide +kernel

private theorem ok_root_10_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_11.r suffix3253 = some suffix3253 := by decide +kernel

private theorem ok_root_10_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_11.l suffix3253 = some suffix3254 := by decide +kernel

private theorem ok_root_10_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_11.r suffix3254 = some suffix3254 := by decide +kernel

private theorem ok_root_10_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_11.l suffix3254 = some suffix3255 := by decide +kernel

private theorem ok_root_10_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_11.r suffix3255 = some suffix3256 := by decide +kernel

private theorem ok_root_10_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_11.l suffix3256 = some suffix3257 := by decide +kernel

private theorem ok_root_10_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_11.r suffix3257 = some suffix3258 := by decide +kernel

private theorem ok_root_10_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_11.l suffix3258 = some suffix3265 := by decide +kernel

private theorem ok_root_10_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_11.r suffix3265 = some suffix3266 := by decide +kernel

private theorem ok_root_10_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_11.l suffix3266 = some suffix3273 := by decide +kernel

private theorem ok_root_10_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_11.r suffix3273 = some suffix3274 := by decide +kernel

private theorem ok_root_10_1_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_11.l suffix3274 = some suffix3291 := by decide +kernel

private theorem ok_root_10_1_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_11.r suffix3291 = some suffix3292 := by decide +kernel

private theorem ok_root_10_1_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_11.v) T1_5 T2_3 T3_10 T4_1 T5_11 suffix1434 = some suffix3292 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_3 T3_10 T4_1 T5_11 suffix1435 = some suffix3292
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
            · exact ok_root_10_1_11_b0
            · exact ok_root_10_1_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_10_1_11_b2
            · exact ok_root_10_1_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
            · exact ok_root_10_1_11_b4
            · exact ok_root_10_1_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
            · exact ok_root_10_1_11_b6
            · exact ok_root_10_1_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
            · exact ok_root_10_1_11_b8
            · exact ok_root_10_1_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_10_1_11_b10
            · exact ok_root_10_1_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2683)
            · exact ok_root_10_1_11_b12
            · exact ok_root_10_1_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_10_1_11_b14
            · exact ok_root_10_1_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_10_1_11_b16
            · exact ok_root_10_1_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_10_1_11_b18
            · exact ok_root_10_1_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
            · exact ok_root_10_1_11_b20
            · exact ok_root_10_1_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_10_1_11_b22
            · exact ok_root_10_1_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3257)
            · exact ok_root_10_1_11_b24
            · exact ok_root_10_1_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
            · exact ok_root_10_1_11_b26
            · exact ok_root_10_1_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_10_1_11_b28
            · exact ok_root_10_1_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
            · exact ok_root_10_1_11_b30
            · exact ok_root_10_1_11_b31

private theorem ok_root_10_1 : run_root_10 T4_1 suffix660 = some suffix3292 := by
  have h12 : allH [] run_root_10_1 suffix3292 = some suffix3292 := rfl
  have h11 := prepend (f := run_root_10_1) ok_root_10_1_11 h12
  have h10 := prepend (f := run_root_10_1) ok_root_10_1_10 h11
  have h9 := prepend (f := run_root_10_1) ok_root_10_1_9 h10
  have h8 := prepend (f := run_root_10_1) ok_root_10_1_8 h9
  have h7 := prepend (f := run_root_10_1) ok_root_10_1_7 h8
  have h6 := prepend (f := run_root_10_1) ok_root_10_1_6 h7
  have h5 := prepend (f := run_root_10_1) ok_root_10_1_5 h6
  have h4 := prepend (f := run_root_10_1) ok_root_10_1_4 h5
  have h3 := prepend (f := run_root_10_1) ok_root_10_1_3 h4
  have h2 := prepend (f := run_root_10_1) ok_root_10_1_2 h3
  have h1 := prepend (f := run_root_10_1) ok_root_10_1_1 h2
  have h0 := prepend (f := run_root_10_1) ok_root_10_1_0 h1
  exact h0

private noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_2.v).add v.v) T1_5 T2_3 T3_10 T4_2 v

private theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix3292 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_2 : run_root_10_2 T5_2 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_4 : run_root_10_2 T5_4 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_2_10 : run_root_10_2 T5_10 suffix3296 = some suffix3362 := by decide +kernel

private theorem ok_root_10_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_2.l T5_11.l suffix3363 = some suffix3400 := by decide +kernel

private theorem ok_root_10_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_2.l T5_11.r suffix3400 = some suffix3402 := by decide +kernel

private theorem ok_root_10_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_2.r T5_11.l suffix3402 = some suffix3402 := by decide +kernel

private theorem ok_root_10_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_2.r T5_11.r suffix3402 = some suffix3402 := by decide +kernel

private theorem ok_root_10_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_2.l T5_11.l suffix3402 = some suffix3444 := by decide +kernel

private theorem ok_root_10_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_2.l T5_11.r suffix3444 = some suffix3447 := by decide +kernel

private theorem ok_root_10_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_2.r T5_11.l suffix3447 = some suffix3448 := by decide +kernel

private theorem ok_root_10_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_2.r T5_11.r suffix3448 = some suffix3448 := by decide +kernel

private theorem ok_root_10_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_2.l T5_11.l suffix3448 = some suffix3582 := by decide +kernel

private theorem ok_root_10_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_2.l T5_11.r suffix3582 = some suffix3635 := by decide +kernel

private theorem ok_root_10_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_2.r T5_11.l suffix3635 = some suffix3636 := by decide +kernel

private theorem ok_root_10_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_2.r T5_11.r suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_10_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_2.l T5_11.l suffix3637 = some suffix3853 := by decide +kernel

private theorem ok_root_10_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_2.l T5_11.r suffix3853 = some suffix3950 := by decide +kernel

private theorem ok_root_10_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_2.r T5_11.l suffix3950 = some suffix3954 := by decide +kernel

private theorem ok_root_10_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_2.r T5_11.r suffix3954 = some suffix3957 := by decide +kernel

private theorem ok_root_10_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_2.l T5_11.l suffix3957 = some suffix3957 := by decide +kernel

private theorem ok_root_10_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_2.l T5_11.r suffix3957 = some suffix3957 := by decide +kernel

private theorem ok_root_10_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_2.r T5_11.l suffix3957 = some suffix3957 := by decide +kernel

private theorem ok_root_10_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_2.r T5_11.r suffix3957 = some suffix3957 := by decide +kernel

private theorem ok_root_10_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_2.l T5_11.l suffix3957 = some suffix3958 := by decide +kernel

private theorem ok_root_10_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_2.l T5_11.r suffix3958 = some suffix3958 := by decide +kernel

private theorem ok_root_10_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_2.r T5_11.l suffix3958 = some suffix3958 := by decide +kernel

private theorem ok_root_10_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_2.r T5_11.r suffix3958 = some suffix3958 := by decide +kernel

private theorem ok_root_10_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_2.l T5_11.l suffix3958 = some suffix3959 := by decide +kernel

private theorem ok_root_10_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_2.l T5_11.r suffix3959 = some suffix3960 := by decide +kernel

private theorem ok_root_10_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_2.r T5_11.l suffix3960 = some suffix3960 := by decide +kernel

private theorem ok_root_10_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_2.r T5_11.r suffix3960 = some suffix3960 := by decide +kernel

private theorem ok_root_10_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_2.l T5_11.l suffix3960 = some suffix3961 := by decide +kernel

private theorem ok_root_10_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_2.l T5_11.r suffix3961 = some suffix3969 := by decide +kernel

private theorem ok_root_10_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_2.r T5_11.l suffix3969 = some suffix3969 := by decide +kernel

private theorem ok_root_10_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_2.r T5_11.r suffix3969 = some suffix3970 := by decide +kernel

private theorem ok_root_10_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_2.v).add T5_11.v) T1_5 T2_3 T3_10 T4_2 T5_11 suffix3362 = some suffix3970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_3 T3_10 T4_2 T5_11 suffix3363 = some suffix3970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_10_2_11_b0
            · exact ok_root_10_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
            · exact ok_root_10_2_11_b2
            · exact ok_root_10_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
            · exact ok_root_10_2_11_b4
            · exact ok_root_10_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_10_2_11_b6
            · exact ok_root_10_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_10_2_11_b8
            · exact ok_root_10_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_10_2_11_b10
            · exact ok_root_10_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_10_2_11_b12
            · exact ok_root_10_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
            · exact ok_root_10_2_11_b14
            · exact ok_root_10_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
            · exact ok_root_10_2_11_b16
            · exact ok_root_10_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
            · exact ok_root_10_2_11_b18
            · exact ok_root_10_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_10_2_11_b20
            · exact ok_root_10_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_10_2_11_b22
            · exact ok_root_10_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
            · exact ok_root_10_2_11_b24
            · exact ok_root_10_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_10_2_11_b26
            · exact ok_root_10_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
            · exact ok_root_10_2_11_b28
            · exact ok_root_10_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_10_2_11_b30
            · exact ok_root_10_2_11_b31

private theorem ok_root_10_2 : run_root_10 T4_2 suffix3292 = some suffix3970 := by
  have h12 : allH [] run_root_10_2 suffix3970 = some suffix3970 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

private theorem ok_root_10_3 : run_root_10 T4_3 suffix3970 = some suffix3971 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix3971 = some suffix3971 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix3971 = some suffix3971 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix3971 = some suffix3971 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix3971 = some suffix3972 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix3972 = some suffix3973 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix3973 = some suffix3976 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix3976 = some suffix3979 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix3979 = some suffix3982 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix635 = some suffix3982 := by
  have h12 : allH [] run_root_10 suffix3982 = some suffix3982 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private theorem ok_root_11 : run_root T3_11 suffix3982 = some suffix4031 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_3.v) T1_5 T2_3 L3 L4 L5 suffix0 = some suffix4031 := by
  have h12 : allH [] run_root suffix4031 = some suffix4031 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_3 L3 L4 L5 hs_5_3 = true := by
  rw [Replay05_03.original]
  exact Replay05_03.checked
#print axioms sub2_5_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
