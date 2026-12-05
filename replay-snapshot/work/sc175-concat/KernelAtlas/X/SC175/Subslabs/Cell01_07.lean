import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_7.v).add v.v) T1_1 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix7 = some suffix26 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix26 = some suffix88 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix88 = some suffix229 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix229 = some suffix269 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix269 = some suffix284 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix284 = some suffix310 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_7.v).add T3_7.v).add v.v) T1_1 T2_7 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix310 = some suffix310 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix310 = some suffix313 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix313 = some suffix519 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix519 = some suffix627 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix627 = some suffix628 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix310 = some suffix628 := by
  have h12 : allH [] run_root_7 suffix628 = some suffix628 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix628 = some suffix654 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix654 = some suffix693 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add v.v) T1_1 T2_7 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix693 = some suffix693 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix693 = some suffix693 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix693 = some suffix693 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix693 = some suffix694 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix694 = some suffix695 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix695 = some suffix698 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix698 = some suffix701 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix701 = some suffix704 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix704 = some suffix725 := by decide +kernel

private noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_9.v).add v.v) T1_1 T2_7 T3_10 T4_9 v

private theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix725 = some suffix725 := by decide +kernel

private theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix725 = some suffix726 := by decide +kernel

private theorem ok_root_10_9_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_2.l suffix727 = some suffix729 := by decide +kernel

private theorem ok_root_10_9_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_2.r suffix729 = some suffix821 := by decide +kernel

private theorem ok_root_10_9_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_2.l suffix821 = some suffix822 := by decide +kernel

private theorem ok_root_10_9_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_2.r suffix822 = some suffix996 := by decide +kernel

private theorem ok_root_10_9_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_2.l suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_10_9_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_2.r suffix997 = some suffix1076 := by decide +kernel

private theorem ok_root_10_9_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_2.l suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_10_9_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_2.r suffix1077 = some suffix1237 := by decide +kernel

private theorem ok_root_10_9_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_2.l suffix1237 = some suffix1238 := by decide +kernel

private theorem ok_root_10_9_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_2.r suffix1238 = some suffix1275 := by decide +kernel

private theorem ok_root_10_9_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_2.l suffix1275 = some suffix1275 := by decide +kernel

private theorem ok_root_10_9_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_2.r suffix1275 = some suffix1346 := by decide +kernel

private theorem ok_root_10_9_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_2.l suffix1346 = some suffix1347 := by decide +kernel

private theorem ok_root_10_9_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_2.r suffix1347 = some suffix1390 := by decide +kernel

private theorem ok_root_10_9_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_2.l suffix1390 = some suffix1390 := by decide +kernel

private theorem ok_root_10_9_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_2.r suffix1390 = some suffix1475 := by decide +kernel

private theorem ok_root_10_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_2.l suffix1475 = some suffix1475 := by decide +kernel

private theorem ok_root_10_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_2.r suffix1475 = some suffix1476 := by decide +kernel

private theorem ok_root_10_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_2.l suffix1476 = some suffix1476 := by decide +kernel

private theorem ok_root_10_9_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_2.r suffix1476 = some suffix1477 := by decide +kernel

private theorem ok_root_10_9_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_2.l suffix1477 = some suffix1477 := by decide +kernel

private theorem ok_root_10_9_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_2.r suffix1477 = some suffix1478 := by decide +kernel

private theorem ok_root_10_9_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_2.l suffix1478 = some suffix1478 := by decide +kernel

private theorem ok_root_10_9_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_2.r suffix1478 = some suffix1479 := by decide +kernel

private theorem ok_root_10_9_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_2.l suffix1479 = some suffix1479 := by decide +kernel

private theorem ok_root_10_9_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_2.r suffix1479 = some suffix1480 := by decide +kernel

private theorem ok_root_10_9_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_2.l suffix1480 = some suffix1480 := by decide +kernel

private theorem ok_root_10_9_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_2.r suffix1480 = some suffix1481 := by decide +kernel

private theorem ok_root_10_9_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_2.l suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_10_9_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_2.r suffix1481 = some suffix1482 := by decide +kernel

private theorem ok_root_10_9_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_2.l suffix1482 = some suffix1482 := by decide +kernel

private theorem ok_root_10_9_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_2.r suffix1482 = some suffix1483 := by decide +kernel

private theorem ok_root_10_9_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_2.v) T1_1 T2_7 T3_10 T4_9 T5_2 suffix726 = some suffix1483 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_7 T3_10 T4_9 T5_2 suffix727 = some suffix1483
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_10_9_2_b0
            · exact ok_root_10_9_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix822)
            · exact ok_root_10_9_2_b2
            · exact ok_root_10_9_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_10_9_2_b4
            · exact ok_root_10_9_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_10_9_2_b6
            · exact ok_root_10_9_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_10_9_2_b8
            · exact ok_root_10_9_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_10_9_2_b10
            · exact ok_root_10_9_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_10_9_2_b12
            · exact ok_root_10_9_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_10_9_2_b14
            · exact ok_root_10_9_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
            · exact ok_root_10_9_2_b16
            · exact ok_root_10_9_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
            · exact ok_root_10_9_2_b18
            · exact ok_root_10_9_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_10_9_2_b20
            · exact ok_root_10_9_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_10_9_2_b22
            · exact ok_root_10_9_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_10_9_2_b24
            · exact ok_root_10_9_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
            · exact ok_root_10_9_2_b26
            · exact ok_root_10_9_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1481)
            · exact ok_root_10_9_2_b28
            · exact ok_root_10_9_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
            · exact ok_root_10_9_2_b30
            · exact ok_root_10_9_2_b31

private theorem ok_root_10_9_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_3.l suffix1484 = some suffix1530 := by decide +kernel

private theorem ok_root_10_9_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_9.l T5_3.r suffix1530 = some suffix1531 := by decide +kernel

private theorem ok_root_10_9_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_3.l suffix1531 = some suffix1771 := by decide +kernel

private theorem ok_root_10_9_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_9.r T5_3.r suffix1771 = some suffix1778 := by decide +kernel

private theorem ok_root_10_9_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_3.l suffix1778 = some suffix1827 := by decide +kernel

private theorem ok_root_10_9_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_9.l T5_3.r suffix1827 = some suffix1828 := by decide +kernel

private theorem ok_root_10_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_3.l suffix1828 = some suffix2003 := by decide +kernel

private theorem ok_root_10_9_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_9.r T5_3.r suffix2003 = some suffix2004 := by decide +kernel

private theorem ok_root_10_9_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_3.l suffix2004 = some suffix2090 := by decide +kernel

private theorem ok_root_10_9_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_9.l T5_3.r suffix2090 = some suffix2096 := by decide +kernel

private theorem ok_root_10_9_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.l suffix2097 = some suffix2122 := by decide +kernel

private theorem ok_root_10_9_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.r suffix2122 = some suffix2145 := by decide +kernel

private theorem ok_root_10_9_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.l suffix2145 = some suffix2167 := by decide +kernel

private theorem ok_root_10_9_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.r suffix2167 = some suffix2191 := by decide +kernel

private theorem ok_root_10_9_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.l suffix2191 = some suffix2224 := by decide +kernel

private theorem ok_root_10_9_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.r suffix2224 = some suffix2257 := by decide +kernel

private theorem ok_root_10_9_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.l suffix2257 = some suffix2290 := by decide +kernel

private theorem ok_root_10_9_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.r suffix2290 = some suffix2323 := by decide +kernel

private theorem ok_root_10_9_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.l suffix2323 = some suffix2324 := by decide +kernel

private theorem ok_root_10_9_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.r suffix2324 = some suffix2335 := by decide +kernel

private theorem ok_root_10_9_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.l suffix2335 = some suffix2336 := by decide +kernel

private theorem ok_root_10_9_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.r suffix2336 = some suffix2355 := by decide +kernel

private theorem ok_root_10_9_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.l suffix2355 = some suffix2386 := by decide +kernel

private theorem ok_root_10_9_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.r suffix2386 = some suffix2419 := by decide +kernel

private theorem ok_root_10_9_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.l suffix2419 = some suffix2444 := by decide +kernel

private theorem ok_root_10_9_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.r suffix2444 = some suffix2477 := by decide +kernel

private theorem ok_root_10_9_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.l suffix2477 = some suffix2478 := by decide +kernel

private theorem ok_root_10_9_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.r suffix2478 = some suffix2479 := by decide +kernel

private theorem ok_root_10_9_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.l suffix2479 = some suffix2480 := by decide +kernel

private theorem ok_root_10_9_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.r suffix2480 = some suffix2481 := by decide +kernel

private theorem ok_root_10_9_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.l suffix2481 = some suffix2482 := by decide +kernel

private theorem ok_root_10_9_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.r suffix2482 = some suffix2483 := by decide +kernel

private theorem ok_root_10_9_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.l suffix2483 = some suffix2501 := by decide +kernel

private theorem ok_root_10_9_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.r suffix2501 = some suffix2524 := by decide +kernel

private theorem ok_root_10_9_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.l suffix2524 = some suffix2525 := by decide +kernel

private theorem ok_root_10_9_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.r suffix2525 = some suffix2526 := by decide +kernel

private theorem ok_root_10_9_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.l suffix2526 = some suffix2526 := by decide +kernel

private theorem ok_root_10_9_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.r suffix2526 = some suffix2527 := by decide +kernel

private theorem ok_root_10_9_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.l suffix2527 = some suffix2528 := by decide +kernel

private theorem ok_root_10_9_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.r suffix2528 = some suffix2529 := by decide +kernel

private theorem ok_root_10_9_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.l suffix2529 = some suffix2530 := by decide +kernel

private theorem ok_root_10_9_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.r suffix2530 = some suffix2531 := by decide +kernel

private theorem ok_root_10_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_3.l suffix2096 = some suffix2531 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_7.r T3_10.l T4_9.r T5_3.l suffix2097 = some suffix2531
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2477)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_10_9_3_b10_b0
            · exact ok_root_10_9_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
            · exact ok_root_10_9_3_b10_b2
            · exact ok_root_10_9_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_10_9_3_b10_b4
            · exact ok_root_10_9_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_10_9_3_b10_b6
            · exact ok_root_10_9_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2355)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
            · exact ok_root_10_9_3_b10_b8
            · exact ok_root_10_9_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_10_9_3_b10_b10
            · exact ok_root_10_9_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_10_9_3_b10_b12
            · exact ok_root_10_9_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2444)
            · exact ok_root_10_9_3_b10_b14
            · exact ok_root_10_9_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2478)
            · exact ok_root_10_9_3_b10_b16
            · exact ok_root_10_9_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
            · exact ok_root_10_9_3_b10_b18
            · exact ok_root_10_9_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
            · exact ok_root_10_9_3_b10_b20
            · exact ok_root_10_9_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_10_9_3_b10_b22
            · exact ok_root_10_9_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2525)
            · exact ok_root_10_9_3_b10_b24
            · exact ok_root_10_9_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2526)
            · exact ok_root_10_9_3_b10_b26
            · exact ok_root_10_9_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_10_9_3_b10_b28
            · exact ok_root_10_9_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
            · exact ok_root_10_9_3_b10_b30
            · exact ok_root_10_9_3_b10_b31

private theorem ok_root_10_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_9.r T5_3.r suffix2531 = some suffix2666 := by decide +kernel

private theorem ok_root_10_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_3.l suffix2666 = some suffix2747 := by decide +kernel

private theorem ok_root_10_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_9.l T5_3.r suffix2747 = some suffix2756 := by decide +kernel

private theorem ok_root_10_9_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.l suffix2757 = some suffix2790 := by decide +kernel

private theorem ok_root_10_9_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.r suffix2790 = some suffix2823 := by decide +kernel

private theorem ok_root_10_9_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.l suffix2823 = some suffix2856 := by decide +kernel

private theorem ok_root_10_9_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.r suffix2856 = some suffix2889 := by decide +kernel

private theorem ok_root_10_9_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.l suffix2889 = some suffix2890 := by decide +kernel

private theorem ok_root_10_9_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.r suffix2890 = some suffix2891 := by decide +kernel

private theorem ok_root_10_9_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.l suffix2891 = some suffix2892 := by decide +kernel

private theorem ok_root_10_9_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.r suffix2892 = some suffix2893 := by decide +kernel

private theorem ok_root_10_9_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.l suffix2893 = some suffix2926 := by decide +kernel

private theorem ok_root_10_9_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.r suffix2926 = some suffix2959 := by decide +kernel

private theorem ok_root_10_9_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.l suffix2959 = some suffix2992 := by decide +kernel

private theorem ok_root_10_9_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.r suffix2992 = some suffix3025 := by decide +kernel

private theorem ok_root_10_9_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.l suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_10_9_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.r suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_10_9_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.l suffix3027 = some suffix3028 := by decide +kernel

private theorem ok_root_10_9_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.r suffix3028 = some suffix3029 := by decide +kernel

private theorem ok_root_10_9_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.l suffix3029 = some suffix3062 := by decide +kernel

private theorem ok_root_10_9_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.r suffix3062 = some suffix3063 := by decide +kernel

private theorem ok_root_10_9_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.l suffix3063 = some suffix3095 := by decide +kernel

private theorem ok_root_10_9_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.r suffix3095 = some suffix3128 := by decide +kernel

private theorem ok_root_10_9_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.l suffix3128 = some suffix3129 := by decide +kernel

private theorem ok_root_10_9_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.r suffix3129 = some suffix3130 := by decide +kernel

private theorem ok_root_10_9_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.l suffix3130 = some suffix3131 := by decide +kernel

private theorem ok_root_10_9_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.r suffix3131 = some suffix3132 := by decide +kernel

private theorem ok_root_10_9_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.l suffix3132 = some suffix3133 := by decide +kernel

private theorem ok_root_10_9_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.r suffix3133 = some suffix3166 := by decide +kernel

private theorem ok_root_10_9_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.l suffix3166 = some suffix3167 := by decide +kernel

private theorem ok_root_10_9_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.r suffix3167 = some suffix3168 := by decide +kernel

private theorem ok_root_10_9_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.l suffix3168 = some suffix3169 := by decide +kernel

private theorem ok_root_10_9_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.r suffix3169 = some suffix3170 := by decide +kernel

private theorem ok_root_10_9_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.l suffix3170 = some suffix3171 := by decide +kernel

private theorem ok_root_10_9_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.r suffix3171 = some suffix3172 := by decide +kernel

private theorem ok_root_10_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.l suffix2756 = some suffix3172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.l suffix2757 = some suffix3172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_10_9_3_b14_b0
            · exact ok_root_10_9_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_10_9_3_b14_b2
            · exact ok_root_10_9_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_10_9_3_b14_b4
            · exact ok_root_10_9_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
            · exact ok_root_10_9_3_b14_b6
            · exact ok_root_10_9_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
            · exact ok_root_10_9_3_b14_b8
            · exact ok_root_10_9_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
            · exact ok_root_10_9_3_b14_b10
            · exact ok_root_10_9_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_10_9_3_b14_b12
            · exact ok_root_10_9_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_10_9_3_b14_b14
            · exact ok_root_10_9_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_10_9_3_b14_b16
            · exact ok_root_10_9_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_10_9_3_b14_b18
            · exact ok_root_10_9_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_10_9_3_b14_b20
            · exact ok_root_10_9_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
            · exact ok_root_10_9_3_b14_b22
            · exact ok_root_10_9_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_10_9_3_b14_b24
            · exact ok_root_10_9_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
            · exact ok_root_10_9_3_b14_b26
            · exact ok_root_10_9_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_10_9_3_b14_b28
            · exact ok_root_10_9_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
            · exact ok_root_10_9_3_b14_b30
            · exact ok_root_10_9_3_b14_b31

private theorem ok_root_10_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.r suffix3172 = some suffix3293 := by decide +kernel

private theorem ok_root_10_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_3.l suffix3293 = some suffix3294 := by decide +kernel

private theorem ok_root_10_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_3.r suffix3294 = some suffix3294 := by decide +kernel

private theorem ok_root_10_9_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_3.l suffix3294 = some suffix3295 := by decide +kernel

private theorem ok_root_10_9_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_3.r suffix3295 = some suffix3295 := by decide +kernel

private theorem ok_root_10_9_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_3.l suffix3295 = some suffix3296 := by decide +kernel

private theorem ok_root_10_9_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_3.r suffix3296 = some suffix3296 := by decide +kernel

private theorem ok_root_10_9_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_3.l suffix3296 = some suffix3297 := by decide +kernel

private theorem ok_root_10_9_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_3.r suffix3297 = some suffix3298 := by decide +kernel

private theorem ok_root_10_9_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_3.l suffix3298 = some suffix3299 := by decide +kernel

private theorem ok_root_10_9_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_3.r suffix3299 = some suffix3300 := by decide +kernel

private theorem ok_root_10_9_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_3.l suffix3300 = some suffix3301 := by decide +kernel

private theorem ok_root_10_9_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_3.r suffix3301 = some suffix3302 := by decide +kernel

private theorem ok_root_10_9_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_3.l suffix3302 = some suffix3303 := by decide +kernel

private theorem ok_root_10_9_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_3.r suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_10_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_3.l suffix3304 = some suffix3321 := by decide +kernel

private theorem ok_root_10_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_3.r suffix3321 = some suffix3322 := by decide +kernel

private theorem ok_root_10_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_3.v) T1_1 T2_7 T3_10 T4_9 T5_3 suffix1483 = some suffix3322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_7 T3_10 T4_9 T5_3 suffix1484 = some suffix3322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_10_9_3_b0
            · exact ok_root_10_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_10_9_3_b2
            · exact ok_root_10_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_10_9_3_b4
            · exact ok_root_10_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_10_9_3_b6
            · exact ok_root_10_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_10_9_3_b8
            · exact ok_root_10_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
            · exact ok_root_10_9_3_b10
            · exact ok_root_10_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_10_9_3_b12
            · exact ok_root_10_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_10_9_3_b14
            · exact ok_root_10_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3298)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
            · exact ok_root_10_9_3_b16
            · exact ok_root_10_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
            · exact ok_root_10_9_3_b18
            · exact ok_root_10_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
            · exact ok_root_10_9_3_b20
            · exact ok_root_10_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3297)
            · exact ok_root_10_9_3_b22
            · exact ok_root_10_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
            · exact ok_root_10_9_3_b24
            · exact ok_root_10_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
            · exact ok_root_10_9_3_b26
            · exact ok_root_10_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
            · exact ok_root_10_9_3_b28
            · exact ok_root_10_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_10_9_3_b30
            · exact ok_root_10_9_3_b31

private theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix3322 = some suffix3328 := by decide +kernel

private theorem ok_root_10_9_5 : run_root_10_9 T5_5 suffix3328 = some suffix3329 := by decide +kernel

private theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix3329 = some suffix3330 := by decide +kernel

private theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix725 = some suffix3330 := by
  have h12 : allH [] run_root_10_9 suffix3330 = some suffix3330 := rfl
  have h11 := prepend (f := run_root_10_9) ok_root_10_9_11 h12
  have h10 := prepend (f := run_root_10_9) ok_root_10_9_10 h11
  have h9 := prepend (f := run_root_10_9) ok_root_10_9_9 h10
  have h8 := prepend (f := run_root_10_9) ok_root_10_9_8 h9
  have h7 := prepend (f := run_root_10_9) ok_root_10_9_7 h8
  have h6 := prepend (f := run_root_10_9) ok_root_10_9_6 h7
  have h5 := prepend (f := run_root_10_9) ok_root_10_9_5 h6
  have h4 := prepend (f := run_root_10_9) ok_root_10_9_4 h5
  have h3 := prepend (f := run_root_10_9) ok_root_10_9_3 h4
  have h2 := prepend (f := run_root_10_9) ok_root_10_9_2 h3
  have h1 := prepend (f := run_root_10_9) ok_root_10_9_1 h2
  have h0 := prepend (f := run_root_10_9) ok_root_10_9_0 h1
  exact h0

private noncomputable def run_root_10_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_10.v).add v.v) T1_1 T2_7 T3_10 T4_10 v

private theorem ok_root_10_10_0 : run_root_10_10 T5_0 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_10_1 : run_root_10_10 T5_1 suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_10_10_2 : run_root_10_10 T5_2 suffix3330 = some suffix3404 := by decide +kernel

private theorem ok_root_10_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_10.l T5_3.l suffix3405 = some suffix3442 := by decide +kernel

private theorem ok_root_10_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_10.l T5_3.r suffix3442 = some suffix3444 := by decide +kernel

private theorem ok_root_10_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_10.r T5_3.l suffix3444 = some suffix3444 := by decide +kernel

private theorem ok_root_10_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_10.r T5_3.r suffix3444 = some suffix3444 := by decide +kernel

private theorem ok_root_10_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_10.l T5_3.l suffix3444 = some suffix3504 := by decide +kernel

private theorem ok_root_10_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_10.l T5_3.r suffix3504 = some suffix3507 := by decide +kernel

private theorem ok_root_10_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_10.r T5_3.l suffix3507 = some suffix3508 := by decide +kernel

private theorem ok_root_10_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_10.r T5_3.r suffix3508 = some suffix3508 := by decide +kernel

private theorem ok_root_10_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_10.l T5_3.l suffix3508 = some suffix3675 := by decide +kernel

private theorem ok_root_10_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_10.l T5_3.r suffix3675 = some suffix3728 := by decide +kernel

private theorem ok_root_10_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_10.r T5_3.l suffix3728 = some suffix3729 := by decide +kernel

private theorem ok_root_10_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_10.r T5_3.r suffix3729 = some suffix3730 := by decide +kernel

private theorem ok_root_10_10_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l suffix3731 = some suffix3764 := by decide +kernel

private theorem ok_root_10_10_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r suffix3764 = some suffix3797 := by decide +kernel

private theorem ok_root_10_10_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l suffix3797 = some suffix3810 := by decide +kernel

private theorem ok_root_10_10_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r suffix3810 = some suffix3827 := by decide +kernel

private theorem ok_root_10_10_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l suffix3827 = some suffix3828 := by decide +kernel

private theorem ok_root_10_10_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r suffix3828 = some suffix3829 := by decide +kernel

private theorem ok_root_10_10_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l suffix3829 = some suffix3830 := by decide +kernel

private theorem ok_root_10_10_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_10_10_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l suffix3831 = some suffix3863 := by decide +kernel

private theorem ok_root_10_10_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r suffix3863 = some suffix3896 := by decide +kernel

private theorem ok_root_10_10_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l suffix3896 = some suffix3897 := by decide +kernel

private theorem ok_root_10_10_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r suffix3897 = some suffix3926 := by decide +kernel

private theorem ok_root_10_10_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l suffix3926 = some suffix3927 := by decide +kernel

private theorem ok_root_10_10_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r suffix3927 = some suffix3928 := by decide +kernel

private theorem ok_root_10_10_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l suffix3928 = some suffix3929 := by decide +kernel

private theorem ok_root_10_10_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r suffix3929 = some suffix3930 := by decide +kernel

private theorem ok_root_10_10_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l suffix3930 = some suffix3945 := by decide +kernel

private theorem ok_root_10_10_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r suffix3945 = some suffix3967 := by decide +kernel

private theorem ok_root_10_10_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l suffix3967 = some suffix3968 := by decide +kernel

private theorem ok_root_10_10_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r suffix3968 = some suffix3969 := by decide +kernel

private theorem ok_root_10_10_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l suffix3969 = some suffix3970 := by decide +kernel

private theorem ok_root_10_10_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r suffix3970 = some suffix3971 := by decide +kernel

private theorem ok_root_10_10_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l suffix3971 = some suffix3972 := by decide +kernel

private theorem ok_root_10_10_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r suffix3972 = some suffix3973 := by decide +kernel

private theorem ok_root_10_10_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l suffix3973 = some suffix3987 := by decide +kernel

private theorem ok_root_10_10_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r suffix3987 = some suffix4018 := by decide +kernel

private theorem ok_root_10_10_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l suffix4018 = some suffix4019 := by decide +kernel

private theorem ok_root_10_10_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r suffix4019 = some suffix4020 := by decide +kernel

private theorem ok_root_10_10_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l suffix4020 = some suffix4021 := by decide +kernel

private theorem ok_root_10_10_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r suffix4021 = some suffix4022 := by decide +kernel

private theorem ok_root_10_10_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l suffix4022 = some suffix4023 := by decide +kernel

private theorem ok_root_10_10_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r suffix4023 = some suffix4024 := by decide +kernel

private theorem ok_root_10_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.l suffix3730 = some suffix4024 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.l suffix3731 = some suffix4024
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_10_10_3_b12_b0
            · exact ok_root_10_10_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_10_10_3_b12_b2
            · exact ok_root_10_10_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_10_10_3_b12_b4
            · exact ok_root_10_10_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
            · exact ok_root_10_10_3_b12_b6
            · exact ok_root_10_10_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
            · exact ok_root_10_10_3_b12_b8
            · exact ok_root_10_10_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
            · exact ok_root_10_10_3_b12_b10
            · exact ok_root_10_10_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
            · exact ok_root_10_10_3_b12_b12
            · exact ok_root_10_10_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_10_10_3_b12_b14
            · exact ok_root_10_10_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_10_10_3_b12_b16
            · exact ok_root_10_10_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3968)
            · exact ok_root_10_10_3_b12_b18
            · exact ok_root_10_10_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
            · exact ok_root_10_10_3_b12_b20
            · exact ok_root_10_10_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
            · exact ok_root_10_10_3_b12_b22
            · exact ok_root_10_10_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_10_10_3_b12_b24
            · exact ok_root_10_10_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
            · exact ok_root_10_10_3_b12_b26
            · exact ok_root_10_10_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
            · exact ok_root_10_10_3_b12_b28
            · exact ok_root_10_10_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_10_10_3_b12_b30
            · exact ok_root_10_10_3_b12_b31

private theorem ok_root_10_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_10.l T5_3.r suffix4024 = some suffix4149 := by decide +kernel

private theorem ok_root_10_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_10.r T5_3.l suffix4149 = some suffix4153 := by decide +kernel

private theorem ok_root_10_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_10.r T5_3.r suffix4153 = some suffix4156 := by decide +kernel

private theorem ok_root_10_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_10.l T5_3.l suffix4156 = some suffix4156 := by decide +kernel

private theorem ok_root_10_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_10.l T5_3.r suffix4156 = some suffix4156 := by decide +kernel

private theorem ok_root_10_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_10.r T5_3.l suffix4156 = some suffix4156 := by decide +kernel

private theorem ok_root_10_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_10.r T5_3.r suffix4156 = some suffix4156 := by decide +kernel

private theorem ok_root_10_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_10.l T5_3.l suffix4156 = some suffix4157 := by decide +kernel

private theorem ok_root_10_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_10.l T5_3.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_10_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_10.r T5_3.l suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_10_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_10.r T5_3.r suffix4157 = some suffix4157 := by decide +kernel

private theorem ok_root_10_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_10.l T5_3.l suffix4157 = some suffix4158 := by decide +kernel

private theorem ok_root_10_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_10.l T5_3.r suffix4158 = some suffix4159 := by decide +kernel

private theorem ok_root_10_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_10.r T5_3.l suffix4159 = some suffix4159 := by decide +kernel

private theorem ok_root_10_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_10.r T5_3.r suffix4159 = some suffix4159 := by decide +kernel

private theorem ok_root_10_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_10.l T5_3.l suffix4159 = some suffix4167 := by decide +kernel

private theorem ok_root_10_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_10.l T5_3.r suffix4167 = some suffix4175 := by decide +kernel

private theorem ok_root_10_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_10.r T5_3.l suffix4175 = some suffix4175 := by decide +kernel

private theorem ok_root_10_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_10.r T5_3.r suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_10_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_10.v).add T5_3.v) T1_1 T2_7 T3_10 T4_10 T5_3 suffix3404 = some suffix4176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_7 T3_10 T4_10 T5_3 suffix3405 = some suffix4176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_10_10_3_b0
            · exact ok_root_10_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
            · exact ok_root_10_10_3_b2
            · exact ok_root_10_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
            · exact ok_root_10_10_3_b4
            · exact ok_root_10_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
            · exact ok_root_10_10_3_b6
            · exact ok_root_10_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3675)
            · exact ok_root_10_10_3_b8
            · exact ok_root_10_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_10_10_3_b10
            · exact ok_root_10_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
            · exact ok_root_10_10_3_b12
            · exact ok_root_10_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_10_10_3_b14
            · exact ok_root_10_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
            · exact ok_root_10_10_3_b16
            · exact ok_root_10_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
            · exact ok_root_10_10_3_b18
            · exact ok_root_10_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_10_10_3_b20
            · exact ok_root_10_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_10_10_3_b22
            · exact ok_root_10_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_10_10_3_b24
            · exact ok_root_10_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_10_10_3_b26
            · exact ok_root_10_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_10_10_3_b28
            · exact ok_root_10_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_10_10_3_b30
            · exact ok_root_10_10_3_b31

private theorem ok_root_10_10_4 : run_root_10_10 T5_4 suffix4176 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_5 : run_root_10_10 T5_5 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_6 : run_root_10_10 T5_6 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_7 : run_root_10_10 T5_7 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_8 : run_root_10_10 T5_8 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_9 : run_root_10_10 T5_9 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_10 : run_root_10_10 T5_10 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10_11 : run_root_10_10 T5_11 suffix4180 = some suffix4180 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix3330 = some suffix4180 := by
  have h12 : allH [] run_root_10_10 suffix4180 = some suffix4180 := rfl
  have h11 := prepend (f := run_root_10_10) ok_root_10_10_11 h12
  have h10 := prepend (f := run_root_10_10) ok_root_10_10_10 h11
  have h9 := prepend (f := run_root_10_10) ok_root_10_10_9 h10
  have h8 := prepend (f := run_root_10_10) ok_root_10_10_8 h9
  have h7 := prepend (f := run_root_10_10) ok_root_10_10_7 h8
  have h6 := prepend (f := run_root_10_10) ok_root_10_10_6 h7
  have h5 := prepend (f := run_root_10_10) ok_root_10_10_5 h6
  have h4 := prepend (f := run_root_10_10) ok_root_10_10_4 h5
  have h3 := prepend (f := run_root_10_10) ok_root_10_10_3 h4
  have h2 := prepend (f := run_root_10_10) ok_root_10_10_2 h3
  have h1 := prepend (f := run_root_10_10) ok_root_10_10_1 h2
  have h0 := prepend (f := run_root_10_10) ok_root_10_10_0 h1
  exact h0

private theorem ok_root_10_11 : run_root_10 T4_11 suffix4180 = some suffix4181 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix693 = some suffix4181 := by
  have h12 : allH [] run_root_10 suffix4181 = some suffix4181 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix4181 = some suffix4230 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_7.v) T1_1 T2_7 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_7 L3 L4 L5 hs_1_7 = true := by
  rw [Replay01_07.original]
  exact Replay01_07.checked
#print axioms sub2_1_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
