import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_4.v).add v.v) T1_3 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix20 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix20 = some suffix73 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add v.v) T1_3 T2_4 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_4 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix73 = some suffix74 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix74 = some suffix258 := by decide +kernel

private theorem ok_root_2_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_0.l T5_7.l suffix259 = some suffix260 := by decide +kernel

private theorem ok_root_2_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_0.l T5_7.r suffix260 = some suffix261 := by decide +kernel

private theorem ok_root_2_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_0.r T5_7.l suffix261 = some suffix261 := by decide +kernel

private theorem ok_root_2_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_0.r T5_7.r suffix261 = some suffix261 := by decide +kernel

private theorem ok_root_2_0_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix262 = some suffix294 := by decide +kernel

private theorem ok_root_2_0_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix294 = some suffix295 := by decide +kernel

private theorem ok_root_2_0_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix295 = some suffix296 := by decide +kernel

private theorem ok_root_2_0_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix296 = some suffix297 := by decide +kernel

private theorem ok_root_2_0_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix297 = some suffix330 := by decide +kernel

private theorem ok_root_2_0_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix330 = some suffix363 := by decide +kernel

private theorem ok_root_2_0_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix363 = some suffix396 := by decide +kernel

private theorem ok_root_2_0_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix396 = some suffix429 := by decide +kernel

private theorem ok_root_2_0_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix429 = some suffix430 := by decide +kernel

private theorem ok_root_2_0_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix430 = some suffix431 := by decide +kernel

private theorem ok_root_2_0_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix431 = some suffix432 := by decide +kernel

private theorem ok_root_2_0_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix432 = some suffix433 := by decide +kernel

private theorem ok_root_2_0_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix433 = some suffix466 := by decide +kernel

private theorem ok_root_2_0_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix466 = some suffix467 := by decide +kernel

private theorem ok_root_2_0_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix467 = some suffix468 := by decide +kernel

private theorem ok_root_2_0_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix468 = some suffix469 := by decide +kernel

private theorem ok_root_2_0_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix469 = some suffix470 := by decide +kernel

private theorem ok_root_2_0_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix470 = some suffix471 := by decide +kernel

private theorem ok_root_2_0_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix471 = some suffix472 := by decide +kernel

private theorem ok_root_2_0_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix472 = some suffix473 := by decide +kernel

private theorem ok_root_2_0_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix473 = some suffix506 := by decide +kernel

private theorem ok_root_2_0_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix506 = some suffix507 := by decide +kernel

private theorem ok_root_2_0_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix507 = some suffix508 := by decide +kernel

private theorem ok_root_2_0_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix508 = some suffix509 := by decide +kernel

private theorem ok_root_2_0_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix509 = some suffix510 := by decide +kernel

private theorem ok_root_2_0_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix510 = some suffix511 := by decide +kernel

private theorem ok_root_2_0_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix511 = some suffix512 := by decide +kernel

private theorem ok_root_2_0_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix512 = some suffix512 := by decide +kernel

private theorem ok_root_2_0_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix512 = some suffix545 := by decide +kernel

private theorem ok_root_2_0_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix545 = some suffix546 := by decide +kernel

private theorem ok_root_2_0_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix546 = some suffix547 := by decide +kernel

private theorem ok_root_2_0_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix547 = some suffix548 := by decide +kernel

private theorem ok_root_2_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.l suffix261 = some suffix548 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.l suffix262 = some suffix548
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix294)
            · exact ok_root_2_0_7_b4_b0
            · exact ok_root_2_0_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix296)
            · exact ok_root_2_0_7_b4_b2
            · exact ok_root_2_0_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
            · exact ok_root_2_0_7_b4_b4
            · exact ok_root_2_0_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_2_0_7_b4_b6
            · exact ok_root_2_0_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix433)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_2_0_7_b4_b8
            · exact ok_root_2_0_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_2_0_7_b4_b10
            · exact ok_root_2_0_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_2_0_7_b4_b12
            · exact ok_root_2_0_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_2_0_7_b4_b14
            · exact ok_root_2_0_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_0_7_b4_b16
            · exact ok_root_2_0_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix472)
            · exact ok_root_2_0_7_b4_b18
            · exact ok_root_2_0_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
            · exact ok_root_2_0_7_b4_b20
            · exact ok_root_2_0_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
            · exact ok_root_2_0_7_b4_b22
            · exact ok_root_2_0_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_2_0_7_b4_b24
            · exact ok_root_2_0_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_0_7_b4_b26
            · exact ok_root_2_0_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_2_0_7_b4_b28
            · exact ok_root_2_0_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
            · exact ok_root_2_0_7_b4_b30
            · exact ok_root_2_0_7_b4_b31

private theorem ok_root_2_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_0.l T5_7.r suffix548 = some suffix562 := by decide +kernel

private theorem ok_root_2_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_0.r T5_7.l suffix562 = some suffix572 := by decide +kernel

private theorem ok_root_2_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_0.r T5_7.r suffix572 = some suffix577 := by decide +kernel

private theorem ok_root_2_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_0.l T5_7.l suffix577 = some suffix577 := by decide +kernel

private theorem ok_root_2_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_0.l T5_7.r suffix577 = some suffix577 := by decide +kernel

private theorem ok_root_2_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_0.r T5_7.l suffix577 = some suffix577 := by decide +kernel

private theorem ok_root_2_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_0.r T5_7.r suffix577 = some suffix577 := by decide +kernel

private theorem ok_root_2_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_0.l T5_7.l suffix577 = some suffix587 := by decide +kernel

private theorem ok_root_2_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_0.l T5_7.r suffix587 = some suffix588 := by decide +kernel

private theorem ok_root_2_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_0.r T5_7.l suffix588 = some suffix589 := by decide +kernel

private theorem ok_root_2_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_0.r T5_7.r suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_2_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_0.l T5_7.l suffix590 = some suffix591 := by decide +kernel

private theorem ok_root_2_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_0.l T5_7.r suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_2_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_0.r T5_7.l suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_2_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_0.r T5_7.r suffix591 = some suffix591 := by decide +kernel

private theorem ok_root_2_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_0.l T5_7.l suffix591 = some suffix605 := by decide +kernel

private theorem ok_root_2_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_0.l T5_7.r suffix605 = some suffix606 := by decide +kernel

private theorem ok_root_2_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_0.r T5_7.l suffix606 = some suffix607 := by decide +kernel

private theorem ok_root_2_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_0.r T5_7.r suffix607 = some suffix608 := by decide +kernel

private theorem ok_root_2_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_0.l T5_7.l suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_0.l T5_7.r suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_0.r T5_7.l suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_0.r T5_7.r suffix608 = some suffix608 := by decide +kernel

private theorem ok_root_2_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_0.l T5_7.l suffix608 = some suffix613 := by decide +kernel

private theorem ok_root_2_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_0.l T5_7.r suffix613 = some suffix614 := by decide +kernel

private theorem ok_root_2_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_0.r T5_7.l suffix614 = some suffix615 := by decide +kernel

private theorem ok_root_2_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_0.r T5_7.r suffix615 = some suffix615 := by decide +kernel

private theorem ok_root_2_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_0.v).add T5_7.v) T1_3 T2_4 T3_2 T4_0 T5_7 suffix258 = some suffix615 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_2 T4_0 T5_7 suffix259 = some suffix615
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix260)
            · exact ok_root_2_0_7_b0
            · exact ok_root_2_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
            · exact ok_root_2_0_7_b2
            · exact ok_root_2_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_2_0_7_b4
            · exact ok_root_2_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_0_7_b6
            · exact ok_root_2_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_2_0_7_b8
            · exact ok_root_2_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_2_0_7_b10
            · exact ok_root_2_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_2_0_7_b12
            · exact ok_root_2_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_2_0_7_b14
            · exact ok_root_2_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_0_7_b16
            · exact ok_root_2_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_0_7_b18
            · exact ok_root_2_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_0_7_b20
            · exact ok_root_2_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_2_0_7_b22
            · exact ok_root_2_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_0_7_b24
            · exact ok_root_2_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_0_7_b26
            · exact ok_root_2_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
            · exact ok_root_2_0_7_b28
            · exact ok_root_2_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
            · exact ok_root_2_0_7_b30
            · exact ok_root_2_0_7_b31

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix615 = some suffix617 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix617 = some suffix617 := by decide +kernel

private theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix617 = some suffix617 := by decide +kernel

private theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix617 = some suffix617 := by decide +kernel

private theorem ok_root_2_0 : run_root_2 T4_0 suffix73 = some suffix617 := by
  have h12 : allH [] run_root_2_0 suffix617 = some suffix617 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

private theorem ok_root_2_1 : run_root_2 T4_1 suffix617 = some suffix619 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix619 = some suffix619 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix619 = some suffix621 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix621 = some suffix638 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix638 = some suffix644 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix644 = some suffix647 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix647 = some suffix649 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix649 = some suffix651 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix651 = some suffix668 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_4 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix668 = some suffix668 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix668 = some suffix669 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix670 = some suffix671 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix671 = some suffix677 := by decide +kernel

private theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_6.l suffix678 = some suffix698 := by decide +kernel

private theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_6.r suffix698 = some suffix770 := by decide +kernel

private theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_6.l suffix770 = some suffix772 := by decide +kernel

private theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_6.r suffix772 = some suffix851 := by decide +kernel

private theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.l suffix851 = some suffix958 := by decide +kernel

private theorem ok_root_2_11_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.l suffix959 = some suffix960 := by decide +kernel

private theorem ok_root_2_11_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.r suffix960 = some suffix961 := by decide +kernel

private theorem ok_root_2_11_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.l suffix961 = some suffix994 := by decide +kernel

private theorem ok_root_2_11_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.r suffix994 = some suffix1027 := by decide +kernel

private theorem ok_root_2_11_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.l suffix1027 = some suffix1028 := by decide +kernel

private theorem ok_root_2_11_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.r suffix1028 = some suffix1029 := by decide +kernel

private theorem ok_root_2_11_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.l suffix1029 = some suffix1062 := by decide +kernel

private theorem ok_root_2_11_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.r suffix1062 = some suffix1095 := by decide +kernel

private theorem ok_root_2_11_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.l suffix1095 = some suffix1096 := by decide +kernel

private theorem ok_root_2_11_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.r suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_2_11_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.l suffix1097 = some suffix1114 := by decide +kernel

private theorem ok_root_2_11_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.r suffix1114 = some suffix1115 := by decide +kernel

private theorem ok_root_2_11_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.l suffix1115 = some suffix1116 := by decide +kernel

private theorem ok_root_2_11_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.r suffix1116 = some suffix1117 := by decide +kernel

private theorem ok_root_2_11_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.l suffix1117 = some suffix1142 := by decide +kernel

private theorem ok_root_2_11_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.r suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_2_11_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.l suffix1143 = some suffix1144 := by decide +kernel

private theorem ok_root_2_11_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.l T5_6.r.r suffix1144 = some suffix1145 := by decide +kernel

private theorem ok_root_2_11_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.l suffix1145 = some suffix1174 := by decide +kernel

private theorem ok_root_2_11_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.l.r T5_6.r.r suffix1174 = some suffix1198 := by decide +kernel

private theorem ok_root_2_11_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.l suffix1198 = some suffix1199 := by decide +kernel

private theorem ok_root_2_11_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.l T5_6.r.r suffix1199 = some suffix1200 := by decide +kernel

private theorem ok_root_2_11_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.l suffix1200 = some suffix1227 := by decide +kernel

private theorem ok_root_2_11_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.l.r T5_6.r.r suffix1227 = some suffix1250 := by decide +kernel

private theorem ok_root_2_11_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.l suffix1250 = some suffix1251 := by decide +kernel

private theorem ok_root_2_11_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.l T5_6.r.r suffix1251 = some suffix1251 := by decide +kernel

private theorem ok_root_2_11_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.l suffix1251 = some suffix1261 := by decide +kernel

private theorem ok_root_2_11_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.l.r T5_6.r.r suffix1261 = some suffix1266 := by decide +kernel

private theorem ok_root_2_11_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.l suffix1266 = some suffix1267 := by decide +kernel

private theorem ok_root_2_11_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.l T5_6.r.r suffix1267 = some suffix1267 := by decide +kernel

private theorem ok_root_2_11_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.l suffix1267 = some suffix1286 := by decide +kernel

private theorem ok_root_2_11_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.l.r T5_6.r.r suffix1286 = some suffix1300 := by decide +kernel

private theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.r suffix958 = some suffix1300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_11.l T5_6.r suffix959 = some suffix1300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
            · exact ok_root_2_11_6_b5_b0
            · exact ok_root_2_11_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_11_6_b5_b2
            · exact ok_root_2_11_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_2_11_6_b5_b4
            · exact ok_root_2_11_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
            · exact ok_root_2_11_6_b5_b6
            · exact ok_root_2_11_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_2_11_6_b5_b8
            · exact ok_root_2_11_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_2_11_6_b5_b10
            · exact ok_root_2_11_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
            · exact ok_root_2_11_6_b5_b12
            · exact ok_root_2_11_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_2_11_6_b5_b14
            · exact ok_root_2_11_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
            · exact ok_root_2_11_6_b5_b16
            · exact ok_root_2_11_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_2_11_6_b5_b18
            · exact ok_root_2_11_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
            · exact ok_root_2_11_6_b5_b20
            · exact ok_root_2_11_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_11_6_b5_b22
            · exact ok_root_2_11_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
            · exact ok_root_2_11_6_b5_b24
            · exact ok_root_2_11_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
            · exact ok_root_2_11_6_b5_b26
            · exact ok_root_2_11_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_2_11_6_b5_b28
            · exact ok_root_2_11_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_2_11_6_b5_b30
            · exact ok_root_2_11_6_b5_b31

private theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.l suffix1300 = some suffix1422 := by decide +kernel

private theorem ok_root_2_11_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix1423 = some suffix1456 := by decide +kernel

private theorem ok_root_2_11_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix1456 = some suffix1489 := by decide +kernel

private theorem ok_root_2_11_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix1489 = some suffix1518 := by decide +kernel

private theorem ok_root_2_11_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix1518 = some suffix1551 := by decide +kernel

private theorem ok_root_2_11_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix1551 = some suffix1584 := by decide +kernel

private theorem ok_root_2_11_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix1584 = some suffix1617 := by decide +kernel

private theorem ok_root_2_11_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix1617 = some suffix1650 := by decide +kernel

private theorem ok_root_2_11_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix1650 = some suffix1683 := by decide +kernel

private theorem ok_root_2_11_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix1683 = some suffix1708 := by decide +kernel

private theorem ok_root_2_11_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix1708 = some suffix1733 := by decide +kernel

private theorem ok_root_2_11_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix1733 = some suffix1734 := by decide +kernel

private theorem ok_root_2_11_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix1734 = some suffix1759 := by decide +kernel

private theorem ok_root_2_11_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix1759 = some suffix1792 := by decide +kernel

private theorem ok_root_2_11_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix1792 = some suffix1825 := by decide +kernel

private theorem ok_root_2_11_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix1825 = some suffix1858 := by decide +kernel

private theorem ok_root_2_11_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix1858 = some suffix1891 := by decide +kernel

private theorem ok_root_2_11_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix1891 = some suffix1922 := by decide +kernel

private theorem ok_root_2_11_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix1922 = some suffix1955 := by decide +kernel

private theorem ok_root_2_11_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix1955 = some suffix1966 := by decide +kernel

private theorem ok_root_2_11_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix1966 = some suffix1997 := by decide +kernel

private theorem ok_root_2_11_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix1997 = some suffix2030 := by decide +kernel

private theorem ok_root_2_11_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix2030 = some suffix2063 := by decide +kernel

private theorem ok_root_2_11_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix2063 = some suffix2094 := by decide +kernel

private theorem ok_root_2_11_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix2094 = some suffix2127 := by decide +kernel

private theorem ok_root_2_11_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix2127 = some suffix2144 := by decide +kernel

private theorem ok_root_2_11_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix2144 = some suffix2167 := by decide +kernel

private theorem ok_root_2_11_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix2167 = some suffix2172 := by decide +kernel

private theorem ok_root_2_11_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix2172 = some suffix2193 := by decide +kernel

private theorem ok_root_2_11_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix2193 = some suffix2226 := by decide +kernel

private theorem ok_root_2_11_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix2226 = some suffix2259 := by decide +kernel

private theorem ok_root_2_11_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix2259 = some suffix2288 := by decide +kernel

private theorem ok_root_2_11_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix2288 = some suffix2321 := by decide +kernel

private theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.r suffix1422 = some suffix2321 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_11.r T5_6.r suffix1423 = some suffix2321
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1891)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_2_11_6_b7_b0
            · exact ok_root_2_11_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_2_11_6_b7_b2
            · exact ok_root_2_11_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_2_11_6_b7_b4
            · exact ok_root_2_11_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_2_11_6_b7_b6
            · exact ok_root_2_11_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_2_11_6_b7_b8
            · exact ok_root_2_11_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
            · exact ok_root_2_11_6_b7_b10
            · exact ok_root_2_11_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
            · exact ok_root_2_11_6_b7_b12
            · exact ok_root_2_11_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_2_11_6_b7_b14
            · exact ok_root_2_11_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_2_11_6_b7_b16
            · exact ok_root_2_11_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1966)
            · exact ok_root_2_11_6_b7_b18
            · exact ok_root_2_11_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_2_11_6_b7_b20
            · exact ok_root_2_11_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_2_11_6_b7_b22
            · exact ok_root_2_11_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
            · exact ok_root_2_11_6_b7_b24
            · exact ok_root_2_11_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
            · exact ok_root_2_11_6_b7_b26
            · exact ok_root_2_11_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_2_11_6_b7_b28
            · exact ok_root_2_11_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_2_11_6_b7_b30
            · exact ok_root_2_11_6_b7_b31

private theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_6.l suffix2321 = some suffix2322 := by decide +kernel

private theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_6.r suffix2322 = some suffix2323 := by decide +kernel

private theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_6.l suffix2323 = some suffix2323 := by decide +kernel

private theorem ok_root_2_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_6.r suffix2323 = some suffix2324 := by decide +kernel

private theorem ok_root_2_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_6.l suffix2324 = some suffix2327 := by decide +kernel

private theorem ok_root_2_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_6.r suffix2327 = some suffix2336 := by decide +kernel

private theorem ok_root_2_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_6.l suffix2336 = some suffix2341 := by decide +kernel

private theorem ok_root_2_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_6.r suffix2341 = some suffix2448 := by decide +kernel

private theorem ok_root_2_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_6.l suffix2448 = some suffix2449 := by decide +kernel

private theorem ok_root_2_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_6.r suffix2449 = some suffix2452 := by decide +kernel

private theorem ok_root_2_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_6.l suffix2452 = some suffix2452 := by decide +kernel

private theorem ok_root_2_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_6.r suffix2452 = some suffix2456 := by decide +kernel

private theorem ok_root_2_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_6.l suffix2456 = some suffix2460 := by decide +kernel

private theorem ok_root_2_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_6.r suffix2460 = some suffix2469 := by decide +kernel

private theorem ok_root_2_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_6.l suffix2469 = some suffix2475 := by decide +kernel

private theorem ok_root_2_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_6.r suffix2475 = some suffix2634 := by decide +kernel

private theorem ok_root_2_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_6.l suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_6.r suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_6.l suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_6.r suffix2634 = some suffix2634 := by decide +kernel

private theorem ok_root_2_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_6.l suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_2_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_6.r suffix2635 = some suffix2638 := by decide +kernel

private theorem ok_root_2_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_6.l suffix2638 = some suffix2639 := by decide +kernel

private theorem ok_root_2_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_6.r suffix2639 = some suffix2645 := by decide +kernel

private theorem ok_root_2_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_11.v).add T5_6.v) T1_3 T2_4 T3_2 T4_11 T5_6 suffix677 = some suffix2645 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_2 T4_11 T5_6 suffix678 = some suffix2645
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
            · exact ok_root_2_11_6_b0
            · exact ok_root_2_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_2_11_6_b2
            · exact ok_root_2_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_11_6_b4
            · exact ok_root_2_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_2_11_6_b6
            · exact ok_root_2_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2322)
            · exact ok_root_2_11_6_b8
            · exact ok_root_2_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
            · exact ok_root_2_11_6_b10
            · exact ok_root_2_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
            · exact ok_root_2_11_6_b12
            · exact ok_root_2_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_2_11_6_b14
            · exact ok_root_2_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_2_11_6_b16
            · exact ok_root_2_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
            · exact ok_root_2_11_6_b18
            · exact ok_root_2_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_11_6_b20
            · exact ok_root_2_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_2_11_6_b22
            · exact ok_root_2_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_11_6_b24
            · exact ok_root_2_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_11_6_b26
            · exact ok_root_2_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_2_11_6_b28
            · exact ok_root_2_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_2_11_6_b30
            · exact ok_root_2_11_6_b31

private theorem ok_root_2_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_7.l suffix2646 = some suffix2649 := by decide +kernel

private theorem ok_root_2_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_11.l T5_7.r suffix2649 = some suffix2649 := by decide +kernel

private theorem ok_root_2_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_7.l suffix2649 = some suffix2661 := by decide +kernel

private theorem ok_root_2_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.l T4_11.r T5_7.r suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_2_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_7.l suffix2662 = some suffix2674 := by decide +kernel

private theorem ok_root_2_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_11.l T5_7.r suffix2674 = some suffix2675 := by decide +kernel

private theorem ok_root_2_11_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix2676 = some suffix2709 := by decide +kernel

private theorem ok_root_2_11_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix2709 = some suffix2710 := by decide +kernel

private theorem ok_root_2_11_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix2710 = some suffix2743 := by decide +kernel

private theorem ok_root_2_11_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_2_11_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix2744 = some suffix2777 := by decide +kernel

private theorem ok_root_2_11_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix2777 = some suffix2778 := by decide +kernel

private theorem ok_root_2_11_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix2778 = some suffix2811 := by decide +kernel

private theorem ok_root_2_11_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix2811 = some suffix2844 := by decide +kernel

private theorem ok_root_2_11_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_2_11_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix2845 = some suffix2846 := by decide +kernel

private theorem ok_root_2_11_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix2846 = some suffix2847 := by decide +kernel

private theorem ok_root_2_11_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix2847 = some suffix2848 := by decide +kernel

private theorem ok_root_2_11_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix2848 = some suffix2849 := by decide +kernel

private theorem ok_root_2_11_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix2849 = some suffix2850 := by decide +kernel

private theorem ok_root_2_11_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix2850 = some suffix2883 := by decide +kernel

private theorem ok_root_2_11_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix2883 = some suffix2884 := by decide +kernel

private theorem ok_root_2_11_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.l suffix2884 = some suffix2885 := by decide +kernel

private theorem ok_root_2_11_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.l T5_7.l.r suffix2885 = some suffix2886 := by decide +kernel

private theorem ok_root_2_11_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.l suffix2886 = some suffix2917 := by decide +kernel

private theorem ok_root_2_11_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.l T4_11.r.r T5_7.l.r suffix2917 = some suffix2918 := by decide +kernel

private theorem ok_root_2_11_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.l suffix2918 = some suffix2950 := by decide +kernel

private theorem ok_root_2_11_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.l T5_7.l.r suffix2950 = some suffix2951 := by decide +kernel

private theorem ok_root_2_11_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.l suffix2951 = some suffix2984 := by decide +kernel

private theorem ok_root_2_11_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_2.r.r T4_11.r.r T5_7.l.r suffix2984 = some suffix2985 := by decide +kernel

private theorem ok_root_2_11_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.l suffix2985 = some suffix2986 := by decide +kernel

private theorem ok_root_2_11_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.l T5_7.l.r suffix2986 = some suffix2987 := by decide +kernel

private theorem ok_root_2_11_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.l suffix2987 = some suffix2988 := by decide +kernel

private theorem ok_root_2_11_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.l T4_11.r.r T5_7.l.r suffix2988 = some suffix2989 := by decide +kernel

private theorem ok_root_2_11_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.l suffix2989 = some suffix3014 := by decide +kernel

private theorem ok_root_2_11_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.l T5_7.l.r suffix3014 = some suffix3015 := by decide +kernel

private theorem ok_root_2_11_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.l suffix3015 = some suffix3048 := by decide +kernel

private theorem ok_root_2_11_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_2.r.r T4_11.r.r T5_7.l.r suffix3048 = some suffix3049 := by decide +kernel

private theorem ok_root_2_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_7.l suffix2675 = some suffix3049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_2.r T4_11.r T5_7.l suffix2676 = some suffix3049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
            · exact ok_root_2_11_7_b6_b0
            · exact ok_root_2_11_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_2_11_7_b6_b2
            · exact ok_root_2_11_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_2_11_7_b6_b4
            · exact ok_root_2_11_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
            · exact ok_root_2_11_7_b6_b6
            · exact ok_root_2_11_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_2_11_7_b6_b8
            · exact ok_root_2_11_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_2_11_7_b6_b10
            · exact ok_root_2_11_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_2_11_7_b6_b12
            · exact ok_root_2_11_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
            · exact ok_root_2_11_7_b6_b14
            · exact ok_root_2_11_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
            · exact ok_root_2_11_7_b6_b16
            · exact ok_root_2_11_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
            · exact ok_root_2_11_7_b6_b18
            · exact ok_root_2_11_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
            · exact ok_root_2_11_7_b6_b20
            · exact ok_root_2_11_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_2_11_7_b6_b22
            · exact ok_root_2_11_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2989)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2986)
            · exact ok_root_2_11_7_b6_b24
            · exact ok_root_2_11_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2988)
            · exact ok_root_2_11_7_b6_b26
            · exact ok_root_2_11_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_2_11_7_b6_b28
            · exact ok_root_2_11_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
            · exact ok_root_2_11_7_b6_b30
            · exact ok_root_2_11_7_b6_b31

private theorem ok_root_2_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_2.r T4_11.r T5_7.r suffix3049 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_7.l suffix3057 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_11.l T5_7.r suffix3057 = some suffix3057 := by decide +kernel

private theorem ok_root_2_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_7.l suffix3057 = some suffix3058 := by decide +kernel

private theorem ok_root_2_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.l T4_11.r T5_7.r suffix3058 = some suffix3058 := by decide +kernel

private theorem ok_root_2_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_7.l suffix3058 = some suffix3059 := by decide +kernel

private theorem ok_root_2_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_11.l T5_7.r suffix3059 = some suffix3059 := by decide +kernel

private theorem ok_root_2_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_7.l suffix3059 = some suffix3073 := by decide +kernel

private theorem ok_root_2_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_2.r T4_11.r T5_7.r suffix3073 = some suffix3074 := by decide +kernel

private theorem ok_root_2_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_7.l suffix3074 = some suffix3075 := by decide +kernel

private theorem ok_root_2_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_11.l T5_7.r suffix3075 = some suffix3075 := by decide +kernel

private theorem ok_root_2_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_7.l suffix3075 = some suffix3076 := by decide +kernel

private theorem ok_root_2_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.l T4_11.r T5_7.r suffix3076 = some suffix3076 := by decide +kernel

private theorem ok_root_2_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_7.l suffix3076 = some suffix3077 := by decide +kernel

private theorem ok_root_2_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_11.l T5_7.r suffix3077 = some suffix3077 := by decide +kernel

private theorem ok_root_2_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_7.l suffix3077 = some suffix3093 := by decide +kernel

private theorem ok_root_2_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_2.r T4_11.r T5_7.r suffix3093 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_7.l suffix3094 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_11.l T5_7.r suffix3094 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_7.l suffix3094 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.l T4_11.r T5_7.r suffix3094 = some suffix3094 := by decide +kernel

private theorem ok_root_2_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_7.l suffix3094 = some suffix3095 := by decide +kernel

private theorem ok_root_2_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_11.l T5_7.r suffix3095 = some suffix3095 := by decide +kernel

private theorem ok_root_2_11_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_7.l suffix3095 = some suffix3099 := by decide +kernel

private theorem ok_root_2_11_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_2.r T4_11.r T5_7.r suffix3099 = some suffix3100 := by decide +kernel

private theorem ok_root_2_11_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_2.v).add T4_11.v).add T5_7.v) T1_3 T2_4 T3_2 T4_11 T5_7 suffix2645 = some suffix3100 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_2 T4_11 T5_7 suffix2646 = some suffix3100
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3074)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
            · exact ok_root_2_11_7_b0
            · exact ok_root_2_11_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_2_11_7_b2
            · exact ok_root_2_11_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
            · exact ok_root_2_11_7_b4
            · exact ok_root_2_11_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
            · exact ok_root_2_11_7_b6
            · exact ok_root_2_11_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
            · exact ok_root_2_11_7_b8
            · exact ok_root_2_11_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
            · exact ok_root_2_11_7_b10
            · exact ok_root_2_11_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_2_11_7_b12
            · exact ok_root_2_11_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
            · exact ok_root_2_11_7_b14
            · exact ok_root_2_11_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
            · exact ok_root_2_11_7_b16
            · exact ok_root_2_11_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
            · exact ok_root_2_11_7_b18
            · exact ok_root_2_11_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3077)
            · exact ok_root_2_11_7_b20
            · exact ok_root_2_11_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_2_11_7_b22
            · exact ok_root_2_11_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
            · exact ok_root_2_11_7_b24
            · exact ok_root_2_11_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
            · exact ok_root_2_11_7_b26
            · exact ok_root_2_11_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_2_11_7_b28
            · exact ok_root_2_11_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
            · exact ok_root_2_11_7_b30
            · exact ok_root_2_11_7_b31

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix3100 = some suffix3101 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_2_11_10 : run_root_2_11 T5_10 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_2_11_11 : run_root_2_11 T5_11 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix668 = some suffix3101 := by
  have h12 : allH [] run_root_2_11 suffix3101 = some suffix3101 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

private theorem ok_root_2 : run_root T3_2 suffix73 = some suffix3101 := by
  have h12 : allH [] run_root_2 suffix3101 = some suffix3101 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add v.v) T1_3 T2_4 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_0.v).add v.v) T1_3 T2_4 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix3101 = some suffix3101 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix3101 = some suffix3102 := by decide +kernel

private theorem ok_root_3_0_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_0.l T5_6.l suffix3103 = some suffix3104 := by decide +kernel

private theorem ok_root_3_0_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l suffix3105 = some suffix3138 := by decide +kernel

private theorem ok_root_3_0_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r suffix3138 = some suffix3171 := by decide +kernel

private theorem ok_root_3_0_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l suffix3171 = some suffix3172 := by decide +kernel

private theorem ok_root_3_0_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r suffix3172 = some suffix3205 := by decide +kernel

private theorem ok_root_3_0_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l suffix3205 = some suffix3238 := by decide +kernel

private theorem ok_root_3_0_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r suffix3238 = some suffix3271 := by decide +kernel

private theorem ok_root_3_0_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l suffix3271 = some suffix3272 := by decide +kernel

private theorem ok_root_3_0_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r suffix3272 = some suffix3305 := by decide +kernel

private theorem ok_root_3_0_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l suffix3305 = some suffix3338 := by decide +kernel

private theorem ok_root_3_0_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r suffix3338 = some suffix3371 := by decide +kernel

private theorem ok_root_3_0_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_3_0_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r suffix3372 = some suffix3405 := by decide +kernel

private theorem ok_root_3_0_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l suffix3405 = some suffix3438 := by decide +kernel

private theorem ok_root_3_0_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix3438 = some suffix3471 := by decide +kernel

private theorem ok_root_3_0_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix3471 = some suffix3472 := by decide +kernel

private theorem ok_root_3_0_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix3472 = some suffix3505 := by decide +kernel

private theorem ok_root_3_0_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.l suffix3505 = some suffix3536 := by decide +kernel

private theorem ok_root_3_0_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.l T5_6.r.r suffix3536 = some suffix3569 := by decide +kernel

private theorem ok_root_3_0_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.l suffix3569 = some suffix3570 := by decide +kernel

private theorem ok_root_3_0_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.r T5_6.r.r suffix3570 = some suffix3571 := by decide +kernel

private theorem ok_root_3_0_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.l suffix3571 = some suffix3572 := by decide +kernel

private theorem ok_root_3_0_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.l T5_6.r.r suffix3572 = some suffix3605 := by decide +kernel

private theorem ok_root_3_0_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.l suffix3605 = some suffix3606 := by decide +kernel

private theorem ok_root_3_0_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.r T5_6.r.r suffix3606 = some suffix3638 := by decide +kernel

private theorem ok_root_3_0_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.l suffix3638 = some suffix3669 := by decide +kernel

private theorem ok_root_3_0_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.l T5_6.r.r suffix3669 = some suffix3702 := by decide +kernel

private theorem ok_root_3_0_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.l suffix3702 = some suffix3703 := by decide +kernel

private theorem ok_root_3_0_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.r T5_6.r.r suffix3703 = some suffix3736 := by decide +kernel

private theorem ok_root_3_0_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.l suffix3736 = some suffix3769 := by decide +kernel

private theorem ok_root_3_0_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix3769 = some suffix3802 := by decide +kernel

private theorem ok_root_3_0_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix3802 = some suffix3803 := by decide +kernel

private theorem ok_root_3_0_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix3803 = some suffix3836 := by decide +kernel

private theorem ok_root_3_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_0.l T5_6.r suffix3104 = some suffix3836 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_0.l T5_6.r suffix3105 = some suffix3836
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
            · exact ok_root_3_0_6_b1_b0
            · exact ok_root_3_0_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_3_0_6_b1_b2
            · exact ok_root_3_0_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
            · exact ok_root_3_0_6_b1_b4
            · exact ok_root_3_0_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_3_0_6_b1_b6
            · exact ok_root_3_0_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_3_0_6_b1_b8
            · exact ok_root_3_0_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_3_0_6_b1_b10
            · exact ok_root_3_0_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
            · exact ok_root_3_0_6_b1_b12
            · exact ok_root_3_0_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_3_0_6_b1_b14
            · exact ok_root_3_0_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_3_0_6_b1_b16
            · exact ok_root_3_0_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_3_0_6_b1_b18
            · exact ok_root_3_0_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
            · exact ok_root_3_0_6_b1_b20
            · exact ok_root_3_0_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_3_0_6_b1_b22
            · exact ok_root_3_0_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_3_0_6_b1_b24
            · exact ok_root_3_0_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_3_0_6_b1_b26
            · exact ok_root_3_0_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
            · exact ok_root_3_0_6_b1_b28
            · exact ok_root_3_0_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_3_0_6_b1_b30
            · exact ok_root_3_0_6_b1_b31

private theorem ok_root_3_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_6.l suffix3836 = some suffix3837 := by decide +kernel

private theorem ok_root_3_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_6.r suffix3837 = some suffix3905 := by decide +kernel

private theorem ok_root_3_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.l suffix3905 = some suffix3906 := by decide +kernel

private theorem ok_root_3_0_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.l suffix3907 = some suffix3908 := by decide +kernel

private theorem ok_root_3_0_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.r suffix3908 = some suffix3941 := by decide +kernel

private theorem ok_root_3_0_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.l suffix3941 = some suffix3942 := by decide +kernel

private theorem ok_root_3_0_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.r suffix3942 = some suffix3973 := by decide +kernel

private theorem ok_root_3_0_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.l suffix3973 = some suffix3974 := by decide +kernel

private theorem ok_root_3_0_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.r suffix3974 = some suffix3975 := by decide +kernel

private theorem ok_root_3_0_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.l suffix3975 = some suffix3975 := by decide +kernel

private theorem ok_root_3_0_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.r suffix3975 = some suffix3976 := by decide +kernel

private theorem ok_root_3_0_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.l suffix3976 = some suffix3977 := by decide +kernel

private theorem ok_root_3_0_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.r suffix3977 = some suffix4010 := by decide +kernel

private theorem ok_root_3_0_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.l suffix4010 = some suffix4011 := by decide +kernel

private theorem ok_root_3_0_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.r suffix4011 = some suffix4044 := by decide +kernel

private theorem ok_root_3_0_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.l suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_3_0_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.r suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_3_0_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.l suffix4046 = some suffix4047 := by decide +kernel

private theorem ok_root_3_0_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.r suffix4047 = some suffix4048 := by decide +kernel

private theorem ok_root_3_0_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.l suffix4048 = some suffix4049 := by decide +kernel

private theorem ok_root_3_0_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.r suffix4049 = some suffix4067 := by decide +kernel

private theorem ok_root_3_0_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.l suffix4067 = some suffix4068 := by decide +kernel

private theorem ok_root_3_0_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.r suffix4068 = some suffix4091 := by decide +kernel

private theorem ok_root_3_0_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.l suffix4091 = some suffix4091 := by decide +kernel

private theorem ok_root_3_0_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.r suffix4091 = some suffix4092 := by decide +kernel

private theorem ok_root_3_0_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.l suffix4092 = some suffix4092 := by decide +kernel

private theorem ok_root_3_0_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.r suffix4092 = some suffix4093 := by decide +kernel

private theorem ok_root_3_0_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.l suffix4093 = some suffix4094 := by decide +kernel

private theorem ok_root_3_0_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.r suffix4094 = some suffix4126 := by decide +kernel

private theorem ok_root_3_0_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.l suffix4126 = some suffix4127 := by decide +kernel

private theorem ok_root_3_0_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.r suffix4127 = some suffix4160 := by decide +kernel

private theorem ok_root_3_0_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.l suffix4160 = some suffix4161 := by decide +kernel

private theorem ok_root_3_0_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.r suffix4161 = some suffix4162 := by decide +kernel

private theorem ok_root_3_0_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.l suffix4162 = some suffix4163 := by decide +kernel

private theorem ok_root_3_0_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.r suffix4163 = some suffix4179 := by decide +kernel

private theorem ok_root_3_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.r suffix3906 = some suffix4179 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.r suffix3907 = some suffix4179
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_3_0_6_b5_b0
            · exact ok_root_3_0_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3942)
            · exact ok_root_3_0_6_b5_b2
            · exact ok_root_3_0_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3974)
            · exact ok_root_3_0_6_b5_b4
            · exact ok_root_3_0_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3975)
            · exact ok_root_3_0_6_b5_b6
            · exact ok_root_3_0_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
            · exact ok_root_3_0_6_b5_b8
            · exact ok_root_3_0_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_3_0_6_b5_b10
            · exact ok_root_3_0_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_3_0_6_b5_b12
            · exact ok_root_3_0_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_3_0_6_b5_b14
            · exact ok_root_3_0_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
            · exact ok_root_3_0_6_b5_b16
            · exact ok_root_3_0_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
            · exact ok_root_3_0_6_b5_b18
            · exact ok_root_3_0_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_3_0_6_b5_b20
            · exact ok_root_3_0_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
            · exact ok_root_3_0_6_b5_b22
            · exact ok_root_3_0_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4094)
            · exact ok_root_3_0_6_b5_b24
            · exact ok_root_3_0_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
            · exact ok_root_3_0_6_b5_b26
            · exact ok_root_3_0_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4161)
            · exact ok_root_3_0_6_b5_b28
            · exact ok_root_3_0_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_3_0_6_b5_b30
            · exact ok_root_3_0_6_b5_b31

private theorem ok_root_3_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_6.l suffix4179 = some suffix4179 := by decide +kernel

private theorem ok_root_3_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_6.r suffix4179 = some suffix4234 := by decide +kernel

private theorem ok_root_3_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.l T4_0.l T5_6.l suffix4234 = some suffix4235 := by decide +kernel

private theorem ok_root_3_0_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.l suffix4236 = some suffix4253 := by decide +kernel

private theorem ok_root_3_0_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.r suffix4253 = some suffix4285 := by decide +kernel

private theorem ok_root_3_0_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.l suffix4285 = some suffix4286 := by decide +kernel

private theorem ok_root_3_0_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.r suffix4286 = some suffix4287 := by decide +kernel

private theorem ok_root_3_0_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.l suffix4287 = some suffix4310 := by decide +kernel

private theorem ok_root_3_0_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.r suffix4310 = some suffix4343 := by decide +kernel

private theorem ok_root_3_0_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.l suffix4343 = some suffix4344 := by decide +kernel

private theorem ok_root_3_0_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.r suffix4344 = some suffix4376 := by decide +kernel

private theorem ok_root_3_0_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.l suffix4376 = some suffix4377 := by decide +kernel

private theorem ok_root_3_0_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.r suffix4377 = some suffix4378 := by decide +kernel

private theorem ok_root_3_0_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.l suffix4378 = some suffix4378 := by decide +kernel

private theorem ok_root_3_0_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.r suffix4378 = some suffix4379 := by decide +kernel

private theorem ok_root_3_0_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.l suffix4379 = some suffix4380 := by decide +kernel

private theorem ok_root_3_0_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.r suffix4380 = some suffix4381 := by decide +kernel

private theorem ok_root_3_0_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.l suffix4381 = some suffix4382 := by decide +kernel

private theorem ok_root_3_0_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.r suffix4382 = some suffix4383 := by decide +kernel

private theorem ok_root_3_0_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.l suffix4383 = some suffix4402 := by decide +kernel

private theorem ok_root_3_0_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.r suffix4402 = some suffix4435 := by decide +kernel

private theorem ok_root_3_0_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.l suffix4435 = some suffix4436 := by decide +kernel

private theorem ok_root_3_0_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.r suffix4436 = some suffix4437 := by decide +kernel

private theorem ok_root_3_0_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.l suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_3_0_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.r suffix4438 = some suffix4471 := by decide +kernel

private theorem ok_root_3_0_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.l suffix4471 = some suffix4472 := by decide +kernel

private theorem ok_root_3_0_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.r suffix4472 = some suffix4505 := by decide +kernel

private theorem ok_root_3_0_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.l suffix4505 = some suffix4506 := by decide +kernel

private theorem ok_root_3_0_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.r suffix4506 = some suffix4507 := by decide +kernel

private theorem ok_root_3_0_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.l suffix4507 = some suffix4507 := by decide +kernel

private theorem ok_root_3_0_6_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.r suffix4507 = some suffix4508 := by decide +kernel

private theorem ok_root_3_0_6_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.l suffix4508 = some suffix4509 := by decide +kernel

private theorem ok_root_3_0_6_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.r suffix4509 = some suffix4529 := by decide +kernel

private theorem ok_root_3_0_6_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.l suffix4529 = some suffix4530 := by decide +kernel

private theorem ok_root_3_0_6_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.r suffix4530 = some suffix4547 := by decide +kernel

private theorem ok_root_3_0_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.l T4_0.l T5_6.r suffix4235 = some suffix4547 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.r T3_3.l T4_0.l T5_6.r suffix4236 = some suffix4547
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4253)
            · exact ok_root_3_0_6_b9_b0
            · exact ok_root_3_0_6_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
            · exact ok_root_3_0_6_b9_b2
            · exact ok_root_3_0_6_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4310)
            · exact ok_root_3_0_6_b9_b4
            · exact ok_root_3_0_6_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
            · exact ok_root_3_0_6_b9_b6
            · exact ok_root_3_0_6_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4379)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_3_0_6_b9_b8
            · exact ok_root_3_0_6_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
            · exact ok_root_3_0_6_b9_b10
            · exact ok_root_3_0_6_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4380)
            · exact ok_root_3_0_6_b9_b12
            · exact ok_root_3_0_6_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4382)
            · exact ok_root_3_0_6_b9_b14
            · exact ok_root_3_0_6_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
            · exact ok_root_3_0_6_b9_b16
            · exact ok_root_3_0_6_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_3_0_6_b9_b18
            · exact ok_root_3_0_6_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
            · exact ok_root_3_0_6_b9_b20
            · exact ok_root_3_0_6_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4472)
            · exact ok_root_3_0_6_b9_b22
            · exact ok_root_3_0_6_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_3_0_6_b9_b24
            · exact ok_root_3_0_6_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
            · exact ok_root_3_0_6_b9_b26
            · exact ok_root_3_0_6_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
            · exact ok_root_3_0_6_b9_b28
            · exact ok_root_3_0_6_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4530)
            · exact ok_root_3_0_6_b9_b30
            · exact ok_root_3_0_6_b9_b31

private theorem ok_root_3_0_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.l T4_0.r T5_6.l suffix4547 = some suffix4547 := by decide +kernel

private theorem ok_root_3_0_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.l T4_0.r T5_6.r suffix4547 = some suffix4558 := by decide +kernel

private theorem ok_root_3_0_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.r T4_0.l T5_6.l suffix4558 = some suffix4559 := by decide +kernel

private theorem ok_root_3_0_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.r T4_0.l T5_6.r suffix4559 = some suffix4738 := by decide +kernel

private theorem ok_root_3_0_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.r T4_0.r T5_6.l suffix4738 = some suffix4739 := by decide +kernel

private theorem ok_root_3_0_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.r T4_0.r T5_6.r suffix4739 = some suffix4778 := by decide +kernel

private theorem ok_root_3_0_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_6.l suffix4778 = some suffix4779 := by decide +kernel

private theorem ok_root_3_0_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_6.r suffix4779 = some suffix4867 := by decide +kernel

private theorem ok_root_3_0_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_6.l suffix4867 = some suffix4867 := by decide +kernel

private theorem ok_root_3_0_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_6.r suffix4867 = some suffix4868 := by decide +kernel

private theorem ok_root_3_0_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_6.l suffix4868 = some suffix4869 := by decide +kernel

private theorem ok_root_3_0_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_6.r suffix4869 = some suffix4880 := by decide +kernel

private theorem ok_root_3_0_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_6.l suffix4880 = some suffix4880 := by decide +kernel

private theorem ok_root_3_0_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_6.r suffix4880 = some suffix4884 := by decide +kernel

private theorem ok_root_3_0_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_6.l suffix4884 = some suffix4885 := by decide +kernel

private theorem ok_root_3_0_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_6.r suffix4885 = some suffix4968 := by decide +kernel

private theorem ok_root_3_0_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_6.l suffix4968 = some suffix4968 := by decide +kernel

private theorem ok_root_3_0_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_6.r suffix4968 = some suffix4969 := by decide +kernel

private theorem ok_root_3_0_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_6.l suffix4969 = some suffix4970 := by decide +kernel

private theorem ok_root_3_0_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_6.r suffix4970 = some suffix5065 := by decide +kernel

private theorem ok_root_3_0_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_6.l suffix5065 = some suffix5066 := by decide +kernel

private theorem ok_root_3_0_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_6.r suffix5066 = some suffix5067 := by decide +kernel

private theorem ok_root_3_0_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_0.v).add T5_6.v) T1_3 T2_4 T3_3 T4_0 T5_6 suffix3102 = some suffix5067 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_3 T4_0 T5_6 suffix3103 = some suffix5067
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_3_0_6_b0
            · exact ok_root_3_0_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3837)
            · exact ok_root_3_0_6_b2
            · exact ok_root_3_0_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3906)
            · exact ok_root_3_0_6_b4
            · exact ok_root_3_0_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
            · exact ok_root_3_0_6_b6
            · exact ok_root_3_0_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_3_0_6_b8
            · exact ok_root_3_0_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4547)
            · exact ok_root_3_0_6_b10
            · exact ok_root_3_0_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
            · exact ok_root_3_0_6_b12
            · exact ok_root_3_0_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
            · exact ok_root_3_0_6_b14
            · exact ok_root_3_0_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_3_0_6_b16
            · exact ok_root_3_0_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4867)
            · exact ok_root_3_0_6_b18
            · exact ok_root_3_0_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
            · exact ok_root_3_0_6_b20
            · exact ok_root_3_0_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
            · exact ok_root_3_0_6_b22
            · exact ok_root_3_0_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_3_0_6_b24
            · exact ok_root_3_0_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4968)
            · exact ok_root_3_0_6_b26
            · exact ok_root_3_0_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4970)
            · exact ok_root_3_0_6_b28
            · exact ok_root_3_0_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
            · exact ok_root_3_0_6_b30
            · exact ok_root_3_0_6_b31

private theorem ok_root_3_0_7_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l suffix5069 = some suffix5102 := by decide +kernel

private theorem ok_root_3_0_7_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r suffix5102 = some suffix5135 := by decide +kernel

private theorem ok_root_3_0_7_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l suffix5135 = some suffix5168 := by decide +kernel

private theorem ok_root_3_0_7_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r suffix5168 = some suffix5201 := by decide +kernel

private theorem ok_root_3_0_7_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l suffix5201 = some suffix5234 := by decide +kernel

private theorem ok_root_3_0_7_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r suffix5234 = some suffix5267 := by decide +kernel

private theorem ok_root_3_0_7_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l suffix5267 = some suffix5300 := by decide +kernel

private theorem ok_root_3_0_7_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r suffix5300 = some suffix5333 := by decide +kernel

private theorem ok_root_3_0_7_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l suffix5333 = some suffix5366 := by decide +kernel

private theorem ok_root_3_0_7_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r suffix5366 = some suffix5399 := by decide +kernel

private theorem ok_root_3_0_7_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l suffix5399 = some suffix5432 := by decide +kernel

private theorem ok_root_3_0_7_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r suffix5432 = some suffix5465 := by decide +kernel

private theorem ok_root_3_0_7_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l suffix5465 = some suffix5498 := by decide +kernel

private theorem ok_root_3_0_7_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r suffix5498 = some suffix5531 := by decide +kernel

private theorem ok_root_3_0_7_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l suffix5531 = some suffix5564 := by decide +kernel

private theorem ok_root_3_0_7_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r suffix5564 = some suffix5597 := by decide +kernel

private theorem ok_root_3_0_7_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.l suffix5597 = some suffix5630 := by decide +kernel

private theorem ok_root_3_0_7_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.l T5_7.l.r suffix5630 = some suffix5631 := by decide +kernel

private theorem ok_root_3_0_7_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.l suffix5631 = some suffix5664 := by decide +kernel

private theorem ok_root_3_0_7_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.l.r T5_7.l.r suffix5664 = some suffix5665 := by decide +kernel

private theorem ok_root_3_0_7_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.l suffix5665 = some suffix5698 := by decide +kernel

private theorem ok_root_3_0_7_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.l T5_7.l.r suffix5698 = some suffix5699 := by decide +kernel

private theorem ok_root_3_0_7_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.l suffix5699 = some suffix5732 := by decide +kernel

private theorem ok_root_3_0_7_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.l.r T5_7.l.r suffix5732 = some suffix5733 := by decide +kernel

private theorem ok_root_3_0_7_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.l suffix5733 = some suffix5766 := by decide +kernel

private theorem ok_root_3_0_7_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.l T5_7.l.r suffix5766 = some suffix5767 := by decide +kernel

private theorem ok_root_3_0_7_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.l suffix5767 = some suffix5800 := by decide +kernel

private theorem ok_root_3_0_7_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.l.r T5_7.l.r suffix5800 = some suffix5801 := by decide +kernel

private theorem ok_root_3_0_7_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.l suffix5801 = some suffix5834 := by decide +kernel

private theorem ok_root_3_0_7_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.l T5_7.l.r suffix5834 = some suffix5867 := by decide +kernel

private theorem ok_root_3_0_7_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.l suffix5867 = some suffix5900 := by decide +kernel

private theorem ok_root_3_0_7_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_7.l.r suffix5900 = some suffix5933 := by decide +kernel

private theorem ok_root_3_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.l T4_0.l T5_7.l suffix5068 = some suffix5933 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_0.l T5_7.l suffix5069 = some suffix5933
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5597)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5333)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5102)
            · exact ok_root_3_0_7_b0_b0
            · exact ok_root_3_0_7_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5168)
            · exact ok_root_3_0_7_b0_b2
            · exact ok_root_3_0_7_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5234)
            · exact ok_root_3_0_7_b0_b4
            · exact ok_root_3_0_7_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
            · exact ok_root_3_0_7_b0_b6
            · exact ok_root_3_0_7_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_3_0_7_b0_b8
            · exact ok_root_3_0_7_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
            · exact ok_root_3_0_7_b0_b10
            · exact ok_root_3_0_7_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5498)
            · exact ok_root_3_0_7_b0_b12
            · exact ok_root_3_0_7_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5564)
            · exact ok_root_3_0_7_b0_b14
            · exact ok_root_3_0_7_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5733)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5630)
            · exact ok_root_3_0_7_b0_b16
            · exact ok_root_3_0_7_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5664)
            · exact ok_root_3_0_7_b0_b18
            · exact ok_root_3_0_7_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5698)
            · exact ok_root_3_0_7_b0_b20
            · exact ok_root_3_0_7_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5732)
            · exact ok_root_3_0_7_b0_b22
            · exact ok_root_3_0_7_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5766)
            · exact ok_root_3_0_7_b0_b24
            · exact ok_root_3_0_7_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5800)
            · exact ok_root_3_0_7_b0_b26
            · exact ok_root_3_0_7_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
            · exact ok_root_3_0_7_b0_b28
            · exact ok_root_3_0_7_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
            · exact ok_root_3_0_7_b0_b30
            · exact ok_root_3_0_7_b0_b31

private theorem ok_root_3_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.l T4_0.l T5_7.r suffix5933 = some suffix6029 := by decide +kernel

private theorem ok_root_3_0_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.l suffix6030 = some suffix6063 := by decide +kernel

private theorem ok_root_3_0_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.r suffix6063 = some suffix6096 := by decide +kernel

private theorem ok_root_3_0_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.l suffix6096 = some suffix6097 := by decide +kernel

private theorem ok_root_3_0_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.r suffix6097 = some suffix6098 := by decide +kernel

private theorem ok_root_3_0_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.l suffix6098 = some suffix6131 := by decide +kernel

private theorem ok_root_3_0_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.r suffix6131 = some suffix6164 := by decide +kernel

private theorem ok_root_3_0_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.l suffix6164 = some suffix6181 := by decide +kernel

private theorem ok_root_3_0_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.r suffix6181 = some suffix6207 := by decide +kernel

private theorem ok_root_3_0_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.l suffix6207 = some suffix6236 := by decide +kernel

private theorem ok_root_3_0_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.r suffix6236 = some suffix6266 := by decide +kernel

private theorem ok_root_3_0_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.l suffix6266 = some suffix6267 := by decide +kernel

private theorem ok_root_3_0_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.r suffix6267 = some suffix6268 := by decide +kernel

private theorem ok_root_3_0_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.l suffix6268 = some suffix6301 := by decide +kernel

private theorem ok_root_3_0_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.r suffix6301 = some suffix6334 := by decide +kernel

private theorem ok_root_3_0_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.l suffix6334 = some suffix6353 := by decide +kernel

private theorem ok_root_3_0_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.r suffix6353 = some suffix6380 := by decide +kernel

private theorem ok_root_3_0_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.l suffix6380 = some suffix6381 := by decide +kernel

private theorem ok_root_3_0_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.r.l T5_7.l.r suffix6381 = some suffix6382 := by decide +kernel

private theorem ok_root_3_0_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.l suffix6382 = some suffix6383 := by decide +kernel

private theorem ok_root_3_0_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_0.r.r T5_7.l.r suffix6383 = some suffix6384 := by decide +kernel

private theorem ok_root_3_0_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.l suffix6384 = some suffix6385 := by decide +kernel

private theorem ok_root_3_0_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.r.l T5_7.l.r suffix6385 = some suffix6386 := by decide +kernel

private theorem ok_root_3_0_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.l suffix6386 = some suffix6387 := by decide +kernel

private theorem ok_root_3_0_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_0.r.r T5_7.l.r suffix6387 = some suffix6388 := by decide +kernel

private theorem ok_root_3_0_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.l suffix6388 = some suffix6389 := by decide +kernel

private theorem ok_root_3_0_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.r.l T5_7.l.r suffix6389 = some suffix6390 := by decide +kernel

private theorem ok_root_3_0_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.l suffix6390 = some suffix6391 := by decide +kernel

private theorem ok_root_3_0_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_0.r.r T5_7.l.r suffix6391 = some suffix6392 := by decide +kernel

private theorem ok_root_3_0_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.l suffix6392 = some suffix6425 := by decide +kernel

private theorem ok_root_3_0_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.r.l T5_7.l.r suffix6425 = some suffix6458 := by decide +kernel

private theorem ok_root_3_0_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.l suffix6458 = some suffix6459 := by decide +kernel

private theorem ok_root_3_0_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.r.r T5_7.l.r suffix6459 = some suffix6460 := by decide +kernel

private theorem ok_root_3_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_7.l suffix6029 = some suffix6460 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_0.r T5_7.l suffix6030 = some suffix6460
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6380)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6098)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6063)
            · exact ok_root_3_0_7_b2_b0
            · exact ok_root_3_0_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6097)
            · exact ok_root_3_0_7_b2_b2
            · exact ok_root_3_0_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6131)
            · exact ok_root_3_0_7_b2_b4
            · exact ok_root_3_0_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
            · exact ok_root_3_0_7_b2_b6
            · exact ok_root_3_0_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
            · exact ok_root_3_0_7_b2_b8
            · exact ok_root_3_0_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
            · exact ok_root_3_0_7_b2_b10
            · exact ok_root_3_0_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6301)
            · exact ok_root_3_0_7_b2_b12
            · exact ok_root_3_0_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6353)
            · exact ok_root_3_0_7_b2_b14
            · exact ok_root_3_0_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6381)
            · exact ok_root_3_0_7_b2_b16
            · exact ok_root_3_0_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
            · exact ok_root_3_0_7_b2_b18
            · exact ok_root_3_0_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
            · exact ok_root_3_0_7_b2_b20
            · exact ok_root_3_0_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
            · exact ok_root_3_0_7_b2_b22
            · exact ok_root_3_0_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
            · exact ok_root_3_0_7_b2_b24
            · exact ok_root_3_0_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6391)
            · exact ok_root_3_0_7_b2_b26
            · exact ok_root_3_0_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
            · exact ok_root_3_0_7_b2_b28
            · exact ok_root_3_0_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6459)
            · exact ok_root_3_0_7_b2_b30
            · exact ok_root_3_0_7_b2_b31

private theorem ok_root_3_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_7.r suffix6460 = some suffix6617 := by decide +kernel

private theorem ok_root_3_0_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.l suffix6618 = some suffix6651 := by decide +kernel

private theorem ok_root_3_0_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.r suffix6651 = some suffix6677 := by decide +kernel

private theorem ok_root_3_0_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.l suffix6677 = some suffix6710 := by decide +kernel

private theorem ok_root_3_0_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.r suffix6710 = some suffix6743 := by decide +kernel

private theorem ok_root_3_0_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.l suffix6743 = some suffix6744 := by decide +kernel

private theorem ok_root_3_0_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.r suffix6744 = some suffix6745 := by decide +kernel

private theorem ok_root_3_0_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.l suffix6745 = some suffix6760 := by decide +kernel

private theorem ok_root_3_0_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.r suffix6760 = some suffix6773 := by decide +kernel

private theorem ok_root_3_0_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.l suffix6773 = some suffix6806 := by decide +kernel

private theorem ok_root_3_0_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.r suffix6806 = some suffix6836 := by decide +kernel

private theorem ok_root_3_0_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.l suffix6836 = some suffix6869 := by decide +kernel

private theorem ok_root_3_0_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.r suffix6869 = some suffix6902 := by decide +kernel

private theorem ok_root_3_0_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.l suffix6902 = some suffix6903 := by decide +kernel

private theorem ok_root_3_0_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.r suffix6903 = some suffix6904 := by decide +kernel

private theorem ok_root_3_0_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.l suffix6904 = some suffix6936 := by decide +kernel

private theorem ok_root_3_0_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.r suffix6936 = some suffix6963 := by decide +kernel

private theorem ok_root_3_0_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.l suffix6963 = some suffix6989 := by decide +kernel

private theorem ok_root_3_0_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_7.l.r suffix6989 = some suffix6990 := by decide +kernel

private theorem ok_root_3_0_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.l suffix6990 = some suffix7020 := by decide +kernel

private theorem ok_root_3_0_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_7.l.r suffix7020 = some suffix7021 := by decide +kernel

private theorem ok_root_3_0_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.l suffix7021 = some suffix7022 := by decide +kernel

private theorem ok_root_3_0_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_7.l.r suffix7022 = some suffix7023 := by decide +kernel

private theorem ok_root_3_0_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.l suffix7023 = some suffix7024 := by decide +kernel

private theorem ok_root_3_0_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_7.l.r suffix7024 = some suffix7025 := by decide +kernel

private theorem ok_root_3_0_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.l suffix7025 = some suffix7058 := by decide +kernel

private theorem ok_root_3_0_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_7.l.r suffix7058 = some suffix7059 := by decide +kernel

private theorem ok_root_3_0_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.l suffix7059 = some suffix7092 := by decide +kernel

private theorem ok_root_3_0_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_7.l.r suffix7092 = some suffix7125 := by decide +kernel

private theorem ok_root_3_0_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.l suffix7125 = some suffix7126 := by decide +kernel

private theorem ok_root_3_0_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_7.l.r suffix7126 = some suffix7127 := by decide +kernel

private theorem ok_root_3_0_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.l suffix7127 = some suffix7154 := by decide +kernel

private theorem ok_root_3_0_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_7.l.r suffix7154 = some suffix7176 := by decide +kernel

private theorem ok_root_3_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_7.l suffix6617 = some suffix7176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.r T4_0.l T5_7.l suffix6618 = some suffix7176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6963)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6773)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6651)
            · exact ok_root_3_0_7_b4_b0
            · exact ok_root_3_0_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6710)
            · exact ok_root_3_0_7_b4_b2
            · exact ok_root_3_0_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6744)
            · exact ok_root_3_0_7_b4_b4
            · exact ok_root_3_0_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6760)
            · exact ok_root_3_0_7_b4_b6
            · exact ok_root_3_0_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
            · exact ok_root_3_0_7_b4_b8
            · exact ok_root_3_0_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6869)
            · exact ok_root_3_0_7_b4_b10
            · exact ok_root_3_0_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
            · exact ok_root_3_0_7_b4_b12
            · exact ok_root_3_0_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6936)
            · exact ok_root_3_0_7_b4_b14
            · exact ok_root_3_0_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6989)
            · exact ok_root_3_0_7_b4_b16
            · exact ok_root_3_0_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7020)
            · exact ok_root_3_0_7_b4_b18
            · exact ok_root_3_0_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
            · exact ok_root_3_0_7_b4_b20
            · exact ok_root_3_0_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7024)
            · exact ok_root_3_0_7_b4_b22
            · exact ok_root_3_0_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7125)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
            · exact ok_root_3_0_7_b4_b24
            · exact ok_root_3_0_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7092)
            · exact ok_root_3_0_7_b4_b26
            · exact ok_root_3_0_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7126)
            · exact ok_root_3_0_7_b4_b28
            · exact ok_root_3_0_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7154)
            · exact ok_root_3_0_7_b4_b30
            · exact ok_root_3_0_7_b4_b31

private theorem ok_root_3_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_7.r suffix7176 = some suffix7193 := by decide +kernel

private theorem ok_root_3_0_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.l suffix7194 = some suffix7227 := by decide +kernel

private theorem ok_root_3_0_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.r suffix7227 = some suffix7260 := by decide +kernel

private theorem ok_root_3_0_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.l suffix7260 = some suffix7272 := by decide +kernel

private theorem ok_root_3_0_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.r suffix7272 = some suffix7292 := by decide +kernel

private theorem ok_root_3_0_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.l suffix7292 = some suffix7303 := by decide +kernel

private theorem ok_root_3_0_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.r suffix7303 = some suffix7325 := by decide +kernel

private theorem ok_root_3_0_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.l suffix7325 = some suffix7326 := by decide +kernel

private theorem ok_root_3_0_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.r suffix7326 = some suffix7332 := by decide +kernel

private theorem ok_root_3_0_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.l suffix7332 = some suffix7365 := by decide +kernel

private theorem ok_root_3_0_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.r suffix7365 = some suffix7398 := by decide +kernel

private theorem ok_root_3_0_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.l suffix7398 = some suffix7423 := by decide +kernel

private theorem ok_root_3_0_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.r suffix7423 = some suffix7456 := by decide +kernel

private theorem ok_root_3_0_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.l suffix7456 = some suffix7487 := by decide +kernel

private theorem ok_root_3_0_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.r suffix7487 = some suffix7520 := by decide +kernel

private theorem ok_root_3_0_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.l suffix7520 = some suffix7530 := by decide +kernel

private theorem ok_root_3_0_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.r suffix7530 = some suffix7558 := by decide +kernel

private theorem ok_root_3_0_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.l suffix7558 = some suffix7559 := by decide +kernel

private theorem ok_root_3_0_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.r.l T5_7.l.r suffix7559 = some suffix7560 := by decide +kernel

private theorem ok_root_3_0_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.l suffix7560 = some suffix7561 := by decide +kernel

private theorem ok_root_3_0_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.r.r T5_7.l.r suffix7561 = some suffix7562 := by decide +kernel

private theorem ok_root_3_0_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.l suffix7562 = some suffix7563 := by decide +kernel

private theorem ok_root_3_0_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.r.l T5_7.l.r suffix7563 = some suffix7564 := by decide +kernel

private theorem ok_root_3_0_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.l suffix7564 = some suffix7565 := by decide +kernel

private theorem ok_root_3_0_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.r.r T5_7.l.r suffix7565 = some suffix7566 := by decide +kernel

private theorem ok_root_3_0_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.l suffix7566 = some suffix7599 := by decide +kernel

private theorem ok_root_3_0_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.r.l T5_7.l.r suffix7599 = some suffix7632 := by decide +kernel

private theorem ok_root_3_0_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.l suffix7632 = some suffix7633 := by decide +kernel

private theorem ok_root_3_0_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.r.r T5_7.l.r suffix7633 = some suffix7634 := by decide +kernel

private theorem ok_root_3_0_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.l suffix7634 = some suffix7660 := by decide +kernel

private theorem ok_root_3_0_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.r.l T5_7.l.r suffix7660 = some suffix7690 := by decide +kernel

private theorem ok_root_3_0_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.l suffix7690 = some suffix7691 := by decide +kernel

private theorem ok_root_3_0_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.r.r T5_7.l.r suffix7691 = some suffix7709 := by decide +kernel

private theorem ok_root_3_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_7.l suffix7193 = some suffix7709 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.r T4_0.r T5_7.l suffix7194 = some suffix7709
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7227)
            · exact ok_root_3_0_7_b6_b0
            · exact ok_root_3_0_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
            · exact ok_root_3_0_7_b6_b2
            · exact ok_root_3_0_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7303)
            · exact ok_root_3_0_7_b6_b4
            · exact ok_root_3_0_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
            · exact ok_root_3_0_7_b6_b6
            · exact ok_root_3_0_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7365)
            · exact ok_root_3_0_7_b6_b8
            · exact ok_root_3_0_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7423)
            · exact ok_root_3_0_7_b6_b10
            · exact ok_root_3_0_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7487)
            · exact ok_root_3_0_7_b6_b12
            · exact ok_root_3_0_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7530)
            · exact ok_root_3_0_7_b6_b14
            · exact ok_root_3_0_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_3_0_7_b6_b16
            · exact ok_root_3_0_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_3_0_7_b6_b18
            · exact ok_root_3_0_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_3_0_7_b6_b20
            · exact ok_root_3_0_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_3_0_7_b6_b22
            · exact ok_root_3_0_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7599)
            · exact ok_root_3_0_7_b6_b24
            · exact ok_root_3_0_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
            · exact ok_root_3_0_7_b6_b26
            · exact ok_root_3_0_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7660)
            · exact ok_root_3_0_7_b6_b28
            · exact ok_root_3_0_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_3_0_7_b6_b30
            · exact ok_root_3_0_7_b6_b31

private theorem ok_root_3_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_7.r suffix7709 = some suffix7902 := by decide +kernel

private theorem ok_root_3_0_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_7.l.l suffix7903 = some suffix7936 := by decide +kernel

private theorem ok_root_3_0_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_7.l.r suffix7936 = some suffix7937 := by decide +kernel

private theorem ok_root_3_0_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_7.l.l suffix7937 = some suffix7966 := by decide +kernel

private theorem ok_root_3_0_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_7.l.r suffix7966 = some suffix7967 := by decide +kernel

private theorem ok_root_3_0_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_7.l.l suffix7967 = some suffix8000 := by decide +kernel

private theorem ok_root_3_0_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_7.l.r suffix8000 = some suffix8001 := by decide +kernel

private theorem ok_root_3_0_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_7.l.l suffix8001 = some suffix8034 := by decide +kernel

private theorem ok_root_3_0_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_7.l.r suffix8034 = some suffix8067 := by decide +kernel

private theorem ok_root_3_0_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_7.l.l suffix8067 = some suffix8068 := by decide +kernel

private theorem ok_root_3_0_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_7.l.r suffix8068 = some suffix8069 := by decide +kernel

private theorem ok_root_3_0_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_7.l.l suffix8069 = some suffix8070 := by decide +kernel

private theorem ok_root_3_0_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_7.l.r suffix8070 = some suffix8071 := by decide +kernel

private theorem ok_root_3_0_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_7.l.l suffix8071 = some suffix8072 := by decide +kernel

private theorem ok_root_3_0_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_7.l.r suffix8072 = some suffix8073 := by decide +kernel

private theorem ok_root_3_0_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_7.l.l suffix8073 = some suffix8092 := by decide +kernel

private theorem ok_root_3_0_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_7.l.r suffix8092 = some suffix8093 := by decide +kernel

private theorem ok_root_3_0_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_7.l.l suffix8093 = some suffix8126 := by decide +kernel

private theorem ok_root_3_0_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_7.l.r suffix8126 = some suffix8127 := by decide +kernel

private theorem ok_root_3_0_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_7.l.l suffix8127 = some suffix8157 := by decide +kernel

private theorem ok_root_3_0_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_7.l.r suffix8157 = some suffix8158 := by decide +kernel

private theorem ok_root_3_0_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_7.l.l suffix8158 = some suffix8191 := by decide +kernel

private theorem ok_root_3_0_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_7.l.r suffix8191 = some suffix8192 := by decide +kernel

private theorem ok_root_3_0_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_7.l.l suffix8192 = some suffix8225 := by decide +kernel

private theorem ok_root_3_0_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_7.l.r suffix8225 = some suffix8258 := by decide +kernel

private theorem ok_root_3_0_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_7.l.l suffix8258 = some suffix8259 := by decide +kernel

private theorem ok_root_3_0_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_7.l.r suffix8259 = some suffix8260 := by decide +kernel

private theorem ok_root_3_0_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.r T5_7.l.l suffix8260 = some suffix8261 := by decide +kernel

private theorem ok_root_3_0_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.r T5_7.l.r suffix8261 = some suffix8262 := by decide +kernel

private theorem ok_root_3_0_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.l T5_7.l.l suffix8262 = some suffix8288 := by decide +kernel

private theorem ok_root_3_0_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.l T5_7.l.r suffix8288 = some suffix8289 := by decide +kernel

private theorem ok_root_3_0_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.r T5_7.l.l suffix8289 = some suffix8316 := by decide +kernel

private theorem ok_root_3_0_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_0.l.r T5_7.l.r suffix8316 = some suffix8317 := by decide +kernel

private theorem ok_root_3_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.l T4_0.l T5_7.l suffix7902 = some suffix8317 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.r T3_3.l T4_0.l T5_7.l suffix7903 = some suffix8317
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8093)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_3_0_7_b8_b0
            · exact ok_root_3_0_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7966)
            · exact ok_root_3_0_7_b8_b2
            · exact ok_root_3_0_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
            · exact ok_root_3_0_7_b8_b4
            · exact ok_root_3_0_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8034)
            · exact ok_root_3_0_7_b8_b6
            · exact ok_root_3_0_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8068)
            · exact ok_root_3_0_7_b8_b8
            · exact ok_root_3_0_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8070)
            · exact ok_root_3_0_7_b8_b10
            · exact ok_root_3_0_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
            · exact ok_root_3_0_7_b8_b12
            · exact ok_root_3_0_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8092)
            · exact ok_root_3_0_7_b8_b14
            · exact ok_root_3_0_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8258)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8126)
            · exact ok_root_3_0_7_b8_b16
            · exact ok_root_3_0_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_3_0_7_b8_b18
            · exact ok_root_3_0_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8191)
            · exact ok_root_3_0_7_b8_b20
            · exact ok_root_3_0_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8225)
            · exact ok_root_3_0_7_b8_b22
            · exact ok_root_3_0_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_3_0_7_b8_b24
            · exact ok_root_3_0_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8261)
            · exact ok_root_3_0_7_b8_b26
            · exact ok_root_3_0_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8288)
            · exact ok_root_3_0_7_b8_b28
            · exact ok_root_3_0_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8316)
            · exact ok_root_3_0_7_b8_b30
            · exact ok_root_3_0_7_b8_b31

private theorem ok_root_3_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.l T4_0.l T5_7.r suffix8317 = some suffix8336 := by decide +kernel

private theorem ok_root_3_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.l T4_0.r T5_7.l suffix8336 = some suffix8441 := by decide +kernel

private theorem ok_root_3_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.l T4_0.r T5_7.r suffix8441 = some suffix8457 := by decide +kernel

private theorem ok_root_3_0_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.l.l T5_7.l.l suffix8458 = some suffix8491 := by decide +kernel

private theorem ok_root_3_0_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.l.l T5_7.l.r suffix8491 = some suffix8492 := by decide +kernel

private theorem ok_root_3_0_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.l.r T5_7.l.l suffix8492 = some suffix8525 := by decide +kernel

private theorem ok_root_3_0_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.l.r T5_7.l.r suffix8525 = some suffix8558 := by decide +kernel

private theorem ok_root_3_0_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.l.l T5_7.l.l suffix8558 = some suffix8559 := by decide +kernel

private theorem ok_root_3_0_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.l.l T5_7.l.r suffix8559 = some suffix8560 := by decide +kernel

private theorem ok_root_3_0_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.l.r T5_7.l.l suffix8560 = some suffix8591 := by decide +kernel

private theorem ok_root_3_0_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.l.r T5_7.l.r suffix8591 = some suffix8617 := by decide +kernel

private theorem ok_root_3_0_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.l.l T5_7.l.l suffix8617 = some suffix8618 := by decide +kernel

private theorem ok_root_3_0_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.l.l T5_7.l.r suffix8618 = some suffix8619 := by decide +kernel

private theorem ok_root_3_0_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.l.r T5_7.l.l suffix8619 = some suffix8644 := by decide +kernel

private theorem ok_root_3_0_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.l.r T5_7.l.r suffix8644 = some suffix8645 := by decide +kernel

private theorem ok_root_3_0_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.l.l T5_7.l.l suffix8645 = some suffix8646 := by decide +kernel

private theorem ok_root_3_0_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.l.l T5_7.l.r suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_3_0_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.l.r T5_7.l.l suffix8647 = some suffix8648 := by decide +kernel

private theorem ok_root_3_0_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.l.r T5_7.l.r suffix8648 = some suffix8649 := by decide +kernel

private theorem ok_root_3_0_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.l.l T5_7.l.l suffix8649 = some suffix8682 := by decide +kernel

private theorem ok_root_3_0_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.l.l T5_7.l.r suffix8682 = some suffix8683 := by decide +kernel

private theorem ok_root_3_0_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.l.r T5_7.l.l suffix8683 = some suffix8716 := by decide +kernel

private theorem ok_root_3_0_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.l.r T5_7.l.r suffix8716 = some suffix8749 := by decide +kernel

private theorem ok_root_3_0_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.l.l T5_7.l.l suffix8749 = some suffix8750 := by decide +kernel

private theorem ok_root_3_0_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.l.l T5_7.l.r suffix8750 = some suffix8751 := by decide +kernel

private theorem ok_root_3_0_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.l.r T5_7.l.l suffix8751 = some suffix8784 := by decide +kernel

private theorem ok_root_3_0_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.l.r T5_7.l.r suffix8784 = some suffix8814 := by decide +kernel

private theorem ok_root_3_0_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.l.l T5_7.l.l suffix8814 = some suffix8834 := by decide +kernel

private theorem ok_root_3_0_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.l.l T5_7.l.r suffix8834 = some suffix8835 := by decide +kernel

private theorem ok_root_3_0_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.l.r T5_7.l.l suffix8835 = some suffix8868 := by decide +kernel

private theorem ok_root_3_0_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.l.r T5_7.l.r suffix8868 = some suffix8869 := by decide +kernel

private theorem ok_root_3_0_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.l.l T5_7.l.l suffix8869 = some suffix8870 := by decide +kernel

private theorem ok_root_3_0_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.l.l T5_7.l.r suffix8870 = some suffix8871 := by decide +kernel

private theorem ok_root_3_0_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.l.r T5_7.l.l suffix8871 = some suffix8899 := by decide +kernel

private theorem ok_root_3_0_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.l.r T5_7.l.r suffix8899 = some suffix8917 := by decide +kernel

private theorem ok_root_3_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.r T4_0.l T5_7.l suffix8457 = some suffix8917 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.r T3_3.r T4_0.l T5_7.l suffix8458 = some suffix8917
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8649)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8617)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8491)
            · exact ok_root_3_0_7_b12_b0
            · exact ok_root_3_0_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
            · exact ok_root_3_0_7_b12_b2
            · exact ok_root_3_0_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
            · exact ok_root_3_0_7_b12_b4
            · exact ok_root_3_0_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
            · exact ok_root_3_0_7_b12_b6
            · exact ok_root_3_0_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8618)
            · exact ok_root_3_0_7_b12_b8
            · exact ok_root_3_0_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
            · exact ok_root_3_0_7_b12_b10
            · exact ok_root_3_0_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_3_0_7_b12_b12
            · exact ok_root_3_0_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
            · exact ok_root_3_0_7_b12_b14
            · exact ok_root_3_0_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
            · exact ok_root_3_0_7_b12_b16
            · exact ok_root_3_0_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8716)
            · exact ok_root_3_0_7_b12_b18
            · exact ok_root_3_0_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_3_0_7_b12_b20
            · exact ok_root_3_0_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8784)
            · exact ok_root_3_0_7_b12_b22
            · exact ok_root_3_0_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8834)
            · exact ok_root_3_0_7_b12_b24
            · exact ok_root_3_0_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8868)
            · exact ok_root_3_0_7_b12_b26
            · exact ok_root_3_0_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8870)
            · exact ok_root_3_0_7_b12_b28
            · exact ok_root_3_0_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8899)
            · exact ok_root_3_0_7_b12_b30
            · exact ok_root_3_0_7_b12_b31

private theorem ok_root_3_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.r T4_0.l T5_7.r suffix8917 = some suffix8934 := by decide +kernel

private theorem ok_root_3_0_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.r.l T5_7.l.l suffix8935 = some suffix8968 := by decide +kernel

private theorem ok_root_3_0_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.r.l T5_7.l.r suffix8968 = some suffix9001 := by decide +kernel

private theorem ok_root_3_0_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.r.r T5_7.l.l suffix9001 = some suffix9015 := by decide +kernel

private theorem ok_root_3_0_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.l T4_0.r.r T5_7.l.r suffix9015 = some suffix9041 := by decide +kernel

private theorem ok_root_3_0_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.r.l T5_7.l.l suffix9041 = some suffix9073 := by decide +kernel

private theorem ok_root_3_0_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.r.l T5_7.l.r suffix9073 = some suffix9106 := by decide +kernel

private theorem ok_root_3_0_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.r.r T5_7.l.l suffix9106 = some suffix9120 := by decide +kernel

private theorem ok_root_3_0_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.l T3_3.r.r T4_0.r.r T5_7.l.r suffix9120 = some suffix9152 := by decide +kernel

private theorem ok_root_3_0_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.r.l T5_7.l.l suffix9152 = some suffix9166 := by decide +kernel

private theorem ok_root_3_0_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.r.l T5_7.l.r suffix9166 = some suffix9167 := by decide +kernel

private theorem ok_root_3_0_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.r.r T5_7.l.l suffix9167 = some suffix9168 := by decide +kernel

private theorem ok_root_3_0_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.l T4_0.r.r T5_7.l.r suffix9168 = some suffix9169 := by decide +kernel

private theorem ok_root_3_0_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.r.l T5_7.l.l suffix9169 = some suffix9183 := by decide +kernel

private theorem ok_root_3_0_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.r.l T5_7.l.r suffix9183 = some suffix9184 := by decide +kernel

private theorem ok_root_3_0_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.r.r T5_7.l.l suffix9184 = some suffix9185 := by decide +kernel

private theorem ok_root_3_0_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.r.r T3_3.r.r T4_0.r.r T5_7.l.r suffix9185 = some suffix9186 := by decide +kernel

private theorem ok_root_3_0_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.r.l T5_7.l.l suffix9186 = some suffix9219 := by decide +kernel

private theorem ok_root_3_0_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.r.l T5_7.l.r suffix9219 = some suffix9252 := by decide +kernel

private theorem ok_root_3_0_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.r.r T5_7.l.l suffix9252 = some suffix9253 := by decide +kernel

private theorem ok_root_3_0_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.l T4_0.r.r T5_7.l.r suffix9253 = some suffix9283 := by decide +kernel

private theorem ok_root_3_0_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.r.l T5_7.l.l suffix9283 = some suffix9316 := by decide +kernel

private theorem ok_root_3_0_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.r.l T5_7.l.r suffix9316 = some suffix9349 := by decide +kernel

private theorem ok_root_3_0_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.r.r T5_7.l.l suffix9349 = some suffix9350 := by decide +kernel

private theorem ok_root_3_0_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.l T3_3.r.r T4_0.r.r T5_7.l.r suffix9350 = some suffix9383 := by decide +kernel

private theorem ok_root_3_0_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.r.l T5_7.l.l suffix9383 = some suffix9409 := by decide +kernel

private theorem ok_root_3_0_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.r.l T5_7.l.r suffix9409 = some suffix9439 := by decide +kernel

private theorem ok_root_3_0_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.r.r T5_7.l.l suffix9439 = some suffix9440 := by decide +kernel

private theorem ok_root_3_0_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.l T4_0.r.r T5_7.l.r suffix9440 = some suffix9441 := by decide +kernel

private theorem ok_root_3_0_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.r.l T5_7.l.l suffix9441 = some suffix9473 := by decide +kernel

private theorem ok_root_3_0_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.r.l T5_7.l.r suffix9473 = some suffix9506 := by decide +kernel

private theorem ok_root_3_0_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.r.r T5_7.l.l suffix9506 = some suffix9507 := by decide +kernel

private theorem ok_root_3_0_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.r.r T3_3.r.r T4_0.r.r T5_7.l.r suffix9507 = some suffix9531 := by decide +kernel

private theorem ok_root_3_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.r T4_0.r T5_7.l suffix8934 = some suffix9531 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.r T3_3.r T4_0.r T5_7.l suffix8935 = some suffix9531
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8968)
            · exact ok_root_3_0_7_b14_b0
            · exact ok_root_3_0_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9015)
            · exact ok_root_3_0_7_b14_b2
            · exact ok_root_3_0_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9073)
            · exact ok_root_3_0_7_b14_b4
            · exact ok_root_3_0_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9120)
            · exact ok_root_3_0_7_b14_b6
            · exact ok_root_3_0_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9166)
            · exact ok_root_3_0_7_b14_b8
            · exact ok_root_3_0_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
            · exact ok_root_3_0_7_b14_b10
            · exact ok_root_3_0_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
            · exact ok_root_3_0_7_b14_b12
            · exact ok_root_3_0_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
            · exact ok_root_3_0_7_b14_b14
            · exact ok_root_3_0_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9383)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9219)
            · exact ok_root_3_0_7_b14_b16
            · exact ok_root_3_0_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
            · exact ok_root_3_0_7_b14_b18
            · exact ok_root_3_0_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9316)
            · exact ok_root_3_0_7_b14_b20
            · exact ok_root_3_0_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
            · exact ok_root_3_0_7_b14_b22
            · exact ok_root_3_0_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9409)
            · exact ok_root_3_0_7_b14_b24
            · exact ok_root_3_0_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
            · exact ok_root_3_0_7_b14_b26
            · exact ok_root_3_0_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9473)
            · exact ok_root_3_0_7_b14_b28
            · exact ok_root_3_0_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9507)
            · exact ok_root_3_0_7_b14_b30
            · exact ok_root_3_0_7_b14_b31

private theorem ok_root_3_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.r T4_0.r T5_7.r suffix9531 = some suffix9591 := by decide +kernel

private theorem ok_root_3_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_7.l suffix9591 = some suffix9687 := by decide +kernel

private theorem ok_root_3_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_0.l T5_7.r suffix9687 = some suffix9688 := by decide +kernel

private theorem ok_root_3_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_7.l suffix9688 = some suffix9707 := by decide +kernel

private theorem ok_root_3_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_0.r T5_7.r suffix9707 = some suffix9708 := by decide +kernel

private theorem ok_root_3_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_7.l suffix9708 = some suffix9725 := by decide +kernel

private theorem ok_root_3_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_0.l T5_7.r suffix9725 = some suffix9726 := by decide +kernel

private theorem ok_root_3_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_7.l suffix9726 = some suffix9743 := by decide +kernel

private theorem ok_root_3_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_0.r T5_7.r suffix9743 = some suffix9744 := by decide +kernel

private theorem ok_root_3_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_7.l suffix9744 = some suffix9866 := by decide +kernel

private theorem ok_root_3_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_0.l T5_7.r suffix9866 = some suffix9867 := by decide +kernel

private theorem ok_root_3_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_7.l suffix9867 = some suffix9883 := by decide +kernel

private theorem ok_root_3_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_0.r T5_7.r suffix9883 = some suffix9884 := by decide +kernel

private theorem ok_root_3_0_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_7.l suffix9884 = some suffix10020 := by decide +kernel

private theorem ok_root_3_0_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_0.l T5_7.r suffix10020 = some suffix10021 := by decide +kernel

private theorem ok_root_3_0_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_7.l suffix10021 = some suffix10054 := by decide +kernel

private theorem ok_root_3_0_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_0.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_0.r T5_7.r suffix10054 = some suffix10055 := by decide +kernel

private theorem ok_root_3_0_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_0.v).add T5_7.v) T1_3 T2_4 T3_3 T4_0 T5_7 suffix5067 = some suffix10055 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_3 T4_0 T5_7 suffix5068 = some suffix10055
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5933)
            · exact ok_root_3_0_7_b0
            · exact ok_root_3_0_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
            · exact ok_root_3_0_7_b2
            · exact ok_root_3_0_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
            · exact ok_root_3_0_7_b4
            · exact ok_root_3_0_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_3_0_7_b6
            · exact ok_root_3_0_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_3_0_7_b8
            · exact ok_root_3_0_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8441)
            · exact ok_root_3_0_7_b10
            · exact ok_root_3_0_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
            · exact ok_root_3_0_7_b12
            · exact ok_root_3_0_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_3_0_7_b14
            · exact ok_root_3_0_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9687)
            · exact ok_root_3_0_7_b16
            · exact ok_root_3_0_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9707)
            · exact ok_root_3_0_7_b18
            · exact ok_root_3_0_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
            · exact ok_root_3_0_7_b20
            · exact ok_root_3_0_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
            · exact ok_root_3_0_7_b22
            · exact ok_root_3_0_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
            · exact ok_root_3_0_7_b24
            · exact ok_root_3_0_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
            · exact ok_root_3_0_7_b26
            · exact ok_root_3_0_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
            · exact ok_root_3_0_7_b28
            · exact ok_root_3_0_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10054)
            · exact ok_root_3_0_7_b30
            · exact ok_root_3_0_7_b31

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix10055 = some suffix10068 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix10068 = some suffix10068 := by decide +kernel

private theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix10068 = some suffix10068 := by decide +kernel

private theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix10068 = some suffix10068 := by decide +kernel

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3101 = some suffix10068 := by
  have h12 : allH [] run_root_3_0 suffix10068 = some suffix10068 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

private theorem ok_root_3_1 : run_root_3 T4_1 suffix10068 = some suffix10155 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix10155 = some suffix10157 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix10157 = some suffix10157 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix10157 = some suffix10157 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix10157 = some suffix10159 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix10159 = some suffix10159 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix10159 = some suffix10159 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix10159 = some suffix10159 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix10159 = some suffix10159 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix10159 = some suffix10163 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_4 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix10163 = some suffix10163 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix10163 = some suffix10163 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix10163 = some suffix10163 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix10163 = some suffix10164 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix10164 = some suffix10165 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix10165 = some suffix10169 := by decide +kernel

private theorem ok_root_3_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_6.l suffix10170 = some suffix10181 := by decide +kernel

private theorem ok_root_3_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_6.r suffix10181 = some suffix10199 := by decide +kernel

private theorem ok_root_3_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.l suffix10199 = some suffix10221 := by decide +kernel

private theorem ok_root_3_11_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l suffix10222 = some suffix10255 := by decide +kernel

private theorem ok_root_3_11_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r suffix10255 = some suffix10288 := by decide +kernel

private theorem ok_root_3_11_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l suffix10288 = some suffix10321 := by decide +kernel

private theorem ok_root_3_11_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r suffix10321 = some suffix10354 := by decide +kernel

private theorem ok_root_3_11_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l suffix10354 = some suffix10355 := by decide +kernel

private theorem ok_root_3_11_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r suffix10355 = some suffix10356 := by decide +kernel

private theorem ok_root_3_11_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l suffix10356 = some suffix10389 := by decide +kernel

private theorem ok_root_3_11_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r suffix10389 = some suffix10422 := by decide +kernel

private theorem ok_root_3_11_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l suffix10422 = some suffix10455 := by decide +kernel

private theorem ok_root_3_11_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r suffix10455 = some suffix10488 := by decide +kernel

private theorem ok_root_3_11_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l suffix10488 = some suffix10521 := by decide +kernel

private theorem ok_root_3_11_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r suffix10521 = some suffix10554 := by decide +kernel

private theorem ok_root_3_11_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l suffix10554 = some suffix10555 := by decide +kernel

private theorem ok_root_3_11_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r suffix10555 = some suffix10556 := by decide +kernel

private theorem ok_root_3_11_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l suffix10556 = some suffix10589 := by decide +kernel

private theorem ok_root_3_11_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r suffix10589 = some suffix10622 := by decide +kernel

private theorem ok_root_3_11_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.l suffix10622 = some suffix10654 := by decide +kernel

private theorem ok_root_3_11_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_6.r.r suffix10654 = some suffix10687 := by decide +kernel

private theorem ok_root_3_11_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.l suffix10687 = some suffix10720 := by decide +kernel

private theorem ok_root_3_11_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_6.r.r suffix10720 = some suffix10753 := by decide +kernel

private theorem ok_root_3_11_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.l suffix10753 = some suffix10754 := by decide +kernel

private theorem ok_root_3_11_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_6.r.r suffix10754 = some suffix10755 := by decide +kernel

private theorem ok_root_3_11_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.l suffix10755 = some suffix10776 := by decide +kernel

private theorem ok_root_3_11_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_6.r.r suffix10776 = some suffix10807 := by decide +kernel

private theorem ok_root_3_11_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.l suffix10807 = some suffix10840 := by decide +kernel

private theorem ok_root_3_11_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_6.r.r suffix10840 = some suffix10873 := by decide +kernel

private theorem ok_root_3_11_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.l suffix10873 = some suffix10906 := by decide +kernel

private theorem ok_root_3_11_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_6.r.r suffix10906 = some suffix10939 := by decide +kernel

private theorem ok_root_3_11_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.l suffix10939 = some suffix10960 := by decide +kernel

private theorem ok_root_3_11_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_6.r.r suffix10960 = some suffix10983 := by decide +kernel

private theorem ok_root_3_11_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.l suffix10983 = some suffix11014 := by decide +kernel

private theorem ok_root_3_11_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_6.r.r suffix11014 = some suffix11047 := by decide +kernel

private theorem ok_root_3_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.r suffix10221 = some suffix11047 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_11.r T5_6.r suffix10222 = some suffix11047
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10622)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
            · exact ok_root_3_11_6_b3_b0
            · exact ok_root_3_11_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10321)
            · exact ok_root_3_11_6_b3_b2
            · exact ok_root_3_11_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
            · exact ok_root_3_11_6_b3_b4
            · exact ok_root_3_11_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
            · exact ok_root_3_11_6_b3_b6
            · exact ok_root_3_11_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
            · exact ok_root_3_11_6_b3_b8
            · exact ok_root_3_11_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10521)
            · exact ok_root_3_11_6_b3_b10
            · exact ok_root_3_11_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
            · exact ok_root_3_11_6_b3_b12
            · exact ok_root_3_11_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10589)
            · exact ok_root_3_11_6_b3_b14
            · exact ok_root_3_11_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10807)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10654)
            · exact ok_root_3_11_6_b3_b16
            · exact ok_root_3_11_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10720)
            · exact ok_root_3_11_6_b3_b18
            · exact ok_root_3_11_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
            · exact ok_root_3_11_6_b3_b20
            · exact ok_root_3_11_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10776)
            · exact ok_root_3_11_6_b3_b22
            · exact ok_root_3_11_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10840)
            · exact ok_root_3_11_6_b3_b24
            · exact ok_root_3_11_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10906)
            · exact ok_root_3_11_6_b3_b26
            · exact ok_root_3_11_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
            · exact ok_root_3_11_6_b3_b28
            · exact ok_root_3_11_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11014)
            · exact ok_root_3_11_6_b3_b30
            · exact ok_root_3_11_6_b3_b31

private theorem ok_root_3_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_11.l T5_6.l suffix11047 = some suffix11048 := by decide +kernel

private theorem ok_root_3_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_11.l T5_6.r suffix11048 = some suffix11049 := by decide +kernel

private theorem ok_root_3_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_11.r T5_6.l suffix11049 = some suffix11050 := by decide +kernel

private theorem ok_root_3_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_11.r T5_6.r suffix11050 = some suffix11119 := by decide +kernel

private theorem ok_root_3_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.l T4_11.l T5_6.l suffix11119 = some suffix11120 := by decide +kernel

private theorem ok_root_3_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.l T4_11.l T5_6.r suffix11120 = some suffix11126 := by decide +kernel

private theorem ok_root_3_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.l T4_11.r T5_6.l suffix11126 = some suffix11135 := by decide +kernel

private theorem ok_root_3_11_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix11136 = some suffix11150 := by decide +kernel

private theorem ok_root_3_11_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix11150 = some suffix11169 := by decide +kernel

private theorem ok_root_3_11_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix11169 = some suffix11192 := by decide +kernel

private theorem ok_root_3_11_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix11192 = some suffix11225 := by decide +kernel

private theorem ok_root_3_11_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix11225 = some suffix11226 := by decide +kernel

private theorem ok_root_3_11_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix11226 = some suffix11227 := by decide +kernel

private theorem ok_root_3_11_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix11227 = some suffix11249 := by decide +kernel

private theorem ok_root_3_11_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix11249 = some suffix11280 := by decide +kernel

private theorem ok_root_3_11_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix11280 = some suffix11280 := by decide +kernel

private theorem ok_root_3_11_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix11280 = some suffix11281 := by decide +kernel

private theorem ok_root_3_11_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix11281 = some suffix11282 := by decide +kernel

private theorem ok_root_3_11_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix11282 = some suffix11283 := by decide +kernel

private theorem ok_root_3_11_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix11283 = some suffix11283 := by decide +kernel

private theorem ok_root_3_11_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix11283 = some suffix11283 := by decide +kernel

private theorem ok_root_3_11_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix11283 = some suffix11284 := by decide +kernel

private theorem ok_root_3_11_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix11284 = some suffix11285 := by decide +kernel

private theorem ok_root_3_11_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix11285 = some suffix11304 := by decide +kernel

private theorem ok_root_3_11_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix11304 = some suffix11324 := by decide +kernel

private theorem ok_root_3_11_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix11324 = some suffix11351 := by decide +kernel

private theorem ok_root_3_11_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix11351 = some suffix11384 := by decide +kernel

private theorem ok_root_3_11_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix11384 = some suffix11385 := by decide +kernel

private theorem ok_root_3_11_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix11385 = some suffix11386 := by decide +kernel

private theorem ok_root_3_11_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix11386 = some suffix11416 := by decide +kernel

private theorem ok_root_3_11_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix11416 = some suffix11449 := by decide +kernel

private theorem ok_root_3_11_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix11449 = some suffix11450 := by decide +kernel

private theorem ok_root_3_11_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix11450 = some suffix11451 := by decide +kernel

private theorem ok_root_3_11_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix11451 = some suffix11452 := by decide +kernel

private theorem ok_root_3_11_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix11452 = some suffix11453 := by decide +kernel

private theorem ok_root_3_11_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix11453 = some suffix11454 := by decide +kernel

private theorem ok_root_3_11_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix11454 = some suffix11455 := by decide +kernel

private theorem ok_root_3_11_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix11455 = some suffix11456 := by decide +kernel

private theorem ok_root_3_11_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix11456 = some suffix11457 := by decide +kernel

private theorem ok_root_3_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.l T4_11.r T5_6.r suffix11135 = some suffix11457 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.r T3_3.l T4_11.r T5_6.r suffix11136 = some suffix11457
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11285)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
            · exact ok_root_3_11_6_b11_b0
            · exact ok_root_3_11_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11192)
            · exact ok_root_3_11_6_b11_b2
            · exact ok_root_3_11_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11226)
            · exact ok_root_3_11_6_b11_b4
            · exact ok_root_3_11_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11249)
            · exact ok_root_3_11_6_b11_b6
            · exact ok_root_3_11_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11280)
            · exact ok_root_3_11_6_b11_b8
            · exact ok_root_3_11_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
            · exact ok_root_3_11_6_b11_b10
            · exact ok_root_3_11_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11283)
            · exact ok_root_3_11_6_b11_b12
            · exact ok_root_3_11_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11284)
            · exact ok_root_3_11_6_b11_b14
            · exact ok_root_3_11_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11304)
            · exact ok_root_3_11_6_b11_b16
            · exact ok_root_3_11_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_3_11_6_b11_b18
            · exact ok_root_3_11_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11385)
            · exact ok_root_3_11_6_b11_b20
            · exact ok_root_3_11_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11416)
            · exact ok_root_3_11_6_b11_b22
            · exact ok_root_3_11_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_3_11_6_b11_b24
            · exact ok_root_3_11_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11452)
            · exact ok_root_3_11_6_b11_b26
            · exact ok_root_3_11_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11454)
            · exact ok_root_3_11_6_b11_b28
            · exact ok_root_3_11_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11456)
            · exact ok_root_3_11_6_b11_b30
            · exact ok_root_3_11_6_b11_b31

private theorem ok_root_3_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.r T4_11.l T5_6.l suffix11457 = some suffix11458 := by decide +kernel

private theorem ok_root_3_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.r T4_11.l T5_6.r suffix11458 = some suffix11459 := by decide +kernel

private theorem ok_root_3_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.r T4_11.r T5_6.l suffix11459 = some suffix11460 := by decide +kernel

private theorem ok_root_3_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_4.r T3_3.r T4_11.r T5_6.r suffix11460 = some suffix11501 := by decide +kernel

private theorem ok_root_3_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.l T4_11.l T5_6.l suffix11501 = some suffix11503 := by decide +kernel

private theorem ok_root_3_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.l T4_11.l T5_6.r suffix11503 = some suffix11508 := by decide +kernel

private theorem ok_root_3_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.l T4_11.r T5_6.l suffix11508 = some suffix11515 := by decide +kernel

private theorem ok_root_3_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.l T4_11.r T5_6.r suffix11515 = some suffix11724 := by decide +kernel

private theorem ok_root_3_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.r T4_11.l T5_6.l suffix11724 = some suffix11724 := by decide +kernel

private theorem ok_root_3_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.r T4_11.l T5_6.r suffix11724 = some suffix11724 := by decide +kernel

private theorem ok_root_3_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.l T3_3.r T4_11.r T5_6.l suffix11724 = some suffix11725 := by decide +kernel

private theorem ok_root_3_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.l T3_3.r T4_11.r T5_6.r suffix11725 = some suffix11730 := by decide +kernel

private theorem ok_root_3_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.l T4_11.l T5_6.l suffix11730 = some suffix11731 := by decide +kernel

private theorem ok_root_3_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.l T4_11.l T5_6.r suffix11731 = some suffix11732 := by decide +kernel

private theorem ok_root_3_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.l T4_11.r T5_6.l suffix11732 = some suffix11733 := by decide +kernel

private theorem ok_root_3_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.l T4_11.r T5_6.r suffix11733 = some suffix11839 := by decide +kernel

private theorem ok_root_3_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.r T4_11.l T5_6.l suffix11839 = some suffix11840 := by decide +kernel

private theorem ok_root_3_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.r T4_11.l T5_6.r suffix11840 = some suffix11841 := by decide +kernel

private theorem ok_root_3_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.r T2_4.r T3_3.r T4_11.r T5_6.l suffix11841 = some suffix11842 := by decide +kernel

private theorem ok_root_3_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.r T2_4.r T3_3.r T4_11.r T5_6.r suffix11842 = some suffix11853 := by decide +kernel

private theorem ok_root_3_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_11.v).add T5_6.v) T1_3 T2_4 T3_3 T4_11 T5_6 suffix10169 = some suffix11853 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_3 T4_11 T5_6 suffix10170 = some suffix11853
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
            · exact ok_root_3_11_6_b0
            · exact ok_root_3_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10221)
            · exact ok_root_3_11_6_b2
            · exact ok_root_3_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11048)
            · exact ok_root_3_11_6_b4
            · exact ok_root_3_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
            · exact ok_root_3_11_6_b6
            · exact ok_root_3_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11120)
            · exact ok_root_3_11_6_b8
            · exact ok_root_3_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11135)
            · exact ok_root_3_11_6_b10
            · exact ok_root_3_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11458)
            · exact ok_root_3_11_6_b12
            · exact ok_root_3_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11460)
            · exact ok_root_3_11_6_b14
            · exact ok_root_3_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11503)
            · exact ok_root_3_11_6_b16
            · exact ok_root_3_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11515)
            · exact ok_root_3_11_6_b18
            · exact ok_root_3_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11724)
            · exact ok_root_3_11_6_b20
            · exact ok_root_3_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11725)
            · exact ok_root_3_11_6_b22
            · exact ok_root_3_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11731)
            · exact ok_root_3_11_6_b24
            · exact ok_root_3_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11733)
            · exact ok_root_3_11_6_b26
            · exact ok_root_3_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11840)
            · exact ok_root_3_11_6_b28
            · exact ok_root_3_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11842)
            · exact ok_root_3_11_6_b30
            · exact ok_root_3_11_6_b31

private theorem ok_root_3_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_7.l suffix11854 = some suffix11855 := by decide +kernel

private theorem ok_root_3_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.l T4_11.l T5_7.r suffix11855 = some suffix11855 := by decide +kernel

private theorem ok_root_3_11_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_7.l.l suffix11856 = some suffix11888 := by decide +kernel

private theorem ok_root_3_11_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.l T5_7.l.r suffix11888 = some suffix11889 := by decide +kernel

private theorem ok_root_3_11_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_7.l.l suffix11889 = some suffix11922 := by decide +kernel

private theorem ok_root_3_11_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.l T4_11.r.r T5_7.l.r suffix11922 = some suffix11955 := by decide +kernel

private theorem ok_root_3_11_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_7.l.l suffix11955 = some suffix11956 := by decide +kernel

private theorem ok_root_3_11_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.l T5_7.l.r suffix11956 = some suffix11957 := by decide +kernel

private theorem ok_root_3_11_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_7.l.l suffix11957 = some suffix11990 := by decide +kernel

private theorem ok_root_3_11_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.l T3_3.l.r T4_11.r.r T5_7.l.r suffix11990 = some suffix11991 := by decide +kernel

private theorem ok_root_3_11_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_7.l.l suffix11991 = some suffix11992 := by decide +kernel

private theorem ok_root_3_11_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.l T5_7.l.r suffix11992 = some suffix11993 := by decide +kernel

private theorem ok_root_3_11_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_7.l.l suffix11993 = some suffix12026 := by decide +kernel

private theorem ok_root_3_11_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.l T4_11.r.r T5_7.l.r suffix12026 = some suffix12027 := by decide +kernel

private theorem ok_root_3_11_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_7.l.l suffix12027 = some suffix12028 := by decide +kernel

private theorem ok_root_3_11_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.l T5_7.l.r suffix12028 = some suffix12029 := by decide +kernel

private theorem ok_root_3_11_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_7.l.l suffix12029 = some suffix12062 := by decide +kernel

private theorem ok_root_3_11_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.l T2_4.l.r T3_3.l.r T4_11.r.r T5_7.l.r suffix12062 = some suffix12063 := by decide +kernel

private theorem ok_root_3_11_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_7.l.l suffix12063 = some suffix12064 := by decide +kernel

private theorem ok_root_3_11_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.l T5_7.l.r suffix12064 = some suffix12065 := by decide +kernel

private theorem ok_root_3_11_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_7.l.l suffix12065 = some suffix12098 := by decide +kernel

private theorem ok_root_3_11_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.l T4_11.r.r T5_7.l.r suffix12098 = some suffix12099 := by decide +kernel

private theorem ok_root_3_11_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_7.l.l suffix12099 = some suffix12100 := by decide +kernel

private theorem ok_root_3_11_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.l T5_7.l.r suffix12100 = some suffix12100 := by decide +kernel

private theorem ok_root_3_11_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_7.l.l suffix12100 = some suffix12131 := by decide +kernel

private theorem ok_root_3_11_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.l T3_3.l.r T4_11.r.r T5_7.l.r suffix12131 = some suffix12132 := by decide +kernel

private theorem ok_root_3_11_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_7.l.l suffix12132 = some suffix12133 := by decide +kernel

private theorem ok_root_3_11_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.l T5_7.l.r suffix12133 = some suffix12134 := by decide +kernel

private theorem ok_root_3_11_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_7.l.l suffix12134 = some suffix12167 := by decide +kernel

private theorem ok_root_3_11_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.l T4_11.r.r T5_7.l.r suffix12167 = some suffix12168 := by decide +kernel

private theorem ok_root_3_11_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_7.l.l suffix12168 = some suffix12169 := by decide +kernel

private theorem ok_root_3_11_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.l T5_7.l.r suffix12169 = some suffix12170 := by decide +kernel

private theorem ok_root_3_11_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_7.l.l suffix12170 = some suffix12203 := by decide +kernel

private theorem ok_root_3_11_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_11.r.r T5_7.l.r suffix12203 = some suffix12204 := by decide +kernel

private theorem ok_root_3_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_7.l suffix11855 = some suffix12204 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_11.r T5_7.l suffix11856 = some suffix12204
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11888)
            · exact ok_root_3_11_7_b2_b0
            · exact ok_root_3_11_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11922)
            · exact ok_root_3_11_7_b2_b2
            · exact ok_root_3_11_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11956)
            · exact ok_root_3_11_7_b2_b4
            · exact ok_root_3_11_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11990)
            · exact ok_root_3_11_7_b2_b6
            · exact ok_root_3_11_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11992)
            · exact ok_root_3_11_7_b2_b8
            · exact ok_root_3_11_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12026)
            · exact ok_root_3_11_7_b2_b10
            · exact ok_root_3_11_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12028)
            · exact ok_root_3_11_7_b2_b12
            · exact ok_root_3_11_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12062)
            · exact ok_root_3_11_7_b2_b14
            · exact ok_root_3_11_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
            · exact ok_root_3_11_7_b2_b16
            · exact ok_root_3_11_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12098)
            · exact ok_root_3_11_7_b2_b18
            · exact ok_root_3_11_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12100)
            · exact ok_root_3_11_7_b2_b20
            · exact ok_root_3_11_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12131)
            · exact ok_root_3_11_7_b2_b22
            · exact ok_root_3_11_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12133)
            · exact ok_root_3_11_7_b2_b24
            · exact ok_root_3_11_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12167)
            · exact ok_root_3_11_7_b2_b26
            · exact ok_root_3_11_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12169)
            · exact ok_root_3_11_7_b2_b28
            · exact ok_root_3_11_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12203)
            · exact ok_root_3_11_7_b2_b30
            · exact ok_root_3_11_7_b2_b31

private theorem ok_root_3_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.l T4_11.r T5_7.r suffix12204 = some suffix12213 := by decide +kernel

private theorem ok_root_3_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.r T4_11.l T5_7.l suffix12213 = some suffix12213 := by decide +kernel

private theorem ok_root_3_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.r T4_11.l T5_7.r suffix12213 = some suffix12213 := by decide +kernel

private theorem ok_root_3_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.l T3_3.r T4_11.r T5_7.l suffix12213 = some suffix12226 := by decide +kernel

private theorem ok_root_3_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.l T3_3.r T4_11.r T5_7.r suffix12226 = some suffix12227 := by decide +kernel

private theorem ok_root_3_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.l T4_11.l T5_7.l suffix12227 = some suffix12228 := by decide +kernel

private theorem ok_root_3_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.l T4_11.l T5_7.r suffix12228 = some suffix12228 := by decide +kernel

private theorem ok_root_3_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.l T4_11.r T5_7.l suffix12228 = some suffix12351 := by decide +kernel

private theorem ok_root_3_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.l T4_11.r T5_7.r suffix12351 = some suffix12352 := by decide +kernel

private theorem ok_root_3_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.r T4_11.l T5_7.l suffix12352 = some suffix12352 := by decide +kernel

private theorem ok_root_3_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.r T4_11.l T5_7.r suffix12352 = some suffix12352 := by decide +kernel

private theorem ok_root_3_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.l T2_4.r T3_3.r T4_11.r T5_7.l suffix12352 = some suffix12361 := by decide +kernel

private theorem ok_root_3_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.l T2_4.r T3_3.r T4_11.r T5_7.r suffix12361 = some suffix12362 := by decide +kernel

private theorem ok_root_3_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_11.l T5_7.l suffix12362 = some suffix12363 := by decide +kernel

private theorem ok_root_3_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_11.l T5_7.r suffix12363 = some suffix12363 := by decide +kernel

private theorem ok_root_3_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.l T4_11.r T5_7.l suffix12363 = some suffix12379 := by decide +kernel

private theorem ok_root_3_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.l T4_11.r T5_7.r suffix12379 = some suffix12380 := by decide +kernel

private theorem ok_root_3_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_11.l T5_7.l suffix12380 = some suffix12380 := by decide +kernel

private theorem ok_root_3_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_11.l T5_7.r suffix12380 = some suffix12380 := by decide +kernel

private theorem ok_root_3_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.l T3_3.r T4_11.r T5_7.l suffix12380 = some suffix12384 := by decide +kernel

private theorem ok_root_3_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.l T3_3.r T4_11.r T5_7.r suffix12384 = some suffix12384 := by decide +kernel

private theorem ok_root_3_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_11.l T5_7.l suffix12384 = some suffix12385 := by decide +kernel

private theorem ok_root_3_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_11.l T5_7.r suffix12385 = some suffix12385 := by decide +kernel

private theorem ok_root_3_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.l T4_11.r T5_7.l suffix12385 = some suffix12428 := by decide +kernel

private theorem ok_root_3_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.l T4_11.r T5_7.r suffix12428 = some suffix12429 := by decide +kernel

private theorem ok_root_3_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_11.l T5_7.l suffix12429 = some suffix12429 := by decide +kernel

private theorem ok_root_3_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_11.l T5_7.r suffix12429 = some suffix12429 := by decide +kernel

private theorem ok_root_3_11_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_3.r T2_4.r T3_3.r T4_11.r T5_7.l suffix12429 = some suffix12436 := by decide +kernel

private theorem ok_root_3_11_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_4.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_3.r T2_4.r T3_3.r T4_11.r T5_7.r suffix12436 = some suffix12437 := by decide +kernel

private theorem ok_root_3_11_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_3.v).add T4_11.v).add T5_7.v) T1_3 T2_4 T3_3 T4_11 T5_7 suffix11853 = some suffix12437 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_4 T3_3 T4_11 T5_7 suffix11854 = some suffix12437
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12362)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11855)
            · exact ok_root_3_11_7_b0
            · exact ok_root_3_11_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_3_11_7_b2
            · exact ok_root_3_11_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
            · exact ok_root_3_11_7_b4
            · exact ok_root_3_11_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12226)
            · exact ok_root_3_11_7_b6
            · exact ok_root_3_11_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12228)
            · exact ok_root_3_11_7_b8
            · exact ok_root_3_11_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
            · exact ok_root_3_11_7_b10
            · exact ok_root_3_11_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12352)
            · exact ok_root_3_11_7_b12
            · exact ok_root_3_11_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12361)
            · exact ok_root_3_11_7_b14
            · exact ok_root_3_11_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12384)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12380)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12363)
            · exact ok_root_3_11_7_b16
            · exact ok_root_3_11_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12379)
            · exact ok_root_3_11_7_b18
            · exact ok_root_3_11_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12380)
            · exact ok_root_3_11_7_b20
            · exact ok_root_3_11_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12384)
            · exact ok_root_3_11_7_b22
            · exact ok_root_3_11_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12385)
            · exact ok_root_3_11_7_b24
            · exact ok_root_3_11_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12428)
            · exact ok_root_3_11_7_b26
            · exact ok_root_3_11_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12429)
            · exact ok_root_3_11_7_b28
            · exact ok_root_3_11_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12436)
            · exact ok_root_3_11_7_b30
            · exact ok_root_3_11_7_b31

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix12437 = some suffix12438 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix12438 = some suffix12438 := by decide +kernel

private theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix12438 = some suffix12438 := by decide +kernel

private theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix12438 = some suffix12438 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix10163 = some suffix12438 := by
  have h12 : allH [] run_root_3_11 suffix12438 = some suffix12438 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

private theorem ok_root_3 : run_root T3_3 suffix3101 = some suffix12438 := by
  have h12 : allH [] run_root_3 suffix12438 = some suffix12438 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12438 = some suffix12647 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12647 = some suffix12653 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12653 = some suffix12667 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12667 = some suffix12692 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12692 = some suffix12704 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12704 = some suffix12709 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12709 = some suffix12715 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12715 = some suffix12726 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_4.v) T1_3 T2_4 L3 L4 L5 suffix0 = some suffix12726 := by
  have h12 : allH [] run_root suffix12726 = some suffix12726 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_4 L3 L4 L5 hs_3_4 = true := by
  rw [Replay03_04.original]
  exact Replay03_04.checked
#print axioms sub2_3_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
