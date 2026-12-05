import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_4.v).add v.v) T1_9 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix14 = some suffix39 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix39 = some suffix51 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix51 = some suffix56 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix56 = some suffix62 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix62 = some suffix73 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix73 = some suffix93 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix93 = some suffix146 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add v.v) T1_9 T2_4 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_4 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix146 = some suffix330 := by decide +kernel

private theorem ok_root_8_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_0.l T5_1.l suffix331 = some suffix332 := by decide +kernel

private theorem ok_root_8_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_0.l T5_1.r suffix332 = some suffix333 := by decide +kernel

private theorem ok_root_8_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_0.r T5_1.l suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_8_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_0.r T5_1.r suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_8_0_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix334 = some suffix366 := by decide +kernel

private theorem ok_root_8_0_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix366 = some suffix367 := by decide +kernel

private theorem ok_root_8_0_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix367 = some suffix368 := by decide +kernel

private theorem ok_root_8_0_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix368 = some suffix369 := by decide +kernel

private theorem ok_root_8_0_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix369 = some suffix402 := by decide +kernel

private theorem ok_root_8_0_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix402 = some suffix435 := by decide +kernel

private theorem ok_root_8_0_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix435 = some suffix468 := by decide +kernel

private theorem ok_root_8_0_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix468 = some suffix501 := by decide +kernel

private theorem ok_root_8_0_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix501 = some suffix502 := by decide +kernel

private theorem ok_root_8_0_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix502 = some suffix503 := by decide +kernel

private theorem ok_root_8_0_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix503 = some suffix504 := by decide +kernel

private theorem ok_root_8_0_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix504 = some suffix505 := by decide +kernel

private theorem ok_root_8_0_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix505 = some suffix538 := by decide +kernel

private theorem ok_root_8_0_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix538 = some suffix539 := by decide +kernel

private theorem ok_root_8_0_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix539 = some suffix540 := by decide +kernel

private theorem ok_root_8_0_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix540 = some suffix541 := by decide +kernel

private theorem ok_root_8_0_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix541 = some suffix542 := by decide +kernel

private theorem ok_root_8_0_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_8_0_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_8_0_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix544 = some suffix545 := by decide +kernel

private theorem ok_root_8_0_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix545 = some suffix578 := by decide +kernel

private theorem ok_root_8_0_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix578 = some suffix579 := by decide +kernel

private theorem ok_root_8_0_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix579 = some suffix580 := by decide +kernel

private theorem ok_root_8_0_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix580 = some suffix581 := by decide +kernel

private theorem ok_root_8_0_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix581 = some suffix582 := by decide +kernel

private theorem ok_root_8_0_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix582 = some suffix583 := by decide +kernel

private theorem ok_root_8_0_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix583 = some suffix584 := by decide +kernel

private theorem ok_root_8_0_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix584 = some suffix584 := by decide +kernel

private theorem ok_root_8_0_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix584 = some suffix617 := by decide +kernel

private theorem ok_root_8_0_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix617 = some suffix618 := by decide +kernel

private theorem ok_root_8_0_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix618 = some suffix619 := by decide +kernel

private theorem ok_root_8_0_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix619 = some suffix620 := by decide +kernel

private theorem ok_root_8_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.l suffix333 = some suffix620 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.l suffix334 = some suffix620
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
            · exact ok_root_8_0_1_b4_b0
            · exact ok_root_8_0_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_8_0_1_b4_b2
            · exact ok_root_8_0_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_0_1_b4_b4
            · exact ok_root_8_0_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_8_0_1_b4_b6
            · exact ok_root_8_0_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
            · exact ok_root_8_0_1_b4_b8
            · exact ok_root_8_0_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
            · exact ok_root_8_0_1_b4_b10
            · exact ok_root_8_0_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_8_0_1_b4_b12
            · exact ok_root_8_0_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_8_0_1_b4_b14
            · exact ok_root_8_0_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_8_0_1_b4_b16
            · exact ok_root_8_0_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_8_0_1_b4_b18
            · exact ok_root_8_0_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_8_0_1_b4_b20
            · exact ok_root_8_0_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
            · exact ok_root_8_0_1_b4_b22
            · exact ok_root_8_0_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_8_0_1_b4_b24
            · exact ok_root_8_0_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_8_0_1_b4_b26
            · exact ok_root_8_0_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_8_0_1_b4_b28
            · exact ok_root_8_0_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_8_0_1_b4_b30
            · exact ok_root_8_0_1_b4_b31

private theorem ok_root_8_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.r suffix620 = some suffix634 := by decide +kernel

private theorem ok_root_8_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_0.r T5_1.l suffix634 = some suffix644 := by decide +kernel

private theorem ok_root_8_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_0.r T5_1.r suffix644 = some suffix649 := by decide +kernel

private theorem ok_root_8_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_0.l T5_1.l suffix649 = some suffix649 := by decide +kernel

private theorem ok_root_8_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_0.l T5_1.r suffix649 = some suffix649 := by decide +kernel

private theorem ok_root_8_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_0.r T5_1.l suffix649 = some suffix649 := by decide +kernel

private theorem ok_root_8_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_0.r T5_1.r suffix649 = some suffix649 := by decide +kernel

private theorem ok_root_8_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_0.l T5_1.l suffix649 = some suffix659 := by decide +kernel

private theorem ok_root_8_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_0.l T5_1.r suffix659 = some suffix660 := by decide +kernel

private theorem ok_root_8_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_0.r T5_1.l suffix660 = some suffix661 := by decide +kernel

private theorem ok_root_8_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_0.r T5_1.r suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_8_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_0.l T5_1.l suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_8_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_0.l T5_1.r suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_8_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_0.r T5_1.l suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_8_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_0.r T5_1.r suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_8_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_0.l T5_1.l suffix663 = some suffix677 := by decide +kernel

private theorem ok_root_8_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_0.l T5_1.r suffix677 = some suffix678 := by decide +kernel

private theorem ok_root_8_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_0.r T5_1.l suffix678 = some suffix679 := by decide +kernel

private theorem ok_root_8_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_0.r T5_1.r suffix679 = some suffix680 := by decide +kernel

private theorem ok_root_8_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_0.l T5_1.l suffix680 = some suffix680 := by decide +kernel

private theorem ok_root_8_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_0.l T5_1.r suffix680 = some suffix680 := by decide +kernel

private theorem ok_root_8_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_0.r T5_1.l suffix680 = some suffix680 := by decide +kernel

private theorem ok_root_8_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_0.r T5_1.r suffix680 = some suffix680 := by decide +kernel

private theorem ok_root_8_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_0.l T5_1.l suffix680 = some suffix685 := by decide +kernel

private theorem ok_root_8_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_0.l T5_1.r suffix685 = some suffix686 := by decide +kernel

private theorem ok_root_8_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_0.r T5_1.l suffix686 = some suffix687 := by decide +kernel

private theorem ok_root_8_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_0.r T5_1.r suffix687 = some suffix687 := by decide +kernel

private theorem ok_root_8_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_0.v).add T5_1.v) T1_9 T2_4 T3_8 T4_0 T5_1 suffix330 = some suffix687 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_8 T4_0 T5_1 suffix331 = some suffix687
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_8_0_1_b0
            · exact ok_root_8_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
            · exact ok_root_8_0_1_b2
            · exact ok_root_8_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
            · exact ok_root_8_0_1_b4
            · exact ok_root_8_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_8_0_1_b6
            · exact ok_root_8_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_0_1_b8
            · exact ok_root_8_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_0_1_b10
            · exact ok_root_8_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
            · exact ok_root_8_0_1_b12
            · exact ok_root_8_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_8_0_1_b14
            · exact ok_root_8_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_0_1_b16
            · exact ok_root_8_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_0_1_b18
            · exact ok_root_8_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_8_0_1_b20
            · exact ok_root_8_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
            · exact ok_root_8_0_1_b22
            · exact ok_root_8_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_8_0_1_b24
            · exact ok_root_8_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_8_0_1_b26
            · exact ok_root_8_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
            · exact ok_root_8_0_1_b28
            · exact ok_root_8_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
            · exact ok_root_8_0_1_b30
            · exact ok_root_8_0_1_b31

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix687 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix689 = some suffix689 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix689 = some suffix690 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix146 = some suffix690 := by
  have h12 : allH [] run_root_8_0 suffix690 = some suffix690 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

private theorem ok_root_8_1 : run_root_8 T4_1 suffix690 = some suffix692 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix692 = some suffix692 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix692 = some suffix692 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix692 = some suffix694 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix694 = some suffix711 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix711 = some suffix717 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix717 = some suffix720 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix720 = some suffix722 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix722 = some suffix724 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix724 = some suffix741 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_4 T3_8 T4_11 v

private theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_0.l suffix742 = some suffix762 := by decide +kernel

private theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_0.r suffix762 = some suffix834 := by decide +kernel

private theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_0.l suffix834 = some suffix836 := by decide +kernel

private theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_0.r suffix836 = some suffix915 := by decide +kernel

private theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.l suffix915 = some suffix1022 := by decide +kernel

private theorem ok_root_8_11_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.l suffix1023 = some suffix1024 := by decide +kernel

private theorem ok_root_8_11_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.r suffix1024 = some suffix1025 := by decide +kernel

private theorem ok_root_8_11_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.l suffix1025 = some suffix1058 := by decide +kernel

private theorem ok_root_8_11_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.r suffix1058 = some suffix1091 := by decide +kernel

private theorem ok_root_8_11_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.l suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_8_11_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.r suffix1092 = some suffix1093 := by decide +kernel

private theorem ok_root_8_11_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.l suffix1093 = some suffix1126 := by decide +kernel

private theorem ok_root_8_11_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.r suffix1126 = some suffix1159 := by decide +kernel

private theorem ok_root_8_11_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.l suffix1159 = some suffix1160 := by decide +kernel

private theorem ok_root_8_11_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.r suffix1160 = some suffix1161 := by decide +kernel

private theorem ok_root_8_11_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.l suffix1161 = some suffix1178 := by decide +kernel

private theorem ok_root_8_11_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.r suffix1178 = some suffix1179 := by decide +kernel

private theorem ok_root_8_11_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.l suffix1179 = some suffix1180 := by decide +kernel

private theorem ok_root_8_11_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.r suffix1180 = some suffix1181 := by decide +kernel

private theorem ok_root_8_11_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.l suffix1181 = some suffix1206 := by decide +kernel

private theorem ok_root_8_11_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.r suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_8_11_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.l suffix1207 = some suffix1208 := by decide +kernel

private theorem ok_root_8_11_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.r suffix1208 = some suffix1209 := by decide +kernel

private theorem ok_root_8_11_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.l suffix1209 = some suffix1238 := by decide +kernel

private theorem ok_root_8_11_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.r suffix1238 = some suffix1262 := by decide +kernel

private theorem ok_root_8_11_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.l suffix1262 = some suffix1263 := by decide +kernel

private theorem ok_root_8_11_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.r suffix1263 = some suffix1264 := by decide +kernel

private theorem ok_root_8_11_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.l suffix1264 = some suffix1291 := by decide +kernel

private theorem ok_root_8_11_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.r suffix1291 = some suffix1314 := by decide +kernel

private theorem ok_root_8_11_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.l suffix1314 = some suffix1315 := by decide +kernel

private theorem ok_root_8_11_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.r suffix1315 = some suffix1315 := by decide +kernel

private theorem ok_root_8_11_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.l suffix1315 = some suffix1325 := by decide +kernel

private theorem ok_root_8_11_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.r suffix1325 = some suffix1330 := by decide +kernel

private theorem ok_root_8_11_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.l suffix1330 = some suffix1331 := by decide +kernel

private theorem ok_root_8_11_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.r suffix1331 = some suffix1331 := by decide +kernel

private theorem ok_root_8_11_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.l suffix1331 = some suffix1350 := by decide +kernel

private theorem ok_root_8_11_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.r suffix1350 = some suffix1364 := by decide +kernel

private theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.r suffix1022 = some suffix1364 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.r suffix1023 = some suffix1364
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
            · exact ok_root_8_11_0_b5_b0
            · exact ok_root_8_11_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_8_11_0_b5_b2
            · exact ok_root_8_11_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_8_11_0_b5_b4
            · exact ok_root_8_11_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
            · exact ok_root_8_11_0_b5_b6
            · exact ok_root_8_11_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
            · exact ok_root_8_11_0_b5_b8
            · exact ok_root_8_11_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_8_11_0_b5_b10
            · exact ok_root_8_11_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
            · exact ok_root_8_11_0_b5_b12
            · exact ok_root_8_11_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
            · exact ok_root_8_11_0_b5_b14
            · exact ok_root_8_11_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_8_11_0_b5_b16
            · exact ok_root_8_11_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_8_11_0_b5_b18
            · exact ok_root_8_11_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1263)
            · exact ok_root_8_11_0_b5_b20
            · exact ok_root_8_11_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_8_11_0_b5_b22
            · exact ok_root_8_11_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
            · exact ok_root_8_11_0_b5_b24
            · exact ok_root_8_11_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_8_11_0_b5_b26
            · exact ok_root_8_11_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
            · exact ok_root_8_11_0_b5_b28
            · exact ok_root_8_11_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_8_11_0_b5_b30
            · exact ok_root_8_11_0_b5_b31

private theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.l suffix1364 = some suffix1486 := by decide +kernel

private theorem ok_root_8_11_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix1487 = some suffix1520 := by decide +kernel

private theorem ok_root_8_11_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix1520 = some suffix1553 := by decide +kernel

private theorem ok_root_8_11_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix1553 = some suffix1582 := by decide +kernel

private theorem ok_root_8_11_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix1582 = some suffix1615 := by decide +kernel

private theorem ok_root_8_11_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix1615 = some suffix1648 := by decide +kernel

private theorem ok_root_8_11_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix1648 = some suffix1681 := by decide +kernel

private theorem ok_root_8_11_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix1681 = some suffix1714 := by decide +kernel

private theorem ok_root_8_11_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix1714 = some suffix1747 := by decide +kernel

private theorem ok_root_8_11_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix1747 = some suffix1772 := by decide +kernel

private theorem ok_root_8_11_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix1772 = some suffix1797 := by decide +kernel

private theorem ok_root_8_11_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_8_11_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix1798 = some suffix1823 := by decide +kernel

private theorem ok_root_8_11_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix1823 = some suffix1856 := by decide +kernel

private theorem ok_root_8_11_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix1856 = some suffix1889 := by decide +kernel

private theorem ok_root_8_11_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix1889 = some suffix1922 := by decide +kernel

private theorem ok_root_8_11_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix1922 = some suffix1955 := by decide +kernel

private theorem ok_root_8_11_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix1955 = some suffix1986 := by decide +kernel

private theorem ok_root_8_11_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix1986 = some suffix2019 := by decide +kernel

private theorem ok_root_8_11_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix2019 = some suffix2030 := by decide +kernel

private theorem ok_root_8_11_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix2030 = some suffix2061 := by decide +kernel

private theorem ok_root_8_11_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix2061 = some suffix2094 := by decide +kernel

private theorem ok_root_8_11_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix2094 = some suffix2127 := by decide +kernel

private theorem ok_root_8_11_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix2127 = some suffix2158 := by decide +kernel

private theorem ok_root_8_11_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix2158 = some suffix2191 := by decide +kernel

private theorem ok_root_8_11_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix2191 = some suffix2208 := by decide +kernel

private theorem ok_root_8_11_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix2208 = some suffix2231 := by decide +kernel

private theorem ok_root_8_11_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix2231 = some suffix2236 := by decide +kernel

private theorem ok_root_8_11_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix2236 = some suffix2257 := by decide +kernel

private theorem ok_root_8_11_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix2257 = some suffix2290 := by decide +kernel

private theorem ok_root_8_11_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix2290 = some suffix2323 := by decide +kernel

private theorem ok_root_8_11_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix2323 = some suffix2352 := by decide +kernel

private theorem ok_root_8_11_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix2352 = some suffix2385 := by decide +kernel

private theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.r suffix1486 = some suffix2385 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.r suffix1487 = some suffix2385
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_8_11_0_b7_b0
            · exact ok_root_8_11_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
            · exact ok_root_8_11_0_b7_b2
            · exact ok_root_8_11_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_8_11_0_b7_b4
            · exact ok_root_8_11_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_8_11_0_b7_b6
            · exact ok_root_8_11_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_8_11_0_b7_b8
            · exact ok_root_8_11_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_8_11_0_b7_b10
            · exact ok_root_8_11_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
            · exact ok_root_8_11_0_b7_b12
            · exact ok_root_8_11_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_8_11_0_b7_b14
            · exact ok_root_8_11_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_8_11_0_b7_b16
            · exact ok_root_8_11_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_8_11_0_b7_b18
            · exact ok_root_8_11_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_8_11_0_b7_b20
            · exact ok_root_8_11_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_8_11_0_b7_b22
            · exact ok_root_8_11_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_8_11_0_b7_b24
            · exact ok_root_8_11_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2236)
            · exact ok_root_8_11_0_b7_b26
            · exact ok_root_8_11_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_8_11_0_b7_b28
            · exact ok_root_8_11_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2352)
            · exact ok_root_8_11_0_b7_b30
            · exact ok_root_8_11_0_b7_b31

private theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_0.l suffix2385 = some suffix2386 := by decide +kernel

private theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_0.r suffix2386 = some suffix2387 := by decide +kernel

private theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_0.l suffix2387 = some suffix2387 := by decide +kernel

private theorem ok_root_8_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_0.r suffix2387 = some suffix2388 := by decide +kernel

private theorem ok_root_8_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_0.l suffix2388 = some suffix2391 := by decide +kernel

private theorem ok_root_8_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_0.r suffix2391 = some suffix2400 := by decide +kernel

private theorem ok_root_8_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_0.l suffix2400 = some suffix2405 := by decide +kernel

private theorem ok_root_8_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_0.r suffix2405 = some suffix2512 := by decide +kernel

private theorem ok_root_8_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_0.l suffix2512 = some suffix2513 := by decide +kernel

private theorem ok_root_8_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_0.r suffix2513 = some suffix2516 := by decide +kernel

private theorem ok_root_8_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_0.l suffix2516 = some suffix2516 := by decide +kernel

private theorem ok_root_8_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_0.r suffix2516 = some suffix2520 := by decide +kernel

private theorem ok_root_8_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_0.l suffix2520 = some suffix2524 := by decide +kernel

private theorem ok_root_8_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_0.r suffix2524 = some suffix2533 := by decide +kernel

private theorem ok_root_8_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_0.l suffix2533 = some suffix2539 := by decide +kernel

private theorem ok_root_8_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_0.r suffix2539 = some suffix2698 := by decide +kernel

private theorem ok_root_8_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_0.l suffix2698 = some suffix2698 := by decide +kernel

private theorem ok_root_8_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_0.r suffix2698 = some suffix2698 := by decide +kernel

private theorem ok_root_8_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_0.l suffix2698 = some suffix2698 := by decide +kernel

private theorem ok_root_8_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_0.r suffix2698 = some suffix2698 := by decide +kernel

private theorem ok_root_8_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_0.l suffix2698 = some suffix2699 := by decide +kernel

private theorem ok_root_8_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_0.r suffix2699 = some suffix2702 := by decide +kernel

private theorem ok_root_8_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_0.l suffix2702 = some suffix2703 := by decide +kernel

private theorem ok_root_8_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_0.r suffix2703 = some suffix2709 := by decide +kernel

private theorem ok_root_8_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_11.v).add T5_0.v) T1_9 T2_4 T3_8 T4_11 T5_0 suffix741 = some suffix2709 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_8 T4_11 T5_0 suffix742 = some suffix2709
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2512)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_8_11_0_b0
            · exact ok_root_8_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
            · exact ok_root_8_11_0_b2
            · exact ok_root_8_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_8_11_0_b4
            · exact ok_root_8_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
            · exact ok_root_8_11_0_b6
            · exact ok_root_8_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_8_11_0_b8
            · exact ok_root_8_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
            · exact ok_root_8_11_0_b10
            · exact ok_root_8_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
            · exact ok_root_8_11_0_b12
            · exact ok_root_8_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
            · exact ok_root_8_11_0_b14
            · exact ok_root_8_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
            · exact ok_root_8_11_0_b16
            · exact ok_root_8_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
            · exact ok_root_8_11_0_b18
            · exact ok_root_8_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2524)
            · exact ok_root_8_11_0_b20
            · exact ok_root_8_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_8_11_0_b22
            · exact ok_root_8_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_11_0_b24
            · exact ok_root_8_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_11_0_b26
            · exact ok_root_8_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_8_11_0_b28
            · exact ok_root_8_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2703)
            · exact ok_root_8_11_0_b30
            · exact ok_root_8_11_0_b31

private theorem ok_root_8_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_1.l suffix2710 = some suffix2713 := by decide +kernel

private theorem ok_root_8_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_1.r suffix2713 = some suffix2713 := by decide +kernel

private theorem ok_root_8_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_1.l suffix2713 = some suffix2725 := by decide +kernel

private theorem ok_root_8_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_1.r suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_8_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_1.l suffix2726 = some suffix2738 := by decide +kernel

private theorem ok_root_8_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_1.r suffix2738 = some suffix2739 := by decide +kernel

private theorem ok_root_8_11_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.l suffix2740 = some suffix2773 := by decide +kernel

private theorem ok_root_8_11_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.r suffix2773 = some suffix2774 := by decide +kernel

private theorem ok_root_8_11_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.l suffix2774 = some suffix2807 := by decide +kernel

private theorem ok_root_8_11_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.r suffix2807 = some suffix2808 := by decide +kernel

private theorem ok_root_8_11_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.l suffix2808 = some suffix2841 := by decide +kernel

private theorem ok_root_8_11_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.r suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_8_11_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.l suffix2842 = some suffix2875 := by decide +kernel

private theorem ok_root_8_11_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.r suffix2875 = some suffix2908 := by decide +kernel

private theorem ok_root_8_11_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.l suffix2908 = some suffix2909 := by decide +kernel

private theorem ok_root_8_11_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.r suffix2909 = some suffix2910 := by decide +kernel

private theorem ok_root_8_11_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.l suffix2910 = some suffix2911 := by decide +kernel

private theorem ok_root_8_11_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.r suffix2911 = some suffix2912 := by decide +kernel

private theorem ok_root_8_11_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.l suffix2912 = some suffix2913 := by decide +kernel

private theorem ok_root_8_11_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.r suffix2913 = some suffix2914 := by decide +kernel

private theorem ok_root_8_11_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.l suffix2914 = some suffix2947 := by decide +kernel

private theorem ok_root_8_11_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.r suffix2947 = some suffix2948 := by decide +kernel

private theorem ok_root_8_11_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.l suffix2948 = some suffix2949 := by decide +kernel

private theorem ok_root_8_11_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_1.l.r suffix2949 = some suffix2950 := by decide +kernel

private theorem ok_root_8_11_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.l suffix2950 = some suffix2981 := by decide +kernel

private theorem ok_root_8_11_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_1.l.r suffix2981 = some suffix2982 := by decide +kernel

private theorem ok_root_8_11_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.l suffix2982 = some suffix3014 := by decide +kernel

private theorem ok_root_8_11_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_1.l.r suffix3014 = some suffix3015 := by decide +kernel

private theorem ok_root_8_11_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.l suffix3015 = some suffix3048 := by decide +kernel

private theorem ok_root_8_11_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.r T5_1.l.r suffix3048 = some suffix3049 := by decide +kernel

private theorem ok_root_8_11_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.l suffix3049 = some suffix3050 := by decide +kernel

private theorem ok_root_8_11_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.l T5_1.l.r suffix3050 = some suffix3051 := by decide +kernel

private theorem ok_root_8_11_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.l suffix3051 = some suffix3052 := by decide +kernel

private theorem ok_root_8_11_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.r.r T5_1.l.r suffix3052 = some suffix3053 := by decide +kernel

private theorem ok_root_8_11_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.l suffix3053 = some suffix3078 := by decide +kernel

private theorem ok_root_8_11_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.l T5_1.l.r suffix3078 = some suffix3079 := by decide +kernel

private theorem ok_root_8_11_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.l suffix3079 = some suffix3112 := by decide +kernel

private theorem ok_root_8_11_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.r.r T5_1.l.r suffix3112 = some suffix3113 := by decide +kernel

private theorem ok_root_8_11_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_1.l suffix2739 = some suffix3113 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_11.r T5_1.l suffix2740 = some suffix3113
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2773)
            · exact ok_root_8_11_1_b6_b0
            · exact ok_root_8_11_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2807)
            · exact ok_root_8_11_1_b6_b2
            · exact ok_root_8_11_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_8_11_1_b6_b4
            · exact ok_root_8_11_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
            · exact ok_root_8_11_1_b6_b6
            · exact ok_root_8_11_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2909)
            · exact ok_root_8_11_1_b6_b8
            · exact ok_root_8_11_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
            · exact ok_root_8_11_1_b6_b10
            · exact ok_root_8_11_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
            · exact ok_root_8_11_1_b6_b12
            · exact ok_root_8_11_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_8_11_1_b6_b14
            · exact ok_root_8_11_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2949)
            · exact ok_root_8_11_1_b6_b16
            · exact ok_root_8_11_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
            · exact ok_root_8_11_1_b6_b18
            · exact ok_root_8_11_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_8_11_1_b6_b20
            · exact ok_root_8_11_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
            · exact ok_root_8_11_1_b6_b22
            · exact ok_root_8_11_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3050)
            · exact ok_root_8_11_1_b6_b24
            · exact ok_root_8_11_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3052)
            · exact ok_root_8_11_1_b6_b26
            · exact ok_root_8_11_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3078)
            · exact ok_root_8_11_1_b6_b28
            · exact ok_root_8_11_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
            · exact ok_root_8_11_1_b6_b30
            · exact ok_root_8_11_1_b6_b31

private theorem ok_root_8_11_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_1.r suffix3113 = some suffix3121 := by decide +kernel

private theorem ok_root_8_11_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_1.l suffix3121 = some suffix3121 := by decide +kernel

private theorem ok_root_8_11_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_11.l T5_1.r suffix3121 = some suffix3121 := by decide +kernel

private theorem ok_root_8_11_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_1.l suffix3121 = some suffix3122 := by decide +kernel

private theorem ok_root_8_11_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_11.r T5_1.r suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_8_11_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_1.l suffix3122 = some suffix3123 := by decide +kernel

private theorem ok_root_8_11_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_11.l T5_1.r suffix3123 = some suffix3123 := by decide +kernel

private theorem ok_root_8_11_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_1.l suffix3123 = some suffix3137 := by decide +kernel

private theorem ok_root_8_11_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_11.r T5_1.r suffix3137 = some suffix3138 := by decide +kernel

private theorem ok_root_8_11_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_1.l suffix3138 = some suffix3139 := by decide +kernel

private theorem ok_root_8_11_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_11.l T5_1.r suffix3139 = some suffix3139 := by decide +kernel

private theorem ok_root_8_11_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_1.l suffix3139 = some suffix3140 := by decide +kernel

private theorem ok_root_8_11_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_11.r T5_1.r suffix3140 = some suffix3140 := by decide +kernel

private theorem ok_root_8_11_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_1.l suffix3140 = some suffix3141 := by decide +kernel

private theorem ok_root_8_11_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_11.l T5_1.r suffix3141 = some suffix3141 := by decide +kernel

private theorem ok_root_8_11_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_1.l suffix3141 = some suffix3157 := by decide +kernel

private theorem ok_root_8_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_11.r T5_1.r suffix3157 = some suffix3158 := by decide +kernel

private theorem ok_root_8_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_1.l suffix3158 = some suffix3158 := by decide +kernel

private theorem ok_root_8_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_11.l T5_1.r suffix3158 = some suffix3158 := by decide +kernel

private theorem ok_root_8_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_1.l suffix3158 = some suffix3158 := by decide +kernel

private theorem ok_root_8_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_11.r T5_1.r suffix3158 = some suffix3158 := by decide +kernel

private theorem ok_root_8_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_1.l suffix3158 = some suffix3159 := by decide +kernel

private theorem ok_root_8_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_11.l T5_1.r suffix3159 = some suffix3159 := by decide +kernel

private theorem ok_root_8_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_1.l suffix3159 = some suffix3163 := by decide +kernel

private theorem ok_root_8_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_11.r T5_1.r suffix3163 = some suffix3164 := by decide +kernel

private theorem ok_root_8_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_11.v).add T5_1.v) T1_9 T2_4 T3_8 T4_11 T5_1 suffix2709 = some suffix3164 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_8 T4_11 T5_1 suffix2710 = some suffix3164
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
            · exact ok_root_8_11_1_b0
            · exact ok_root_8_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
            · exact ok_root_8_11_1_b2
            · exact ok_root_8_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_8_11_1_b4
            · exact ok_root_8_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
            · exact ok_root_8_11_1_b6
            · exact ok_root_8_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_8_11_1_b8
            · exact ok_root_8_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
            · exact ok_root_8_11_1_b10
            · exact ok_root_8_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3123)
            · exact ok_root_8_11_1_b12
            · exact ok_root_8_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
            · exact ok_root_8_11_1_b14
            · exact ok_root_8_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
            · exact ok_root_8_11_1_b16
            · exact ok_root_8_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
            · exact ok_root_8_11_1_b18
            · exact ok_root_8_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
            · exact ok_root_8_11_1_b20
            · exact ok_root_8_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_8_11_1_b22
            · exact ok_root_8_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_8_11_1_b24
            · exact ok_root_8_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_8_11_1_b26
            · exact ok_root_8_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_8_11_1_b28
            · exact ok_root_8_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3163)
            · exact ok_root_8_11_1_b30
            · exact ok_root_8_11_1_b31

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix3164 = some suffix3165 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix3165 = some suffix3165 := by decide +kernel

private theorem ok_root_8_11_4 : run_root_8_11 T5_4 suffix3165 = some suffix3165 := by decide +kernel

private theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix3165 = some suffix3165 := by decide +kernel

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix3165 = some suffix3165 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix3165 = some suffix3165 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix3165 = some suffix3166 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix3166 = some suffix3167 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix3167 = some suffix3168 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix3168 = some suffix3174 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix741 = some suffix3174 := by
  have h12 : allH [] run_root_8_11 suffix3174 = some suffix3174 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix146 = some suffix3174 := by
  have h12 : allH [] run_root_8 suffix3174 = some suffix3174 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add v.v) T1_9 T2_4 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_4 T3_9 T4_0 v

private theorem ok_root_9_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_0.l T5_0.l suffix3175 = some suffix3176 := by decide +kernel

private theorem ok_root_9_0_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l suffix3177 = some suffix3210 := by decide +kernel

private theorem ok_root_9_0_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r suffix3210 = some suffix3243 := by decide +kernel

private theorem ok_root_9_0_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l suffix3243 = some suffix3244 := by decide +kernel

private theorem ok_root_9_0_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r suffix3244 = some suffix3277 := by decide +kernel

private theorem ok_root_9_0_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l suffix3277 = some suffix3310 := by decide +kernel

private theorem ok_root_9_0_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r suffix3310 = some suffix3343 := by decide +kernel

private theorem ok_root_9_0_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l suffix3343 = some suffix3344 := by decide +kernel

private theorem ok_root_9_0_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r suffix3344 = some suffix3377 := by decide +kernel

private theorem ok_root_9_0_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l suffix3377 = some suffix3410 := by decide +kernel

private theorem ok_root_9_0_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r suffix3410 = some suffix3443 := by decide +kernel

private theorem ok_root_9_0_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l suffix3443 = some suffix3444 := by decide +kernel

private theorem ok_root_9_0_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r suffix3444 = some suffix3477 := by decide +kernel

private theorem ok_root_9_0_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix3477 = some suffix3510 := by decide +kernel

private theorem ok_root_9_0_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix3510 = some suffix3543 := by decide +kernel

private theorem ok_root_9_0_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix3543 = some suffix3544 := by decide +kernel

private theorem ok_root_9_0_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix3544 = some suffix3577 := by decide +kernel

private theorem ok_root_9_0_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l suffix3577 = some suffix3608 := by decide +kernel

private theorem ok_root_9_0_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r suffix3608 = some suffix3641 := by decide +kernel

private theorem ok_root_9_0_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l suffix3641 = some suffix3642 := by decide +kernel

private theorem ok_root_9_0_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r suffix3642 = some suffix3643 := by decide +kernel

private theorem ok_root_9_0_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l suffix3643 = some suffix3644 := by decide +kernel

private theorem ok_root_9_0_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r suffix3644 = some suffix3677 := by decide +kernel

private theorem ok_root_9_0_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l suffix3677 = some suffix3678 := by decide +kernel

private theorem ok_root_9_0_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r suffix3678 = some suffix3710 := by decide +kernel

private theorem ok_root_9_0_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l suffix3710 = some suffix3741 := by decide +kernel

private theorem ok_root_9_0_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r suffix3741 = some suffix3774 := by decide +kernel

private theorem ok_root_9_0_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l suffix3774 = some suffix3775 := by decide +kernel

private theorem ok_root_9_0_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r suffix3775 = some suffix3808 := by decide +kernel

private theorem ok_root_9_0_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix3808 = some suffix3841 := by decide +kernel

private theorem ok_root_9_0_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix3841 = some suffix3874 := by decide +kernel

private theorem ok_root_9_0_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix3874 = some suffix3875 := by decide +kernel

private theorem ok_root_9_0_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix3875 = some suffix3908 := by decide +kernel

private theorem ok_root_9_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_0.l T5_0.r suffix3176 = some suffix3908 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_0.l T5_0.r suffix3177 = some suffix3908
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3577)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_9_0_0_b1_b0
            · exact ok_root_9_0_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_9_0_0_b1_b2
            · exact ok_root_9_0_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_9_0_0_b1_b4
            · exact ok_root_9_0_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3344)
            · exact ok_root_9_0_0_b1_b6
            · exact ok_root_9_0_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
            · exact ok_root_9_0_0_b1_b8
            · exact ok_root_9_0_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
            · exact ok_root_9_0_0_b1_b10
            · exact ok_root_9_0_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
            · exact ok_root_9_0_0_b1_b12
            · exact ok_root_9_0_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
            · exact ok_root_9_0_0_b1_b14
            · exact ok_root_9_0_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
            · exact ok_root_9_0_0_b1_b16
            · exact ok_root_9_0_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
            · exact ok_root_9_0_0_b1_b18
            · exact ok_root_9_0_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
            · exact ok_root_9_0_0_b1_b20
            · exact ok_root_9_0_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3678)
            · exact ok_root_9_0_0_b1_b22
            · exact ok_root_9_0_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
            · exact ok_root_9_0_0_b1_b24
            · exact ok_root_9_0_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
            · exact ok_root_9_0_0_b1_b26
            · exact ok_root_9_0_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3841)
            · exact ok_root_9_0_0_b1_b28
            · exact ok_root_9_0_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
            · exact ok_root_9_0_0_b1_b30
            · exact ok_root_9_0_0_b1_b31

private theorem ok_root_9_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_0.l suffix3908 = some suffix3909 := by decide +kernel

private theorem ok_root_9_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_0.r suffix3909 = some suffix3977 := by decide +kernel

private theorem ok_root_9_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.l suffix3977 = some suffix3978 := by decide +kernel

private theorem ok_root_9_0_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.l suffix3979 = some suffix3980 := by decide +kernel

private theorem ok_root_9_0_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.r suffix3980 = some suffix4013 := by decide +kernel

private theorem ok_root_9_0_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.l suffix4013 = some suffix4014 := by decide +kernel

private theorem ok_root_9_0_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.r suffix4014 = some suffix4045 := by decide +kernel

private theorem ok_root_9_0_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.l suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_9_0_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.r suffix4046 = some suffix4047 := by decide +kernel

private theorem ok_root_9_0_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.l suffix4047 = some suffix4047 := by decide +kernel

private theorem ok_root_9_0_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.r suffix4047 = some suffix4048 := by decide +kernel

private theorem ok_root_9_0_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.l suffix4048 = some suffix4049 := by decide +kernel

private theorem ok_root_9_0_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.r suffix4049 = some suffix4082 := by decide +kernel

private theorem ok_root_9_0_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.l suffix4082 = some suffix4083 := by decide +kernel

private theorem ok_root_9_0_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.r suffix4083 = some suffix4116 := by decide +kernel

private theorem ok_root_9_0_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.l suffix4116 = some suffix4117 := by decide +kernel

private theorem ok_root_9_0_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.r suffix4117 = some suffix4118 := by decide +kernel

private theorem ok_root_9_0_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.l suffix4118 = some suffix4119 := by decide +kernel

private theorem ok_root_9_0_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.r suffix4119 = some suffix4120 := by decide +kernel

private theorem ok_root_9_0_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.l suffix4120 = some suffix4121 := by decide +kernel

private theorem ok_root_9_0_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_0.r.r suffix4121 = some suffix4139 := by decide +kernel

private theorem ok_root_9_0_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_9_0_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_0.r.r suffix4140 = some suffix4163 := by decide +kernel

private theorem ok_root_9_0_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.l suffix4163 = some suffix4163 := by decide +kernel

private theorem ok_root_9_0_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_0.r.r suffix4163 = some suffix4164 := by decide +kernel

private theorem ok_root_9_0_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.l suffix4164 = some suffix4164 := by decide +kernel

private theorem ok_root_9_0_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_0.r.r suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_9_0_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.l suffix4165 = some suffix4166 := by decide +kernel

private theorem ok_root_9_0_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_0.r.r suffix4166 = some suffix4198 := by decide +kernel

private theorem ok_root_9_0_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.l suffix4198 = some suffix4199 := by decide +kernel

private theorem ok_root_9_0_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_0.r.r suffix4199 = some suffix4232 := by decide +kernel

private theorem ok_root_9_0_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.l suffix4232 = some suffix4233 := by decide +kernel

private theorem ok_root_9_0_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_0.r.r suffix4233 = some suffix4234 := by decide +kernel

private theorem ok_root_9_0_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.l suffix4234 = some suffix4235 := by decide +kernel

private theorem ok_root_9_0_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_0.r.r suffix4235 = some suffix4251 := by decide +kernel

private theorem ok_root_9_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.r suffix3978 = some suffix4251 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.r T4_0.l T5_0.r suffix3979 = some suffix4251
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_9_0_0_b5_b0
            · exact ok_root_9_0_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
            · exact ok_root_9_0_0_b5_b2
            · exact ok_root_9_0_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
            · exact ok_root_9_0_0_b5_b4
            · exact ok_root_9_0_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_9_0_0_b5_b6
            · exact ok_root_9_0_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
            · exact ok_root_9_0_0_b5_b8
            · exact ok_root_9_0_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
            · exact ok_root_9_0_0_b5_b10
            · exact ok_root_9_0_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4117)
            · exact ok_root_9_0_0_b5_b12
            · exact ok_root_9_0_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_9_0_0_b5_b14
            · exact ok_root_9_0_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
            · exact ok_root_9_0_0_b5_b16
            · exact ok_root_9_0_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_9_0_0_b5_b18
            · exact ok_root_9_0_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_9_0_0_b5_b20
            · exact ok_root_9_0_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_9_0_0_b5_b22
            · exact ok_root_9_0_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
            · exact ok_root_9_0_0_b5_b24
            · exact ok_root_9_0_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_9_0_0_b5_b26
            · exact ok_root_9_0_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4233)
            · exact ok_root_9_0_0_b5_b28
            · exact ok_root_9_0_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_9_0_0_b5_b30
            · exact ok_root_9_0_0_b5_b31

private theorem ok_root_9_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_0.l suffix4251 = some suffix4251 := by decide +kernel

private theorem ok_root_9_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_0.r suffix4251 = some suffix4306 := by decide +kernel

private theorem ok_root_9_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_0.l suffix4306 = some suffix4307 := by decide +kernel

private theorem ok_root_9_0_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.l suffix4308 = some suffix4325 := by decide +kernel

private theorem ok_root_9_0_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.r suffix4325 = some suffix4357 := by decide +kernel

private theorem ok_root_9_0_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.l suffix4357 = some suffix4358 := by decide +kernel

private theorem ok_root_9_0_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.r suffix4358 = some suffix4359 := by decide +kernel

private theorem ok_root_9_0_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.l suffix4359 = some suffix4382 := by decide +kernel

private theorem ok_root_9_0_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.r suffix4382 = some suffix4415 := by decide +kernel

private theorem ok_root_9_0_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.l suffix4415 = some suffix4416 := by decide +kernel

private theorem ok_root_9_0_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.r suffix4416 = some suffix4448 := by decide +kernel

private theorem ok_root_9_0_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.l suffix4448 = some suffix4449 := by decide +kernel

private theorem ok_root_9_0_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.r suffix4449 = some suffix4450 := by decide +kernel

private theorem ok_root_9_0_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.l suffix4450 = some suffix4450 := by decide +kernel

private theorem ok_root_9_0_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.r suffix4450 = some suffix4451 := by decide +kernel

private theorem ok_root_9_0_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.l suffix4451 = some suffix4452 := by decide +kernel

private theorem ok_root_9_0_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.r suffix4452 = some suffix4453 := by decide +kernel

private theorem ok_root_9_0_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.l suffix4453 = some suffix4454 := by decide +kernel

private theorem ok_root_9_0_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.r suffix4454 = some suffix4455 := by decide +kernel

private theorem ok_root_9_0_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.l suffix4455 = some suffix4474 := by decide +kernel

private theorem ok_root_9_0_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_0.r.r suffix4474 = some suffix4507 := by decide +kernel

private theorem ok_root_9_0_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.l suffix4507 = some suffix4508 := by decide +kernel

private theorem ok_root_9_0_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_0.r.r suffix4508 = some suffix4509 := by decide +kernel

private theorem ok_root_9_0_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.l suffix4509 = some suffix4510 := by decide +kernel

private theorem ok_root_9_0_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_0.r.r suffix4510 = some suffix4543 := by decide +kernel

private theorem ok_root_9_0_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.l suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_9_0_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_0.r.r suffix4544 = some suffix4577 := by decide +kernel

private theorem ok_root_9_0_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.l suffix4577 = some suffix4578 := by decide +kernel

private theorem ok_root_9_0_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_0.r.r suffix4578 = some suffix4579 := by decide +kernel

private theorem ok_root_9_0_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.l suffix4579 = some suffix4579 := by decide +kernel

private theorem ok_root_9_0_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_0.r.r suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_9_0_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.l suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_9_0_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_0.r.r suffix4581 = some suffix4601 := by decide +kernel

private theorem ok_root_9_0_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.l suffix4601 = some suffix4602 := by decide +kernel

private theorem ok_root_9_0_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_0.r.r suffix4602 = some suffix4619 := by decide +kernel

private theorem ok_root_9_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_0.r suffix4307 = some suffix4619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.l T4_0.l T5_0.r suffix4308 = some suffix4619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
            · exact ok_root_9_0_0_b9_b0
            · exact ok_root_9_0_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4358)
            · exact ok_root_9_0_0_b9_b2
            · exact ok_root_9_0_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4382)
            · exact ok_root_9_0_0_b9_b4
            · exact ok_root_9_0_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
            · exact ok_root_9_0_0_b9_b6
            · exact ok_root_9_0_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4449)
            · exact ok_root_9_0_0_b9_b8
            · exact ok_root_9_0_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4450)
            · exact ok_root_9_0_0_b9_b10
            · exact ok_root_9_0_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4452)
            · exact ok_root_9_0_0_b9_b12
            · exact ok_root_9_0_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4454)
            · exact ok_root_9_0_0_b9_b14
            · exact ok_root_9_0_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4474)
            · exact ok_root_9_0_0_b9_b16
            · exact ok_root_9_0_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
            · exact ok_root_9_0_0_b9_b18
            · exact ok_root_9_0_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
            · exact ok_root_9_0_0_b9_b20
            · exact ok_root_9_0_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
            · exact ok_root_9_0_0_b9_b22
            · exact ok_root_9_0_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
            · exact ok_root_9_0_0_b9_b24
            · exact ok_root_9_0_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
            · exact ok_root_9_0_0_b9_b26
            · exact ok_root_9_0_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
            · exact ok_root_9_0_0_b9_b28
            · exact ok_root_9_0_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_9_0_0_b9_b30
            · exact ok_root_9_0_0_b9_b31

private theorem ok_root_9_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_0.r T5_0.l suffix4619 = some suffix4619 := by decide +kernel

private theorem ok_root_9_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_0.r T5_0.r suffix4619 = some suffix4630 := by decide +kernel

private theorem ok_root_9_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_0.l T5_0.l suffix4630 = some suffix4631 := by decide +kernel

private theorem ok_root_9_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_0.l T5_0.r suffix4631 = some suffix4810 := by decide +kernel

private theorem ok_root_9_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_0.r T5_0.l suffix4810 = some suffix4811 := by decide +kernel

private theorem ok_root_9_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_0.r T5_0.r suffix4811 = some suffix4850 := by decide +kernel

private theorem ok_root_9_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_0.l suffix4850 = some suffix4851 := by decide +kernel

private theorem ok_root_9_0_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_0.r suffix4851 = some suffix4939 := by decide +kernel

private theorem ok_root_9_0_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_0.l suffix4939 = some suffix4939 := by decide +kernel

private theorem ok_root_9_0_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_0.r suffix4939 = some suffix4940 := by decide +kernel

private theorem ok_root_9_0_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_0.l suffix4940 = some suffix4941 := by decide +kernel

private theorem ok_root_9_0_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_0.r suffix4941 = some suffix4952 := by decide +kernel

private theorem ok_root_9_0_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_0.l suffix4952 = some suffix4952 := by decide +kernel

private theorem ok_root_9_0_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_0.r suffix4952 = some suffix4956 := by decide +kernel

private theorem ok_root_9_0_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_0.l suffix4956 = some suffix4957 := by decide +kernel

private theorem ok_root_9_0_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_0.r suffix4957 = some suffix5040 := by decide +kernel

private theorem ok_root_9_0_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_0.l suffix5040 = some suffix5040 := by decide +kernel

private theorem ok_root_9_0_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_0.r suffix5040 = some suffix5041 := by decide +kernel

private theorem ok_root_9_0_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_0.l suffix5041 = some suffix5042 := by decide +kernel

private theorem ok_root_9_0_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_0.r suffix5042 = some suffix5137 := by decide +kernel

private theorem ok_root_9_0_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_0.l suffix5137 = some suffix5138 := by decide +kernel

private theorem ok_root_9_0_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_0.r suffix5138 = some suffix5139 := by decide +kernel

private theorem ok_root_9_0_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_0.v).add T5_0.v) T1_9 T2_4 T3_9 T4_0 T5_0 suffix3174 = some suffix5139 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_9 T4_0 T5_0 suffix3175 = some suffix5139
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4850)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
            · exact ok_root_9_0_0_b0
            · exact ok_root_9_0_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
            · exact ok_root_9_0_0_b2
            · exact ok_root_9_0_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3978)
            · exact ok_root_9_0_0_b4
            · exact ok_root_9_0_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4251)
            · exact ok_root_9_0_0_b6
            · exact ok_root_9_0_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4307)
            · exact ok_root_9_0_0_b8
            · exact ok_root_9_0_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
            · exact ok_root_9_0_0_b10
            · exact ok_root_9_0_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4631)
            · exact ok_root_9_0_0_b12
            · exact ok_root_9_0_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4811)
            · exact ok_root_9_0_0_b14
            · exact ok_root_9_0_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4851)
            · exact ok_root_9_0_0_b16
            · exact ok_root_9_0_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
            · exact ok_root_9_0_0_b18
            · exact ok_root_9_0_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4941)
            · exact ok_root_9_0_0_b20
            · exact ok_root_9_0_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
            · exact ok_root_9_0_0_b22
            · exact ok_root_9_0_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4957)
            · exact ok_root_9_0_0_b24
            · exact ok_root_9_0_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5040)
            · exact ok_root_9_0_0_b26
            · exact ok_root_9_0_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
            · exact ok_root_9_0_0_b28
            · exact ok_root_9_0_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
            · exact ok_root_9_0_0_b30
            · exact ok_root_9_0_0_b31

private theorem ok_root_9_0_1_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.l suffix5141 = some suffix5174 := by decide +kernel

private theorem ok_root_9_0_1_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.r suffix5174 = some suffix5207 := by decide +kernel

private theorem ok_root_9_0_1_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.l suffix5207 = some suffix5240 := by decide +kernel

private theorem ok_root_9_0_1_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.r suffix5240 = some suffix5273 := by decide +kernel

private theorem ok_root_9_0_1_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.l suffix5273 = some suffix5306 := by decide +kernel

private theorem ok_root_9_0_1_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.r suffix5306 = some suffix5339 := by decide +kernel

private theorem ok_root_9_0_1_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.l suffix5339 = some suffix5372 := by decide +kernel

private theorem ok_root_9_0_1_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.r suffix5372 = some suffix5405 := by decide +kernel

private theorem ok_root_9_0_1_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.l suffix5405 = some suffix5438 := by decide +kernel

private theorem ok_root_9_0_1_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.r suffix5438 = some suffix5471 := by decide +kernel

private theorem ok_root_9_0_1_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.l suffix5471 = some suffix5504 := by decide +kernel

private theorem ok_root_9_0_1_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.r suffix5504 = some suffix5537 := by decide +kernel

private theorem ok_root_9_0_1_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.l suffix5537 = some suffix5570 := by decide +kernel

private theorem ok_root_9_0_1_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.r suffix5570 = some suffix5603 := by decide +kernel

private theorem ok_root_9_0_1_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.l suffix5603 = some suffix5636 := by decide +kernel

private theorem ok_root_9_0_1_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.r suffix5636 = some suffix5669 := by decide +kernel

private theorem ok_root_9_0_1_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.l suffix5669 = some suffix5702 := by decide +kernel

private theorem ok_root_9_0_1_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.l T5_1.l.r suffix5702 = some suffix5703 := by decide +kernel

private theorem ok_root_9_0_1_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.l suffix5703 = some suffix5736 := by decide +kernel

private theorem ok_root_9_0_1_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.l.r T5_1.l.r suffix5736 = some suffix5737 := by decide +kernel

private theorem ok_root_9_0_1_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.l suffix5737 = some suffix5770 := by decide +kernel

private theorem ok_root_9_0_1_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.l T5_1.l.r suffix5770 = some suffix5771 := by decide +kernel

private theorem ok_root_9_0_1_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.l suffix5771 = some suffix5804 := by decide +kernel

private theorem ok_root_9_0_1_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.l.r T5_1.l.r suffix5804 = some suffix5805 := by decide +kernel

private theorem ok_root_9_0_1_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.l suffix5805 = some suffix5838 := by decide +kernel

private theorem ok_root_9_0_1_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.l T5_1.l.r suffix5838 = some suffix5839 := by decide +kernel

private theorem ok_root_9_0_1_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.l suffix5839 = some suffix5872 := by decide +kernel

private theorem ok_root_9_0_1_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.l.r T5_1.l.r suffix5872 = some suffix5873 := by decide +kernel

private theorem ok_root_9_0_1_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.l suffix5873 = some suffix5906 := by decide +kernel

private theorem ok_root_9_0_1_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.l T5_1.l.r suffix5906 = some suffix5939 := by decide +kernel

private theorem ok_root_9_0_1_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.l suffix5939 = some suffix5972 := by decide +kernel

private theorem ok_root_9_0_1_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.l.r T5_1.l.r suffix5972 = some suffix6005 := by decide +kernel

private theorem ok_root_9_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.l T4_0.l T5_1.l suffix5140 = some suffix6005 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_0.l T5_1.l suffix5141 = some suffix6005
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5669)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_9_0_1_b0_b0
            · exact ok_root_9_0_1_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5240)
            · exact ok_root_9_0_1_b0_b2
            · exact ok_root_9_0_1_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
            · exact ok_root_9_0_1_b0_b4
            · exact ok_root_9_0_1_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5372)
            · exact ok_root_9_0_1_b0_b6
            · exact ok_root_9_0_1_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_9_0_1_b0_b8
            · exact ok_root_9_0_1_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
            · exact ok_root_9_0_1_b0_b10
            · exact ok_root_9_0_1_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_9_0_1_b0_b12
            · exact ok_root_9_0_1_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
            · exact ok_root_9_0_1_b0_b14
            · exact ok_root_9_0_1_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5702)
            · exact ok_root_9_0_1_b0_b16
            · exact ok_root_9_0_1_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5736)
            · exact ok_root_9_0_1_b0_b18
            · exact ok_root_9_0_1_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5770)
            · exact ok_root_9_0_1_b0_b20
            · exact ok_root_9_0_1_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
            · exact ok_root_9_0_1_b0_b22
            · exact ok_root_9_0_1_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_9_0_1_b0_b24
            · exact ok_root_9_0_1_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5872)
            · exact ok_root_9_0_1_b0_b26
            · exact ok_root_9_0_1_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5906)
            · exact ok_root_9_0_1_b0_b28
            · exact ok_root_9_0_1_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5972)
            · exact ok_root_9_0_1_b0_b30
            · exact ok_root_9_0_1_b0_b31

private theorem ok_root_9_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.l T4_0.l T5_1.r suffix6005 = some suffix6101 := by decide +kernel

private theorem ok_root_9_0_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.l suffix6102 = some suffix6135 := by decide +kernel

private theorem ok_root_9_0_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.r suffix6135 = some suffix6168 := by decide +kernel

private theorem ok_root_9_0_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.l suffix6168 = some suffix6169 := by decide +kernel

private theorem ok_root_9_0_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.r suffix6169 = some suffix6170 := by decide +kernel

private theorem ok_root_9_0_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.l suffix6170 = some suffix6203 := by decide +kernel

private theorem ok_root_9_0_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.r suffix6203 = some suffix6236 := by decide +kernel

private theorem ok_root_9_0_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.l suffix6236 = some suffix6253 := by decide +kernel

private theorem ok_root_9_0_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.r suffix6253 = some suffix6279 := by decide +kernel

private theorem ok_root_9_0_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.l suffix6279 = some suffix6308 := by decide +kernel

private theorem ok_root_9_0_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.r suffix6308 = some suffix6338 := by decide +kernel

private theorem ok_root_9_0_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.l suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_9_0_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.r suffix6339 = some suffix6340 := by decide +kernel

private theorem ok_root_9_0_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.l suffix6340 = some suffix6373 := by decide +kernel

private theorem ok_root_9_0_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.r suffix6373 = some suffix6406 := by decide +kernel

private theorem ok_root_9_0_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.l suffix6406 = some suffix6425 := by decide +kernel

private theorem ok_root_9_0_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.r suffix6425 = some suffix6452 := by decide +kernel

private theorem ok_root_9_0_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.l suffix6452 = some suffix6453 := by decide +kernel

private theorem ok_root_9_0_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.r.l T5_1.l.r suffix6453 = some suffix6454 := by decide +kernel

private theorem ok_root_9_0_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.l suffix6454 = some suffix6455 := by decide +kernel

private theorem ok_root_9_0_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_0.r.r T5_1.l.r suffix6455 = some suffix6456 := by decide +kernel

private theorem ok_root_9_0_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.l suffix6456 = some suffix6457 := by decide +kernel

private theorem ok_root_9_0_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.r.l T5_1.l.r suffix6457 = some suffix6458 := by decide +kernel

private theorem ok_root_9_0_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.l suffix6458 = some suffix6459 := by decide +kernel

private theorem ok_root_9_0_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_0.r.r T5_1.l.r suffix6459 = some suffix6460 := by decide +kernel

private theorem ok_root_9_0_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.l suffix6460 = some suffix6461 := by decide +kernel

private theorem ok_root_9_0_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.r.l T5_1.l.r suffix6461 = some suffix6462 := by decide +kernel

private theorem ok_root_9_0_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.l suffix6462 = some suffix6463 := by decide +kernel

private theorem ok_root_9_0_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_0.r.r T5_1.l.r suffix6463 = some suffix6464 := by decide +kernel

private theorem ok_root_9_0_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.l suffix6464 = some suffix6497 := by decide +kernel

private theorem ok_root_9_0_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.r.l T5_1.l.r suffix6497 = some suffix6530 := by decide +kernel

private theorem ok_root_9_0_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.l suffix6530 = some suffix6531 := by decide +kernel

private theorem ok_root_9_0_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_0.r.r T5_1.l.r suffix6531 = some suffix6532 := by decide +kernel

private theorem ok_root_9_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_1.l suffix6101 = some suffix6532 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_0.r T5_1.l suffix6102 = some suffix6532
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6279)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6135)
            · exact ok_root_9_0_1_b2_b0
            · exact ok_root_9_0_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
            · exact ok_root_9_0_1_b2_b2
            · exact ok_root_9_0_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
            · exact ok_root_9_0_1_b2_b4
            · exact ok_root_9_0_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
            · exact ok_root_9_0_1_b2_b6
            · exact ok_root_9_0_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6308)
            · exact ok_root_9_0_1_b2_b8
            · exact ok_root_9_0_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_9_0_1_b2_b10
            · exact ok_root_9_0_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
            · exact ok_root_9_0_1_b2_b12
            · exact ok_root_9_0_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
            · exact ok_root_9_0_1_b2_b14
            · exact ok_root_9_0_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
            · exact ok_root_9_0_1_b2_b16
            · exact ok_root_9_0_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
            · exact ok_root_9_0_1_b2_b18
            · exact ok_root_9_0_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_9_0_1_b2_b20
            · exact ok_root_9_0_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6459)
            · exact ok_root_9_0_1_b2_b22
            · exact ok_root_9_0_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6461)
            · exact ok_root_9_0_1_b2_b24
            · exact ok_root_9_0_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
            · exact ok_root_9_0_1_b2_b26
            · exact ok_root_9_0_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6497)
            · exact ok_root_9_0_1_b2_b28
            · exact ok_root_9_0_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6531)
            · exact ok_root_9_0_1_b2_b30
            · exact ok_root_9_0_1_b2_b31

private theorem ok_root_9_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.l T4_0.r T5_1.r suffix6532 = some suffix6689 := by decide +kernel

private theorem ok_root_9_0_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.l suffix6690 = some suffix6723 := by decide +kernel

private theorem ok_root_9_0_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.r suffix6723 = some suffix6749 := by decide +kernel

private theorem ok_root_9_0_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.l suffix6749 = some suffix6782 := by decide +kernel

private theorem ok_root_9_0_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.r suffix6782 = some suffix6815 := by decide +kernel

private theorem ok_root_9_0_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.l suffix6815 = some suffix6816 := by decide +kernel

private theorem ok_root_9_0_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.r suffix6816 = some suffix6817 := by decide +kernel

private theorem ok_root_9_0_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.l suffix6817 = some suffix6832 := by decide +kernel

private theorem ok_root_9_0_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.r suffix6832 = some suffix6845 := by decide +kernel

private theorem ok_root_9_0_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.l suffix6845 = some suffix6878 := by decide +kernel

private theorem ok_root_9_0_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.r suffix6878 = some suffix6908 := by decide +kernel

private theorem ok_root_9_0_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.l suffix6908 = some suffix6941 := by decide +kernel

private theorem ok_root_9_0_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.r suffix6941 = some suffix6974 := by decide +kernel

private theorem ok_root_9_0_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.l suffix6974 = some suffix6975 := by decide +kernel

private theorem ok_root_9_0_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.r suffix6975 = some suffix6976 := by decide +kernel

private theorem ok_root_9_0_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.l suffix6976 = some suffix7008 := by decide +kernel

private theorem ok_root_9_0_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.r suffix7008 = some suffix7035 := by decide +kernel

private theorem ok_root_9_0_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.l suffix7035 = some suffix7061 := by decide +kernel

private theorem ok_root_9_0_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.l T5_1.l.r suffix7061 = some suffix7062 := by decide +kernel

private theorem ok_root_9_0_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.l suffix7062 = some suffix7092 := by decide +kernel

private theorem ok_root_9_0_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.l.r T5_1.l.r suffix7092 = some suffix7093 := by decide +kernel

private theorem ok_root_9_0_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.l suffix7093 = some suffix7094 := by decide +kernel

private theorem ok_root_9_0_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.l T5_1.l.r suffix7094 = some suffix7095 := by decide +kernel

private theorem ok_root_9_0_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.l suffix7095 = some suffix7096 := by decide +kernel

private theorem ok_root_9_0_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.l.r T5_1.l.r suffix7096 = some suffix7097 := by decide +kernel

private theorem ok_root_9_0_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.l suffix7097 = some suffix7130 := by decide +kernel

private theorem ok_root_9_0_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.l T5_1.l.r suffix7130 = some suffix7131 := by decide +kernel

private theorem ok_root_9_0_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.l suffix7131 = some suffix7164 := by decide +kernel

private theorem ok_root_9_0_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.l.r T5_1.l.r suffix7164 = some suffix7197 := by decide +kernel

private theorem ok_root_9_0_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.l suffix7197 = some suffix7198 := by decide +kernel

private theorem ok_root_9_0_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.l T5_1.l.r suffix7198 = some suffix7199 := by decide +kernel

private theorem ok_root_9_0_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.l suffix7199 = some suffix7226 := by decide +kernel

private theorem ok_root_9_0_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.l.r T5_1.l.r suffix7226 = some suffix7248 := by decide +kernel

private theorem ok_root_9_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_1.l suffix6689 = some suffix7248 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.r T4_0.l T5_1.l suffix6690 = some suffix7248
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7035)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
            · exact ok_root_9_0_1_b4_b0
            · exact ok_root_9_0_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6782)
            · exact ok_root_9_0_1_b4_b2
            · exact ok_root_9_0_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_9_0_1_b4_b4
            · exact ok_root_9_0_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6832)
            · exact ok_root_9_0_1_b4_b6
            · exact ok_root_9_0_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6878)
            · exact ok_root_9_0_1_b4_b8
            · exact ok_root_9_0_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
            · exact ok_root_9_0_1_b4_b10
            · exact ok_root_9_0_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
            · exact ok_root_9_0_1_b4_b12
            · exact ok_root_9_0_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7008)
            · exact ok_root_9_0_1_b4_b14
            · exact ok_root_9_0_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7097)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_9_0_1_b4_b16
            · exact ok_root_9_0_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7092)
            · exact ok_root_9_0_1_b4_b18
            · exact ok_root_9_0_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7094)
            · exact ok_root_9_0_1_b4_b20
            · exact ok_root_9_0_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7096)
            · exact ok_root_9_0_1_b4_b22
            · exact ok_root_9_0_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7197)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7130)
            · exact ok_root_9_0_1_b4_b24
            · exact ok_root_9_0_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_9_0_1_b4_b26
            · exact ok_root_9_0_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7198)
            · exact ok_root_9_0_1_b4_b28
            · exact ok_root_9_0_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7226)
            · exact ok_root_9_0_1_b4_b30
            · exact ok_root_9_0_1_b4_b31

private theorem ok_root_9_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_0.l T5_1.r suffix7248 = some suffix7265 := by decide +kernel

private theorem ok_root_9_0_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l suffix7266 = some suffix7299 := by decide +kernel

private theorem ok_root_9_0_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r suffix7299 = some suffix7332 := by decide +kernel

private theorem ok_root_9_0_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l suffix7332 = some suffix7344 := by decide +kernel

private theorem ok_root_9_0_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r suffix7344 = some suffix7364 := by decide +kernel

private theorem ok_root_9_0_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l suffix7364 = some suffix7375 := by decide +kernel

private theorem ok_root_9_0_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r suffix7375 = some suffix7397 := by decide +kernel

private theorem ok_root_9_0_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l suffix7397 = some suffix7398 := by decide +kernel

private theorem ok_root_9_0_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r suffix7398 = some suffix7404 := by decide +kernel

private theorem ok_root_9_0_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l suffix7404 = some suffix7437 := by decide +kernel

private theorem ok_root_9_0_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r suffix7437 = some suffix7470 := by decide +kernel

private theorem ok_root_9_0_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l suffix7470 = some suffix7495 := by decide +kernel

private theorem ok_root_9_0_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r suffix7495 = some suffix7528 := by decide +kernel

private theorem ok_root_9_0_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l suffix7528 = some suffix7559 := by decide +kernel

private theorem ok_root_9_0_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r suffix7559 = some suffix7592 := by decide +kernel

private theorem ok_root_9_0_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l suffix7592 = some suffix7602 := by decide +kernel

private theorem ok_root_9_0_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r suffix7602 = some suffix7630 := by decide +kernel

private theorem ok_root_9_0_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.l suffix7630 = some suffix7631 := by decide +kernel

private theorem ok_root_9_0_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.l T5_1.l.r suffix7631 = some suffix7632 := by decide +kernel

private theorem ok_root_9_0_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.l suffix7632 = some suffix7633 := by decide +kernel

private theorem ok_root_9_0_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.l T4_0.r.r T5_1.l.r suffix7633 = some suffix7634 := by decide +kernel

private theorem ok_root_9_0_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.l suffix7634 = some suffix7635 := by decide +kernel

private theorem ok_root_9_0_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.l T5_1.l.r suffix7635 = some suffix7636 := by decide +kernel

private theorem ok_root_9_0_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.l suffix7636 = some suffix7637 := by decide +kernel

private theorem ok_root_9_0_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.r.r T4_0.r.r T5_1.l.r suffix7637 = some suffix7638 := by decide +kernel

private theorem ok_root_9_0_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.l suffix7638 = some suffix7671 := by decide +kernel

private theorem ok_root_9_0_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.l T5_1.l.r suffix7671 = some suffix7704 := by decide +kernel

private theorem ok_root_9_0_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.l suffix7704 = some suffix7705 := by decide +kernel

private theorem ok_root_9_0_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.l T4_0.r.r T5_1.l.r suffix7705 = some suffix7706 := by decide +kernel

private theorem ok_root_9_0_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.l suffix7706 = some suffix7732 := by decide +kernel

private theorem ok_root_9_0_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.l T5_1.l.r suffix7732 = some suffix7762 := by decide +kernel

private theorem ok_root_9_0_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.l suffix7762 = some suffix7763 := by decide +kernel

private theorem ok_root_9_0_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.r.r T4_0.r.r T5_1.l.r suffix7763 = some suffix7781 := by decide +kernel

private theorem ok_root_9_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.l suffix7265 = some suffix7781 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.l suffix7266 = some suffix7781
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7630)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
            · exact ok_root_9_0_1_b6_b0
            · exact ok_root_9_0_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7344)
            · exact ok_root_9_0_1_b6_b2
            · exact ok_root_9_0_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
            · exact ok_root_9_0_1_b6_b4
            · exact ok_root_9_0_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
            · exact ok_root_9_0_1_b6_b6
            · exact ok_root_9_0_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7437)
            · exact ok_root_9_0_1_b6_b8
            · exact ok_root_9_0_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
            · exact ok_root_9_0_1_b6_b10
            · exact ok_root_9_0_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_9_0_1_b6_b12
            · exact ok_root_9_0_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
            · exact ok_root_9_0_1_b6_b14
            · exact ok_root_9_0_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7631)
            · exact ok_root_9_0_1_b6_b16
            · exact ok_root_9_0_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
            · exact ok_root_9_0_1_b6_b18
            · exact ok_root_9_0_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
            · exact ok_root_9_0_1_b6_b20
            · exact ok_root_9_0_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7637)
            · exact ok_root_9_0_1_b6_b22
            · exact ok_root_9_0_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7671)
            · exact ok_root_9_0_1_b6_b24
            · exact ok_root_9_0_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
            · exact ok_root_9_0_1_b6_b26
            · exact ok_root_9_0_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
            · exact ok_root_9_0_1_b6_b28
            · exact ok_root_9_0_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
            · exact ok_root_9_0_1_b6_b30
            · exact ok_root_9_0_1_b6_b31

private theorem ok_root_9_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_0.r T5_1.r suffix7781 = some suffix7974 := by decide +kernel

private theorem ok_root_9_0_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix7975 = some suffix8008 := by decide +kernel

private theorem ok_root_9_0_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix8008 = some suffix8009 := by decide +kernel

private theorem ok_root_9_0_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix8009 = some suffix8038 := by decide +kernel

private theorem ok_root_9_0_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix8038 = some suffix8039 := by decide +kernel

private theorem ok_root_9_0_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix8039 = some suffix8072 := by decide +kernel

private theorem ok_root_9_0_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix8072 = some suffix8073 := by decide +kernel

private theorem ok_root_9_0_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix8073 = some suffix8106 := by decide +kernel

private theorem ok_root_9_0_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix8106 = some suffix8139 := by decide +kernel

private theorem ok_root_9_0_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix8139 = some suffix8140 := by decide +kernel

private theorem ok_root_9_0_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix8140 = some suffix8141 := by decide +kernel

private theorem ok_root_9_0_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix8141 = some suffix8142 := by decide +kernel

private theorem ok_root_9_0_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix8142 = some suffix8143 := by decide +kernel

private theorem ok_root_9_0_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix8143 = some suffix8144 := by decide +kernel

private theorem ok_root_9_0_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix8144 = some suffix8145 := by decide +kernel

private theorem ok_root_9_0_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix8145 = some suffix8164 := by decide +kernel

private theorem ok_root_9_0_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix8164 = some suffix8165 := by decide +kernel

private theorem ok_root_9_0_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix8165 = some suffix8198 := by decide +kernel

private theorem ok_root_9_0_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix8198 = some suffix8199 := by decide +kernel

private theorem ok_root_9_0_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix8199 = some suffix8229 := by decide +kernel

private theorem ok_root_9_0_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix8229 = some suffix8230 := by decide +kernel

private theorem ok_root_9_0_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix8230 = some suffix8263 := by decide +kernel

private theorem ok_root_9_0_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix8263 = some suffix8264 := by decide +kernel

private theorem ok_root_9_0_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix8264 = some suffix8297 := by decide +kernel

private theorem ok_root_9_0_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix8297 = some suffix8330 := by decide +kernel

private theorem ok_root_9_0_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix8330 = some suffix8331 := by decide +kernel

private theorem ok_root_9_0_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix8331 = some suffix8332 := by decide +kernel

private theorem ok_root_9_0_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix8332 = some suffix8333 := by decide +kernel

private theorem ok_root_9_0_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix8333 = some suffix8334 := by decide +kernel

private theorem ok_root_9_0_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix8334 = some suffix8360 := by decide +kernel

private theorem ok_root_9_0_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix8360 = some suffix8361 := by decide +kernel

private theorem ok_root_9_0_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix8361 = some suffix8388 := by decide +kernel

private theorem ok_root_9_0_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix8388 = some suffix8389 := by decide +kernel

private theorem ok_root_9_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_1.l suffix7974 = some suffix8389 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.l T4_0.l T5_1.l suffix7975 = some suffix8389
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8008)
            · exact ok_root_9_0_1_b8_b0
            · exact ok_root_9_0_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_0_1_b8_b2
            · exact ok_root_9_0_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
            · exact ok_root_9_0_1_b8_b4
            · exact ok_root_9_0_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_9_0_1_b8_b6
            · exact ok_root_9_0_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
            · exact ok_root_9_0_1_b8_b8
            · exact ok_root_9_0_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8142)
            · exact ok_root_9_0_1_b8_b10
            · exact ok_root_9_0_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8144)
            · exact ok_root_9_0_1_b8_b12
            · exact ok_root_9_0_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
            · exact ok_root_9_0_1_b8_b14
            · exact ok_root_9_0_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_9_0_1_b8_b16
            · exact ok_root_9_0_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
            · exact ok_root_9_0_1_b8_b18
            · exact ok_root_9_0_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
            · exact ok_root_9_0_1_b8_b20
            · exact ok_root_9_0_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8297)
            · exact ok_root_9_0_1_b8_b22
            · exact ok_root_9_0_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8331)
            · exact ok_root_9_0_1_b8_b24
            · exact ok_root_9_0_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
            · exact ok_root_9_0_1_b8_b26
            · exact ok_root_9_0_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8360)
            · exact ok_root_9_0_1_b8_b28
            · exact ok_root_9_0_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
            · exact ok_root_9_0_1_b8_b30
            · exact ok_root_9_0_1_b8_b31

private theorem ok_root_9_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.l T4_0.l T5_1.r suffix8389 = some suffix8408 := by decide +kernel

private theorem ok_root_9_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.l T4_0.r T5_1.l suffix8408 = some suffix8513 := by decide +kernel

private theorem ok_root_9_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.l T4_0.r T5_1.r suffix8513 = some suffix8529 := by decide +kernel

private theorem ok_root_9_0_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.l.l T5_1.l.l suffix8530 = some suffix8563 := by decide +kernel

private theorem ok_root_9_0_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.l.l T5_1.l.r suffix8563 = some suffix8564 := by decide +kernel

private theorem ok_root_9_0_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.l.r T5_1.l.l suffix8564 = some suffix8597 := by decide +kernel

private theorem ok_root_9_0_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.l.r T5_1.l.r suffix8597 = some suffix8630 := by decide +kernel

private theorem ok_root_9_0_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.l.l T5_1.l.l suffix8630 = some suffix8631 := by decide +kernel

private theorem ok_root_9_0_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.l.l T5_1.l.r suffix8631 = some suffix8632 := by decide +kernel

private theorem ok_root_9_0_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.l.r T5_1.l.l suffix8632 = some suffix8663 := by decide +kernel

private theorem ok_root_9_0_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.l.r T5_1.l.r suffix8663 = some suffix8689 := by decide +kernel

private theorem ok_root_9_0_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.l.l T5_1.l.l suffix8689 = some suffix8690 := by decide +kernel

private theorem ok_root_9_0_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.l.l T5_1.l.r suffix8690 = some suffix8691 := by decide +kernel

private theorem ok_root_9_0_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.l.r T5_1.l.l suffix8691 = some suffix8716 := by decide +kernel

private theorem ok_root_9_0_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.l.r T5_1.l.r suffix8716 = some suffix8717 := by decide +kernel

private theorem ok_root_9_0_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.l.l T5_1.l.l suffix8717 = some suffix8718 := by decide +kernel

private theorem ok_root_9_0_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.l.l T5_1.l.r suffix8718 = some suffix8719 := by decide +kernel

private theorem ok_root_9_0_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.l.r T5_1.l.l suffix8719 = some suffix8720 := by decide +kernel

private theorem ok_root_9_0_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.l.r T5_1.l.r suffix8720 = some suffix8721 := by decide +kernel

private theorem ok_root_9_0_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.l.l T5_1.l.l suffix8721 = some suffix8754 := by decide +kernel

private theorem ok_root_9_0_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.l.l T5_1.l.r suffix8754 = some suffix8755 := by decide +kernel

private theorem ok_root_9_0_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.l.r T5_1.l.l suffix8755 = some suffix8788 := by decide +kernel

private theorem ok_root_9_0_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.l.r T5_1.l.r suffix8788 = some suffix8821 := by decide +kernel

private theorem ok_root_9_0_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.l.l T5_1.l.l suffix8821 = some suffix8822 := by decide +kernel

private theorem ok_root_9_0_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.l.l T5_1.l.r suffix8822 = some suffix8823 := by decide +kernel

private theorem ok_root_9_0_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.l.r T5_1.l.l suffix8823 = some suffix8856 := by decide +kernel

private theorem ok_root_9_0_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.l.r T5_1.l.r suffix8856 = some suffix8886 := by decide +kernel

private theorem ok_root_9_0_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.l.l T5_1.l.l suffix8886 = some suffix8906 := by decide +kernel

private theorem ok_root_9_0_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.l.l T5_1.l.r suffix8906 = some suffix8907 := by decide +kernel

private theorem ok_root_9_0_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.l.r T5_1.l.l suffix8907 = some suffix8940 := by decide +kernel

private theorem ok_root_9_0_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.l.r T5_1.l.r suffix8940 = some suffix8941 := by decide +kernel

private theorem ok_root_9_0_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.l.l T5_1.l.l suffix8941 = some suffix8942 := by decide +kernel

private theorem ok_root_9_0_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.l.l T5_1.l.r suffix8942 = some suffix8943 := by decide +kernel

private theorem ok_root_9_0_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.l.r T5_1.l.l suffix8943 = some suffix8971 := by decide +kernel

private theorem ok_root_9_0_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.l.r T5_1.l.r suffix8971 = some suffix8989 := by decide +kernel

private theorem ok_root_9_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.r T4_0.l T5_1.l suffix8529 = some suffix8989 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.r T4_0.l T5_1.l suffix8530 = some suffix8989
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8563)
            · exact ok_root_9_0_1_b12_b0
            · exact ok_root_9_0_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
            · exact ok_root_9_0_1_b12_b2
            · exact ok_root_9_0_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8631)
            · exact ok_root_9_0_1_b12_b4
            · exact ok_root_9_0_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
            · exact ok_root_9_0_1_b12_b6
            · exact ok_root_9_0_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8690)
            · exact ok_root_9_0_1_b12_b8
            · exact ok_root_9_0_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8716)
            · exact ok_root_9_0_1_b12_b10
            · exact ok_root_9_0_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
            · exact ok_root_9_0_1_b12_b12
            · exact ok_root_9_0_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8720)
            · exact ok_root_9_0_1_b12_b14
            · exact ok_root_9_0_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8754)
            · exact ok_root_9_0_1_b12_b16
            · exact ok_root_9_0_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
            · exact ok_root_9_0_1_b12_b18
            · exact ok_root_9_0_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8822)
            · exact ok_root_9_0_1_b12_b20
            · exact ok_root_9_0_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8856)
            · exact ok_root_9_0_1_b12_b22
            · exact ok_root_9_0_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
            · exact ok_root_9_0_1_b12_b24
            · exact ok_root_9_0_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8940)
            · exact ok_root_9_0_1_b12_b26
            · exact ok_root_9_0_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8942)
            · exact ok_root_9_0_1_b12_b28
            · exact ok_root_9_0_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8971)
            · exact ok_root_9_0_1_b12_b30
            · exact ok_root_9_0_1_b12_b31

private theorem ok_root_9_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.r T4_0.l T5_1.r suffix8989 = some suffix9006 := by decide +kernel

private theorem ok_root_9_0_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.r.l T5_1.l.l suffix9007 = some suffix9040 := by decide +kernel

private theorem ok_root_9_0_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.r.l T5_1.l.r suffix9040 = some suffix9073 := by decide +kernel

private theorem ok_root_9_0_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.r.r T5_1.l.l suffix9073 = some suffix9087 := by decide +kernel

private theorem ok_root_9_0_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.l T4_0.r.r T5_1.l.r suffix9087 = some suffix9113 := by decide +kernel

private theorem ok_root_9_0_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.r.l T5_1.l.l suffix9113 = some suffix9145 := by decide +kernel

private theorem ok_root_9_0_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.r.l T5_1.l.r suffix9145 = some suffix9178 := by decide +kernel

private theorem ok_root_9_0_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.r.r T5_1.l.l suffix9178 = some suffix9192 := by decide +kernel

private theorem ok_root_9_0_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.l T3_9.r.r T4_0.r.r T5_1.l.r suffix9192 = some suffix9224 := by decide +kernel

private theorem ok_root_9_0_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.r.l T5_1.l.l suffix9224 = some suffix9238 := by decide +kernel

private theorem ok_root_9_0_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.r.l T5_1.l.r suffix9238 = some suffix9239 := by decide +kernel

private theorem ok_root_9_0_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.r.r T5_1.l.l suffix9239 = some suffix9240 := by decide +kernel

private theorem ok_root_9_0_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.l T4_0.r.r T5_1.l.r suffix9240 = some suffix9241 := by decide +kernel

private theorem ok_root_9_0_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.r.l T5_1.l.l suffix9241 = some suffix9255 := by decide +kernel

private theorem ok_root_9_0_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.r.l T5_1.l.r suffix9255 = some suffix9256 := by decide +kernel

private theorem ok_root_9_0_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.r.r T5_1.l.l suffix9256 = some suffix9257 := by decide +kernel

private theorem ok_root_9_0_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.r.r T3_9.r.r T4_0.r.r T5_1.l.r suffix9257 = some suffix9258 := by decide +kernel

private theorem ok_root_9_0_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.r.l T5_1.l.l suffix9258 = some suffix9291 := by decide +kernel

private theorem ok_root_9_0_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.r.l T5_1.l.r suffix9291 = some suffix9324 := by decide +kernel

private theorem ok_root_9_0_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.r.r T5_1.l.l suffix9324 = some suffix9325 := by decide +kernel

private theorem ok_root_9_0_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.l T4_0.r.r T5_1.l.r suffix9325 = some suffix9355 := by decide +kernel

private theorem ok_root_9_0_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.r.l T5_1.l.l suffix9355 = some suffix9388 := by decide +kernel

private theorem ok_root_9_0_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.r.l T5_1.l.r suffix9388 = some suffix9421 := by decide +kernel

private theorem ok_root_9_0_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.r.r T5_1.l.l suffix9421 = some suffix9422 := by decide +kernel

private theorem ok_root_9_0_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.l T3_9.r.r T4_0.r.r T5_1.l.r suffix9422 = some suffix9455 := by decide +kernel

private theorem ok_root_9_0_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.r.l T5_1.l.l suffix9455 = some suffix9481 := by decide +kernel

private theorem ok_root_9_0_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.r.l T5_1.l.r suffix9481 = some suffix9511 := by decide +kernel

private theorem ok_root_9_0_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.r.r T5_1.l.l suffix9511 = some suffix9512 := by decide +kernel

private theorem ok_root_9_0_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.l T4_0.r.r T5_1.l.r suffix9512 = some suffix9513 := by decide +kernel

private theorem ok_root_9_0_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.r.l T5_1.l.l suffix9513 = some suffix9545 := by decide +kernel

private theorem ok_root_9_0_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.r.l T5_1.l.r suffix9545 = some suffix9578 := by decide +kernel

private theorem ok_root_9_0_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.r.r T5_1.l.l suffix9578 = some suffix9579 := by decide +kernel

private theorem ok_root_9_0_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.r.r T3_9.r.r T4_0.r.r T5_1.l.r suffix9579 = some suffix9603 := by decide +kernel

private theorem ok_root_9_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.r T4_0.r T5_1.l suffix9006 = some suffix9603 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.r T4_0.r T5_1.l suffix9007 = some suffix9603
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9040)
            · exact ok_root_9_0_1_b14_b0
            · exact ok_root_9_0_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
            · exact ok_root_9_0_1_b14_b2
            · exact ok_root_9_0_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9145)
            · exact ok_root_9_0_1_b14_b4
            · exact ok_root_9_0_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
            · exact ok_root_9_0_1_b14_b6
            · exact ok_root_9_0_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9241)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9238)
            · exact ok_root_9_0_1_b14_b8
            · exact ok_root_9_0_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9240)
            · exact ok_root_9_0_1_b14_b10
            · exact ok_root_9_0_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9255)
            · exact ok_root_9_0_1_b14_b12
            · exact ok_root_9_0_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
            · exact ok_root_9_0_1_b14_b14
            · exact ok_root_9_0_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9291)
            · exact ok_root_9_0_1_b14_b16
            · exact ok_root_9_0_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9325)
            · exact ok_root_9_0_1_b14_b18
            · exact ok_root_9_0_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
            · exact ok_root_9_0_1_b14_b20
            · exact ok_root_9_0_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9422)
            · exact ok_root_9_0_1_b14_b22
            · exact ok_root_9_0_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9481)
            · exact ok_root_9_0_1_b14_b24
            · exact ok_root_9_0_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9512)
            · exact ok_root_9_0_1_b14_b26
            · exact ok_root_9_0_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9545)
            · exact ok_root_9_0_1_b14_b28
            · exact ok_root_9_0_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9579)
            · exact ok_root_9_0_1_b14_b30
            · exact ok_root_9_0_1_b14_b31

private theorem ok_root_9_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.r T4_0.r T5_1.r suffix9603 = some suffix9663 := by decide +kernel

private theorem ok_root_9_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_1.l suffix9663 = some suffix9759 := by decide +kernel

private theorem ok_root_9_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_0.l T5_1.r suffix9759 = some suffix9760 := by decide +kernel

private theorem ok_root_9_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_1.l suffix9760 = some suffix9779 := by decide +kernel

private theorem ok_root_9_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_0.r T5_1.r suffix9779 = some suffix9780 := by decide +kernel

private theorem ok_root_9_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_1.l suffix9780 = some suffix9797 := by decide +kernel

private theorem ok_root_9_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_0.l T5_1.r suffix9797 = some suffix9798 := by decide +kernel

private theorem ok_root_9_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_1.l suffix9798 = some suffix9815 := by decide +kernel

private theorem ok_root_9_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_0.r T5_1.r suffix9815 = some suffix9816 := by decide +kernel

private theorem ok_root_9_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_1.l suffix9816 = some suffix9938 := by decide +kernel

private theorem ok_root_9_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_0.l T5_1.r suffix9938 = some suffix9939 := by decide +kernel

private theorem ok_root_9_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_1.l suffix9939 = some suffix9955 := by decide +kernel

private theorem ok_root_9_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_0.r T5_1.r suffix9955 = some suffix9956 := by decide +kernel

private theorem ok_root_9_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_1.l suffix9956 = some suffix10092 := by decide +kernel

private theorem ok_root_9_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_0.l T5_1.r suffix10092 = some suffix10093 := by decide +kernel

private theorem ok_root_9_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_1.l suffix10093 = some suffix10126 := by decide +kernel

private theorem ok_root_9_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_0.r T5_1.r suffix10126 = some suffix10127 := by decide +kernel

private theorem ok_root_9_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_0.v).add T5_1.v) T1_9 T2_4 T3_9 T4_0 T5_1 suffix5139 = some suffix10127 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_9 T4_0 T5_1 suffix5140 = some suffix10127
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_9_0_1_b0
            · exact ok_root_9_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6532)
            · exact ok_root_9_0_1_b2
            · exact ok_root_9_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
            · exact ok_root_9_0_1_b4
            · exact ok_root_9_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
            · exact ok_root_9_0_1_b6
            · exact ok_root_9_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_9_0_1_b8
            · exact ok_root_9_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
            · exact ok_root_9_0_1_b10
            · exact ok_root_9_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8989)
            · exact ok_root_9_0_1_b12
            · exact ok_root_9_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_9_0_1_b14
            · exact ok_root_9_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9759)
            · exact ok_root_9_0_1_b16
            · exact ok_root_9_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_9_0_1_b18
            · exact ok_root_9_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9797)
            · exact ok_root_9_0_1_b20
            · exact ok_root_9_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
            · exact ok_root_9_0_1_b22
            · exact ok_root_9_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
            · exact ok_root_9_0_1_b24
            · exact ok_root_9_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_9_0_1_b26
            · exact ok_root_9_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
            · exact ok_root_9_0_1_b28
            · exact ok_root_9_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10126)
            · exact ok_root_9_0_1_b30
            · exact ok_root_9_0_1_b31

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix10127 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_4 : run_root_9_0 T5_4 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix10140 = some suffix10140 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3174 = some suffix10141 := by
  have h12 : allH [] run_root_9_0 suffix10141 = some suffix10141 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

private theorem ok_root_9_1 : run_root_9 T4_1 suffix10141 = some suffix10228 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix10228 = some suffix10230 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix10230 = some suffix10230 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix10230 = some suffix10230 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix10230 = some suffix10232 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix10232 = some suffix10232 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix10232 = some suffix10232 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix10232 = some suffix10232 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix10232 = some suffix10232 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix10232 = some suffix10236 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_11.v).add v.v) T1_9 T2_4 T3_9 T4_11 v

private theorem ok_root_9_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_0.l suffix10237 = some suffix10248 := by decide +kernel

private theorem ok_root_9_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_0.r suffix10248 = some suffix10266 := by decide +kernel

private theorem ok_root_9_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.l suffix10266 = some suffix10288 := by decide +kernel

private theorem ok_root_9_11_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l suffix10289 = some suffix10322 := by decide +kernel

private theorem ok_root_9_11_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r suffix10322 = some suffix10355 := by decide +kernel

private theorem ok_root_9_11_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l suffix10355 = some suffix10388 := by decide +kernel

private theorem ok_root_9_11_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r suffix10388 = some suffix10421 := by decide +kernel

private theorem ok_root_9_11_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l suffix10421 = some suffix10422 := by decide +kernel

private theorem ok_root_9_11_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r suffix10422 = some suffix10423 := by decide +kernel

private theorem ok_root_9_11_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l suffix10423 = some suffix10456 := by decide +kernel

private theorem ok_root_9_11_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r suffix10456 = some suffix10489 := by decide +kernel

private theorem ok_root_9_11_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l suffix10489 = some suffix10522 := by decide +kernel

private theorem ok_root_9_11_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r suffix10522 = some suffix10555 := by decide +kernel

private theorem ok_root_9_11_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l suffix10555 = some suffix10588 := by decide +kernel

private theorem ok_root_9_11_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r suffix10588 = some suffix10621 := by decide +kernel

private theorem ok_root_9_11_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l suffix10621 = some suffix10622 := by decide +kernel

private theorem ok_root_9_11_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r suffix10622 = some suffix10623 := by decide +kernel

private theorem ok_root_9_11_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l suffix10623 = some suffix10656 := by decide +kernel

private theorem ok_root_9_11_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r suffix10656 = some suffix10689 := by decide +kernel

private theorem ok_root_9_11_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.l suffix10689 = some suffix10721 := by decide +kernel

private theorem ok_root_9_11_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_0.r.r suffix10721 = some suffix10754 := by decide +kernel

private theorem ok_root_9_11_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.l suffix10754 = some suffix10787 := by decide +kernel

private theorem ok_root_9_11_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_0.r.r suffix10787 = some suffix10820 := by decide +kernel

private theorem ok_root_9_11_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.l suffix10820 = some suffix10821 := by decide +kernel

private theorem ok_root_9_11_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_0.r.r suffix10821 = some suffix10822 := by decide +kernel

private theorem ok_root_9_11_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.l suffix10822 = some suffix10843 := by decide +kernel

private theorem ok_root_9_11_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_0.r.r suffix10843 = some suffix10874 := by decide +kernel

private theorem ok_root_9_11_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.l suffix10874 = some suffix10907 := by decide +kernel

private theorem ok_root_9_11_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_0.r.r suffix10907 = some suffix10940 := by decide +kernel

private theorem ok_root_9_11_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.l suffix10940 = some suffix10973 := by decide +kernel

private theorem ok_root_9_11_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_0.r.r suffix10973 = some suffix11006 := by decide +kernel

private theorem ok_root_9_11_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.l suffix11006 = some suffix11027 := by decide +kernel

private theorem ok_root_9_11_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_0.r.r suffix11027 = some suffix11050 := by decide +kernel

private theorem ok_root_9_11_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.l suffix11050 = some suffix11081 := by decide +kernel

private theorem ok_root_9_11_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_0.r.r suffix11081 = some suffix11114 := by decide +kernel

private theorem ok_root_9_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.r suffix10288 = some suffix11114 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_11.r T5_0.r suffix10289 = some suffix11114
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10689)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10489)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10322)
            · exact ok_root_9_11_0_b3_b0
            · exact ok_root_9_11_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
            · exact ok_root_9_11_0_b3_b2
            · exact ok_root_9_11_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_9_11_0_b3_b4
            · exact ok_root_9_11_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10456)
            · exact ok_root_9_11_0_b3_b6
            · exact ok_root_9_11_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10522)
            · exact ok_root_9_11_0_b3_b8
            · exact ok_root_9_11_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10588)
            · exact ok_root_9_11_0_b3_b10
            · exact ok_root_9_11_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10622)
            · exact ok_root_9_11_0_b3_b12
            · exact ok_root_9_11_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10656)
            · exact ok_root_9_11_0_b3_b14
            · exact ok_root_9_11_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10721)
            · exact ok_root_9_11_0_b3_b16
            · exact ok_root_9_11_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
            · exact ok_root_9_11_0_b3_b18
            · exact ok_root_9_11_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10821)
            · exact ok_root_9_11_0_b3_b20
            · exact ok_root_9_11_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10843)
            · exact ok_root_9_11_0_b3_b22
            · exact ok_root_9_11_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10907)
            · exact ok_root_9_11_0_b3_b24
            · exact ok_root_9_11_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10973)
            · exact ok_root_9_11_0_b3_b26
            · exact ok_root_9_11_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11027)
            · exact ok_root_9_11_0_b3_b28
            · exact ok_root_9_11_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
            · exact ok_root_9_11_0_b3_b30
            · exact ok_root_9_11_0_b3_b31

private theorem ok_root_9_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_0.l suffix11114 = some suffix11115 := by decide +kernel

private theorem ok_root_9_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_0.r suffix11115 = some suffix11116 := by decide +kernel

private theorem ok_root_9_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_0.l suffix11116 = some suffix11117 := by decide +kernel

private theorem ok_root_9_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_0.r suffix11117 = some suffix11186 := by decide +kernel

private theorem ok_root_9_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_0.l suffix11186 = some suffix11187 := by decide +kernel

private theorem ok_root_9_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_0.r suffix11187 = some suffix11193 := by decide +kernel

private theorem ok_root_9_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.l suffix11193 = some suffix11202 := by decide +kernel

private theorem ok_root_9_11_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix11203 = some suffix11217 := by decide +kernel

private theorem ok_root_9_11_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix11217 = some suffix11236 := by decide +kernel

private theorem ok_root_9_11_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix11236 = some suffix11259 := by decide +kernel

private theorem ok_root_9_11_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix11259 = some suffix11292 := by decide +kernel

private theorem ok_root_9_11_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix11292 = some suffix11293 := by decide +kernel

private theorem ok_root_9_11_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix11293 = some suffix11294 := by decide +kernel

private theorem ok_root_9_11_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix11294 = some suffix11316 := by decide +kernel

private theorem ok_root_9_11_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix11316 = some suffix11347 := by decide +kernel

private theorem ok_root_9_11_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix11347 = some suffix11347 := by decide +kernel

private theorem ok_root_9_11_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix11347 = some suffix11348 := by decide +kernel

private theorem ok_root_9_11_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix11348 = some suffix11349 := by decide +kernel

private theorem ok_root_9_11_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix11349 = some suffix11350 := by decide +kernel

private theorem ok_root_9_11_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix11350 = some suffix11350 := by decide +kernel

private theorem ok_root_9_11_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix11350 = some suffix11350 := by decide +kernel

private theorem ok_root_9_11_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix11350 = some suffix11351 := by decide +kernel

private theorem ok_root_9_11_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix11351 = some suffix11352 := by decide +kernel

private theorem ok_root_9_11_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix11352 = some suffix11371 := by decide +kernel

private theorem ok_root_9_11_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix11371 = some suffix11391 := by decide +kernel

private theorem ok_root_9_11_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix11391 = some suffix11418 := by decide +kernel

private theorem ok_root_9_11_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix11418 = some suffix11451 := by decide +kernel

private theorem ok_root_9_11_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix11451 = some suffix11452 := by decide +kernel

private theorem ok_root_9_11_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix11452 = some suffix11453 := by decide +kernel

private theorem ok_root_9_11_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix11453 = some suffix11483 := by decide +kernel

private theorem ok_root_9_11_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix11483 = some suffix11516 := by decide +kernel

private theorem ok_root_9_11_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix11516 = some suffix11517 := by decide +kernel

private theorem ok_root_9_11_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix11517 = some suffix11518 := by decide +kernel

private theorem ok_root_9_11_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix11518 = some suffix11519 := by decide +kernel

private theorem ok_root_9_11_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix11519 = some suffix11520 := by decide +kernel

private theorem ok_root_9_11_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix11520 = some suffix11521 := by decide +kernel

private theorem ok_root_9_11_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix11521 = some suffix11522 := by decide +kernel

private theorem ok_root_9_11_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix11522 = some suffix11523 := by decide +kernel

private theorem ok_root_9_11_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix11523 = some suffix11524 := by decide +kernel

private theorem ok_root_9_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.r suffix11202 = some suffix11524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.r suffix11203 = some suffix11524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11352)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11217)
            · exact ok_root_9_11_0_b11_b0
            · exact ok_root_9_11_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11259)
            · exact ok_root_9_11_0_b11_b2
            · exact ok_root_9_11_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
            · exact ok_root_9_11_0_b11_b4
            · exact ok_root_9_11_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11316)
            · exact ok_root_9_11_0_b11_b6
            · exact ok_root_9_11_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11347)
            · exact ok_root_9_11_0_b11_b8
            · exact ok_root_9_11_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11349)
            · exact ok_root_9_11_0_b11_b10
            · exact ok_root_9_11_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
            · exact ok_root_9_11_0_b11_b12
            · exact ok_root_9_11_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_9_11_0_b11_b14
            · exact ok_root_9_11_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11516)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
            · exact ok_root_9_11_0_b11_b16
            · exact ok_root_9_11_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11418)
            · exact ok_root_9_11_0_b11_b18
            · exact ok_root_9_11_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11452)
            · exact ok_root_9_11_0_b11_b20
            · exact ok_root_9_11_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11483)
            · exact ok_root_9_11_0_b11_b22
            · exact ok_root_9_11_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11517)
            · exact ok_root_9_11_0_b11_b24
            · exact ok_root_9_11_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11519)
            · exact ok_root_9_11_0_b11_b26
            · exact ok_root_9_11_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11521)
            · exact ok_root_9_11_0_b11_b28
            · exact ok_root_9_11_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11523)
            · exact ok_root_9_11_0_b11_b30
            · exact ok_root_9_11_0_b11_b31

private theorem ok_root_9_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_0.l suffix11524 = some suffix11525 := by decide +kernel

private theorem ok_root_9_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_0.r suffix11525 = some suffix11526 := by decide +kernel

private theorem ok_root_9_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_0.l suffix11526 = some suffix11527 := by decide +kernel

private theorem ok_root_9_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_0.r suffix11527 = some suffix11568 := by decide +kernel

private theorem ok_root_9_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_0.l suffix11568 = some suffix11570 := by decide +kernel

private theorem ok_root_9_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_0.r suffix11570 = some suffix11575 := by decide +kernel

private theorem ok_root_9_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_0.l suffix11575 = some suffix11582 := by decide +kernel

private theorem ok_root_9_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_0.r suffix11582 = some suffix11791 := by decide +kernel

private theorem ok_root_9_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_0.l suffix11791 = some suffix11791 := by decide +kernel

private theorem ok_root_9_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_0.r suffix11791 = some suffix11791 := by decide +kernel

private theorem ok_root_9_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_0.l suffix11791 = some suffix11792 := by decide +kernel

private theorem ok_root_9_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_0.r suffix11792 = some suffix11797 := by decide +kernel

private theorem ok_root_9_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_0.l suffix11797 = some suffix11798 := by decide +kernel

private theorem ok_root_9_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_0.r suffix11798 = some suffix11799 := by decide +kernel

private theorem ok_root_9_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_0.l suffix11799 = some suffix11800 := by decide +kernel

private theorem ok_root_9_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_0.r suffix11800 = some suffix11906 := by decide +kernel

private theorem ok_root_9_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_0.l suffix11906 = some suffix11907 := by decide +kernel

private theorem ok_root_9_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_0.r suffix11907 = some suffix11908 := by decide +kernel

private theorem ok_root_9_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_0.l suffix11908 = some suffix11909 := by decide +kernel

private theorem ok_root_9_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_0.r suffix11909 = some suffix11920 := by decide +kernel

private theorem ok_root_9_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_11.v).add T5_0.v) T1_9 T2_4 T3_9 T4_11 T5_0 suffix10236 = some suffix11920 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_9 T4_11 T5_0 suffix10237 = some suffix11920
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
            · exact ok_root_9_11_0_b0
            · exact ok_root_9_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
            · exact ok_root_9_11_0_b2
            · exact ok_root_9_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11115)
            · exact ok_root_9_11_0_b4
            · exact ok_root_9_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11117)
            · exact ok_root_9_11_0_b6
            · exact ok_root_9_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11187)
            · exact ok_root_9_11_0_b8
            · exact ok_root_9_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11202)
            · exact ok_root_9_11_0_b10
            · exact ok_root_9_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11525)
            · exact ok_root_9_11_0_b12
            · exact ok_root_9_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
            · exact ok_root_9_11_0_b14
            · exact ok_root_9_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11797)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
            · exact ok_root_9_11_0_b16
            · exact ok_root_9_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11582)
            · exact ok_root_9_11_0_b18
            · exact ok_root_9_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
            · exact ok_root_9_11_0_b20
            · exact ok_root_9_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11792)
            · exact ok_root_9_11_0_b22
            · exact ok_root_9_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11798)
            · exact ok_root_9_11_0_b24
            · exact ok_root_9_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_9_11_0_b26
            · exact ok_root_9_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
            · exact ok_root_9_11_0_b28
            · exact ok_root_9_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11909)
            · exact ok_root_9_11_0_b30
            · exact ok_root_9_11_0_b31

private theorem ok_root_9_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_1.l suffix11921 = some suffix11922 := by decide +kernel

private theorem ok_root_9_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_1.r suffix11922 = some suffix11922 := by decide +kernel

private theorem ok_root_9_11_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.l suffix11923 = some suffix11955 := by decide +kernel

private theorem ok_root_9_11_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.r suffix11955 = some suffix11956 := by decide +kernel

private theorem ok_root_9_11_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.l suffix11956 = some suffix11989 := by decide +kernel

private theorem ok_root_9_11_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.r suffix11989 = some suffix12022 := by decide +kernel

private theorem ok_root_9_11_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12022 = some suffix12023 := by decide +kernel

private theorem ok_root_9_11_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12023 = some suffix12024 := by decide +kernel

private theorem ok_root_9_11_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12024 = some suffix12057 := by decide +kernel

private theorem ok_root_9_11_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_1.l.r suffix12057 = some suffix12058 := by decide +kernel

private theorem ok_root_9_11_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_1.l.l suffix12058 = some suffix12059 := by decide +kernel

private theorem ok_root_9_11_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.l T5_1.l.r suffix12059 = some suffix12060 := by decide +kernel

private theorem ok_root_9_11_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_1.l.l suffix12060 = some suffix12093 := by decide +kernel

private theorem ok_root_9_11_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.l T4_11.r.r T5_1.l.r suffix12093 = some suffix12094 := by decide +kernel

private theorem ok_root_9_11_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_1.l.l suffix12094 = some suffix12095 := by decide +kernel

private theorem ok_root_9_11_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.l T5_1.l.r suffix12095 = some suffix12096 := by decide +kernel

private theorem ok_root_9_11_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_1.l.l suffix12096 = some suffix12129 := by decide +kernel

private theorem ok_root_9_11_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_9.l.r T4_11.r.r T5_1.l.r suffix12129 = some suffix12130 := by decide +kernel

private theorem ok_root_9_11_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.l suffix12130 = some suffix12131 := by decide +kernel

private theorem ok_root_9_11_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.r suffix12131 = some suffix12132 := by decide +kernel

private theorem ok_root_9_11_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.l suffix12132 = some suffix12165 := by decide +kernel

private theorem ok_root_9_11_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.r suffix12165 = some suffix12166 := by decide +kernel

private theorem ok_root_9_11_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12166 = some suffix12167 := by decide +kernel

private theorem ok_root_9_11_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12167 = some suffix12167 := by decide +kernel

private theorem ok_root_9_11_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12167 = some suffix12198 := by decide +kernel

private theorem ok_root_9_11_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_9.l.r T4_11.r.r T5_1.l.r suffix12198 = some suffix12199 := by decide +kernel

private theorem ok_root_9_11_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_1.l.l suffix12199 = some suffix12200 := by decide +kernel

private theorem ok_root_9_11_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.l T5_1.l.r suffix12200 = some suffix12201 := by decide +kernel

private theorem ok_root_9_11_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_1.l.l suffix12201 = some suffix12234 := by decide +kernel

private theorem ok_root_9_11_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.l T4_11.r.r T5_1.l.r suffix12234 = some suffix12235 := by decide +kernel

private theorem ok_root_9_11_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_1.l.l suffix12235 = some suffix12236 := by decide +kernel

private theorem ok_root_9_11_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.l T5_1.l.r suffix12236 = some suffix12237 := by decide +kernel

private theorem ok_root_9_11_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_1.l.l suffix12237 = some suffix12270 := by decide +kernel

private theorem ok_root_9_11_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_9.l.r T4_11.r.r T5_1.l.r suffix12270 = some suffix12271 := by decide +kernel

private theorem ok_root_9_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_1.l suffix11922 = some suffix12271 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_9.l T4_11.r T5_1.l suffix11923 = some suffix12271
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12130)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_9_11_1_b2_b0
            · exact ok_root_9_11_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11989)
            · exact ok_root_9_11_1_b2_b2
            · exact ok_root_9_11_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12023)
            · exact ok_root_9_11_1_b2_b4
            · exact ok_root_9_11_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12057)
            · exact ok_root_9_11_1_b2_b6
            · exact ok_root_9_11_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12059)
            · exact ok_root_9_11_1_b2_b8
            · exact ok_root_9_11_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12093)
            · exact ok_root_9_11_1_b2_b10
            · exact ok_root_9_11_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12095)
            · exact ok_root_9_11_1_b2_b12
            · exact ok_root_9_11_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12129)
            · exact ok_root_9_11_1_b2_b14
            · exact ok_root_9_11_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12166)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12131)
            · exact ok_root_9_11_1_b2_b16
            · exact ok_root_9_11_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12165)
            · exact ok_root_9_11_1_b2_b18
            · exact ok_root_9_11_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12167)
            · exact ok_root_9_11_1_b2_b20
            · exact ok_root_9_11_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_9_11_1_b2_b22
            · exact ok_root_9_11_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12200)
            · exact ok_root_9_11_1_b2_b24
            · exact ok_root_9_11_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12234)
            · exact ok_root_9_11_1_b2_b26
            · exact ok_root_9_11_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12236)
            · exact ok_root_9_11_1_b2_b28
            · exact ok_root_9_11_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12270)
            · exact ok_root_9_11_1_b2_b30
            · exact ok_root_9_11_1_b2_b31

private theorem ok_root_9_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.l T4_11.r T5_1.r suffix12271 = some suffix12280 := by decide +kernel

private theorem ok_root_9_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_1.l suffix12280 = some suffix12280 := by decide +kernel

private theorem ok_root_9_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_1.r suffix12280 = some suffix12280 := by decide +kernel

private theorem ok_root_9_11_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_1.l suffix12280 = some suffix12293 := by decide +kernel

private theorem ok_root_9_11_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_1.r suffix12293 = some suffix12294 := by decide +kernel

private theorem ok_root_9_11_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_1.l suffix12294 = some suffix12295 := by decide +kernel

private theorem ok_root_9_11_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_1.r suffix12295 = some suffix12295 := by decide +kernel

private theorem ok_root_9_11_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_1.l suffix12295 = some suffix12418 := by decide +kernel

private theorem ok_root_9_11_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_1.r suffix12418 = some suffix12419 := by decide +kernel

private theorem ok_root_9_11_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_1.l suffix12419 = some suffix12419 := by decide +kernel

private theorem ok_root_9_11_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_1.r suffix12419 = some suffix12419 := by decide +kernel

private theorem ok_root_9_11_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_1.l suffix12419 = some suffix12428 := by decide +kernel

private theorem ok_root_9_11_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_1.r suffix12428 = some suffix12429 := by decide +kernel

private theorem ok_root_9_11_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_1.l suffix12429 = some suffix12430 := by decide +kernel

private theorem ok_root_9_11_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_1.r suffix12430 = some suffix12430 := by decide +kernel

private theorem ok_root_9_11_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_1.l suffix12430 = some suffix12446 := by decide +kernel

private theorem ok_root_9_11_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_1.r suffix12446 = some suffix12447 := by decide +kernel

private theorem ok_root_9_11_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_1.l suffix12447 = some suffix12447 := by decide +kernel

private theorem ok_root_9_11_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_1.r suffix12447 = some suffix12447 := by decide +kernel

private theorem ok_root_9_11_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_1.l suffix12447 = some suffix12451 := by decide +kernel

private theorem ok_root_9_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_1.r suffix12451 = some suffix12451 := by decide +kernel

private theorem ok_root_9_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_1.l suffix12451 = some suffix12452 := by decide +kernel

private theorem ok_root_9_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_1.r suffix12452 = some suffix12452 := by decide +kernel

private theorem ok_root_9_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_1.l suffix12452 = some suffix12495 := by decide +kernel

private theorem ok_root_9_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_1.r suffix12495 = some suffix12496 := by decide +kernel

private theorem ok_root_9_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_1.l suffix12496 = some suffix12496 := by decide +kernel

private theorem ok_root_9_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_1.r suffix12496 = some suffix12496 := by decide +kernel

private theorem ok_root_9_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_1.l suffix12496 = some suffix12503 := by decide +kernel

private theorem ok_root_9_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_1.r suffix12503 = some suffix12504 := by decide +kernel

private theorem ok_root_9_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_11.v).add T5_1.v) T1_9 T2_4 T3_9 T4_11 T5_1 suffix11920 = some suffix12504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_9 T4_11 T5_1 suffix11921 = some suffix12504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12429)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12294)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11922)
            · exact ok_root_9_11_1_b0
            · exact ok_root_9_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12271)
            · exact ok_root_9_11_1_b2
            · exact ok_root_9_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12280)
            · exact ok_root_9_11_1_b4
            · exact ok_root_9_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12293)
            · exact ok_root_9_11_1_b6
            · exact ok_root_9_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12295)
            · exact ok_root_9_11_1_b8
            · exact ok_root_9_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12418)
            · exact ok_root_9_11_1_b10
            · exact ok_root_9_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12419)
            · exact ok_root_9_11_1_b12
            · exact ok_root_9_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12428)
            · exact ok_root_9_11_1_b14
            · exact ok_root_9_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12451)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12430)
            · exact ok_root_9_11_1_b16
            · exact ok_root_9_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12446)
            · exact ok_root_9_11_1_b18
            · exact ok_root_9_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12447)
            · exact ok_root_9_11_1_b20
            · exact ok_root_9_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12451)
            · exact ok_root_9_11_1_b22
            · exact ok_root_9_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12452)
            · exact ok_root_9_11_1_b24
            · exact ok_root_9_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12495)
            · exact ok_root_9_11_1_b26
            · exact ok_root_9_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12496)
            · exact ok_root_9_11_1_b28
            · exact ok_root_9_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_9_11_1_b30
            · exact ok_root_9_11_1_b31

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix12504 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix12505 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix12505 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix12505 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix12505 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix12505 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix12505 = some suffix12505 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix12505 = some suffix12506 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix12506 = some suffix12507 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix12507 = some suffix12511 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix10236 = some suffix12511 := by
  have h12 : allH [] run_root_9_11 suffix12511 = some suffix12511 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix3174 = some suffix12511 := by
  have h12 : allH [] run_root_9 suffix12511 = some suffix12511 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12511 = some suffix12720 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12720 = some suffix12726 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_4.v) T1_9 T2_4 L3 L4 L5 suffix0 = some suffix12726 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_4 L3 L4 L5 hs_9_4 = true := by
  rw [Replay09_04.original]
  exact Replay09_04.checked
#print axioms sub2_9_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
