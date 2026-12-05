import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_5.v).add v.v) T1_4 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix58 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add v.v) T1_4 T2_5 T3_1 v L5

private noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_0.v).add v.v) T1_4 T2_5 T3_1 T4_0 v

private theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix58 = some suffix58 := by decide +kernel

private theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix58 = some suffix59 := by decide +kernel

private theorem ok_root_1_0_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_2.l suffix60 = some suffix61 := by decide +kernel

private theorem ok_root_1_0_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_2.r suffix61 = some suffix64 := by decide +kernel

private theorem ok_root_1_0_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_2.l suffix64 = some suffix64 := by decide +kernel

private theorem ok_root_1_0_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_2.r suffix64 = some suffix64 := by decide +kernel

private theorem ok_root_1_0_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_2.l suffix64 = some suffix64 := by decide +kernel

private theorem ok_root_1_0_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_2.r suffix64 = some suffix65 := by decide +kernel

private theorem ok_root_1_0_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_2.l suffix65 = some suffix65 := by decide +kernel

private theorem ok_root_1_0_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_2.r suffix65 = some suffix65 := by decide +kernel

private theorem ok_root_1_0_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_2.l suffix65 = some suffix73 := by decide +kernel

private theorem ok_root_1_0_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_2.r suffix73 = some suffix181 := by decide +kernel

private theorem ok_root_1_0_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_2.l suffix181 = some suffix181 := by decide +kernel

private theorem ok_root_1_0_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_2.r suffix181 = some suffix184 := by decide +kernel

private theorem ok_root_1_0_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_2.l suffix184 = some suffix185 := by decide +kernel

private theorem ok_root_1_0_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_2.r suffix185 = some suffix238 := by decide +kernel

private theorem ok_root_1_0_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_2.l suffix238 = some suffix238 := by decide +kernel

private theorem ok_root_1_0_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_2.r suffix238 = some suffix240 := by decide +kernel

private theorem ok_root_1_0_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_2.l suffix240 = some suffix240 := by decide +kernel

private theorem ok_root_1_0_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_2.r suffix240 = some suffix241 := by decide +kernel

private theorem ok_root_1_0_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_2.l suffix241 = some suffix241 := by decide +kernel

private theorem ok_root_1_0_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_2.r suffix241 = some suffix242 := by decide +kernel

private theorem ok_root_1_0_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_2.l suffix242 = some suffix242 := by decide +kernel

private theorem ok_root_1_0_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_2.r suffix242 = some suffix243 := by decide +kernel

private theorem ok_root_1_0_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_2.l suffix243 = some suffix243 := by decide +kernel

private theorem ok_root_1_0_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_2.r suffix243 = some suffix243 := by decide +kernel

private theorem ok_root_1_0_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_2.l suffix243 = some suffix251 := by decide +kernel

private theorem ok_root_1_0_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_2.r suffix251 = some suffix492 := by decide +kernel

private theorem ok_root_1_0_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_2.l suffix492 = some suffix493 := by decide +kernel

private theorem ok_root_1_0_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_2.r suffix493 = some suffix553 := by decide +kernel

private theorem ok_root_1_0_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_2.l suffix553 = some suffix555 := by decide +kernel

private theorem ok_root_1_0_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_2.r suffix555 = some suffix682 := by decide +kernel

private theorem ok_root_1_0_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_2.l suffix682 = some suffix682 := by decide +kernel

private theorem ok_root_1_0_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_2.r suffix682 = some suffix719 := by decide +kernel

private theorem ok_root_1_0_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_0.v).add T5_2.v) T1_4 T2_5 T3_1 T4_0 T5_2 suffix59 = some suffix719 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_1 T4_0 T5_2 suffix60 = some suffix719
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix240)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix61)
            · exact ok_root_1_0_2_b0
            · exact ok_root_1_0_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_1_0_2_b2
            · exact ok_root_1_0_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_1_0_2_b4
            · exact ok_root_1_0_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
            · exact ok_root_1_0_2_b6
            · exact ok_root_1_0_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_0_2_b8
            · exact ok_root_1_0_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix181)
            · exact ok_root_1_0_2_b10
            · exact ok_root_1_0_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix185)
            · exact ok_root_1_0_2_b12
            · exact ok_root_1_0_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
            · exact ok_root_1_0_2_b14
            · exact ok_root_1_0_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix240)
            · exact ok_root_1_0_2_b16
            · exact ok_root_1_0_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
            · exact ok_root_1_0_2_b18
            · exact ok_root_1_0_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix242)
            · exact ok_root_1_0_2_b20
            · exact ok_root_1_0_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
            · exact ok_root_1_0_2_b22
            · exact ok_root_1_0_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
            · exact ok_root_1_0_2_b24
            · exact ok_root_1_0_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_1_0_2_b26
            · exact ok_root_1_0_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
            · exact ok_root_1_0_2_b28
            · exact ok_root_1_0_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
            · exact ok_root_1_0_2_b30
            · exact ok_root_1_0_2_b31

private theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_3.l suffix720 = some suffix724 := by decide +kernel

private theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_3.r suffix724 = some suffix725 := by decide +kernel

private theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_3.l suffix725 = some suffix725 := by decide +kernel

private theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_3.r suffix725 = some suffix725 := by decide +kernel

private theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_3.l suffix725 = some suffix726 := by decide +kernel

private theorem ok_root_1_0_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_3.r suffix726 = some suffix727 := by decide +kernel

private theorem ok_root_1_0_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_3.l suffix727 = some suffix727 := by decide +kernel

private theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_3.r suffix727 = some suffix727 := by decide +kernel

private theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_3.l suffix727 = some suffix860 := by decide +kernel

private theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_3.r suffix860 = some suffix864 := by decide +kernel

private theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_3.l suffix864 = some suffix868 := by decide +kernel

private theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_3.r suffix868 = some suffix868 := by decide +kernel

private theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_3.l suffix868 = some suffix973 := by decide +kernel

private theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_3.r suffix973 = some suffix979 := by decide +kernel

private theorem ok_root_1_0_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_3.l suffix979 = some suffix982 := by decide +kernel

private theorem ok_root_1_0_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_3.r suffix982 = some suffix983 := by decide +kernel

private theorem ok_root_1_0_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_3.l suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_1_0_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_3.r suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_1_0_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_3.l suffix985 = some suffix986 := by decide +kernel

private theorem ok_root_1_0_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_3.r suffix986 = some suffix987 := by decide +kernel

private theorem ok_root_1_0_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_3.l suffix987 = some suffix988 := by decide +kernel

private theorem ok_root_1_0_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_3.r suffix988 = some suffix989 := by decide +kernel

private theorem ok_root_1_0_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_3.l suffix989 = some suffix990 := by decide +kernel

private theorem ok_root_1_0_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_3.r suffix990 = some suffix991 := by decide +kernel

private theorem ok_root_1_0_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.l suffix992 = some suffix993 := by decide +kernel

private theorem ok_root_1_0_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.r suffix993 = some suffix994 := by decide +kernel

private theorem ok_root_1_0_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.l suffix994 = some suffix995 := by decide +kernel

private theorem ok_root_1_0_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.r suffix995 = some suffix996 := by decide +kernel

private theorem ok_root_1_0_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.l suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_1_0_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.r suffix997 = some suffix1026 := by decide +kernel

private theorem ok_root_1_0_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.l suffix1026 = some suffix1053 := by decide +kernel

private theorem ok_root_1_0_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.r suffix1053 = some suffix1075 := by decide +kernel

private theorem ok_root_1_0_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.l suffix1075 = some suffix1076 := by decide +kernel

private theorem ok_root_1_0_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.r suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_1_0_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.l suffix1077 = some suffix1078 := by decide +kernel

private theorem ok_root_1_0_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.r suffix1078 = some suffix1079 := by decide +kernel

private theorem ok_root_1_0_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.l suffix1079 = some suffix1112 := by decide +kernel

private theorem ok_root_1_0_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.r suffix1112 = some suffix1145 := by decide +kernel

private theorem ok_root_1_0_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.r T5_3.l.l suffix1145 = some suffix1178 := by decide +kernel

private theorem ok_root_1_0_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.r T5_3.l.r suffix1178 = some suffix1211 := by decide +kernel

private theorem ok_root_1_0_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.l suffix1211 = some suffix1212 := by decide +kernel

private theorem ok_root_1_0_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.r suffix1212 = some suffix1213 := by decide +kernel

private theorem ok_root_1_0_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.l suffix1213 = some suffix1214 := by decide +kernel

private theorem ok_root_1_0_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.r suffix1214 = some suffix1215 := by decide +kernel

private theorem ok_root_1_0_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.l suffix1215 = some suffix1216 := by decide +kernel

private theorem ok_root_1_0_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.r suffix1216 = some suffix1239 := by decide +kernel

private theorem ok_root_1_0_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.l suffix1239 = some suffix1240 := by decide +kernel

private theorem ok_root_1_0_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.r suffix1240 = some suffix1273 := by decide +kernel

private theorem ok_root_1_0_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.l suffix1273 = some suffix1274 := by decide +kernel

private theorem ok_root_1_0_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.r suffix1274 = some suffix1275 := by decide +kernel

private theorem ok_root_1_0_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.l suffix1275 = some suffix1276 := by decide +kernel

private theorem ok_root_1_0_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.r suffix1276 = some suffix1277 := by decide +kernel

private theorem ok_root_1_0_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.l suffix1277 = some suffix1310 := by decide +kernel

private theorem ok_root_1_0_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.r suffix1310 = some suffix1342 := by decide +kernel

private theorem ok_root_1_0_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.l.r T4_0.l.r T5_3.l.l suffix1342 = some suffix1375 := by decide +kernel

private theorem ok_root_1_0_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.l.r T4_0.l.r T5_3.l.r suffix1375 = some suffix1408 := by decide +kernel

private theorem ok_root_1_0_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_3.l suffix991 = some suffix1408 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_1.l T4_0.l T5_3.l suffix992 = some suffix1408
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
            · exact ok_root_1_0_3_b24_b0
            · exact ok_root_1_0_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
            · exact ok_root_1_0_3_b24_b2
            · exact ok_root_1_0_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_1_0_3_b24_b4
            · exact ok_root_1_0_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_1_0_3_b24_b6
            · exact ok_root_1_0_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
            · exact ok_root_1_0_3_b24_b8
            · exact ok_root_1_0_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
            · exact ok_root_1_0_3_b24_b10
            · exact ok_root_1_0_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
            · exact ok_root_1_0_3_b24_b12
            · exact ok_root_1_0_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_1_0_3_b24_b14
            · exact ok_root_1_0_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
            · exact ok_root_1_0_3_b24_b16
            · exact ok_root_1_0_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
            · exact ok_root_1_0_3_b24_b18
            · exact ok_root_1_0_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
            · exact ok_root_1_0_3_b24_b20
            · exact ok_root_1_0_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
            · exact ok_root_1_0_3_b24_b22
            · exact ok_root_1_0_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_1_0_3_b24_b24
            · exact ok_root_1_0_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_1_0_3_b24_b26
            · exact ok_root_1_0_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
            · exact ok_root_1_0_3_b24_b28
            · exact ok_root_1_0_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
            · exact ok_root_1_0_3_b24_b30
            · exact ok_root_1_0_3_b24_b31

private theorem ok_root_1_0_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_3.r suffix1408 = some suffix1520 := by decide +kernel

private theorem ok_root_1_0_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_3.l suffix1520 = some suffix1671 := by decide +kernel

private theorem ok_root_1_0_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_3.r suffix1671 = some suffix1711 := by decide +kernel

private theorem ok_root_1_0_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.r.l T4_0.l.l T5_3.l.l suffix1712 = some suffix1713 := by decide +kernel

private theorem ok_root_1_0_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.r.l T4_0.l.l T5_3.l.r suffix1713 = some suffix1714 := by decide +kernel

private theorem ok_root_1_0_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.r.l T4_0.l.r T5_3.l.l suffix1714 = some suffix1729 := by decide +kernel

private theorem ok_root_1_0_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.r.l T4_0.l.r T5_3.l.r suffix1729 = some suffix1745 := by decide +kernel

private theorem ok_root_1_0_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.r.r T4_0.l.l T5_3.l.l suffix1745 = some suffix1746 := by decide +kernel

private theorem ok_root_1_0_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.r.r T4_0.l.l T5_3.l.r suffix1746 = some suffix1747 := by decide +kernel

private theorem ok_root_1_0_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.r.r T4_0.l.r T5_3.l.l suffix1747 = some suffix1748 := by decide +kernel

private theorem ok_root_1_0_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.r.r T4_0.l.r T5_3.l.r suffix1748 = some suffix1749 := by decide +kernel

private theorem ok_root_1_0_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.r.l T4_0.l.l T5_3.l.l suffix1749 = some suffix1782 := by decide +kernel

private theorem ok_root_1_0_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.r.l T4_0.l.l T5_3.l.r suffix1782 = some suffix1815 := by decide +kernel

private theorem ok_root_1_0_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.r.l T4_0.l.r T5_3.l.l suffix1815 = some suffix1848 := by decide +kernel

private theorem ok_root_1_0_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.r.l T4_0.l.r T5_3.l.r suffix1848 = some suffix1881 := by decide +kernel

private theorem ok_root_1_0_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.r.r T4_0.l.l T5_3.l.l suffix1881 = some suffix1902 := by decide +kernel

private theorem ok_root_1_0_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.r.r T4_0.l.l T5_3.l.r suffix1902 = some suffix1923 := by decide +kernel

private theorem ok_root_1_0_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.r.r T4_0.l.r T5_3.l.l suffix1923 = some suffix1947 := by decide +kernel

private theorem ok_root_1_0_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.r.r T4_0.l.r T5_3.l.r suffix1947 = some suffix1973 := by decide +kernel

private theorem ok_root_1_0_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.r.l T4_0.l.l T5_3.l.l suffix1973 = some suffix1974 := by decide +kernel

private theorem ok_root_1_0_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.r.l T4_0.l.l T5_3.l.r suffix1974 = some suffix1975 := by decide +kernel

private theorem ok_root_1_0_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.r.l T4_0.l.r T5_3.l.l suffix1975 = some suffix1976 := by decide +kernel

private theorem ok_root_1_0_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.r.l T4_0.l.r T5_3.l.r suffix1976 = some suffix1977 := by decide +kernel

private theorem ok_root_1_0_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.r.r T4_0.l.l T5_3.l.l suffix1977 = some suffix1978 := by decide +kernel

private theorem ok_root_1_0_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.r.r T4_0.l.l T5_3.l.r suffix1978 = some suffix1979 := by decide +kernel

private theorem ok_root_1_0_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.l T3_1.r.r T4_0.l.r T5_3.l.l suffix1979 = some suffix1980 := by decide +kernel

private theorem ok_root_1_0_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.l T3_1.r.r T4_0.l.r T5_3.l.r suffix1980 = some suffix1981 := by decide +kernel

private theorem ok_root_1_0_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.r.l T4_0.l.l T5_3.l.l suffix1981 = some suffix2012 := by decide +kernel

private theorem ok_root_1_0_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.r.l T4_0.l.l T5_3.l.r suffix2012 = some suffix2045 := by decide +kernel

private theorem ok_root_1_0_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.r.l T4_0.l.r T5_3.l.l suffix2045 = some suffix2078 := by decide +kernel

private theorem ok_root_1_0_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.r.l T4_0.l.r T5_3.l.r suffix2078 = some suffix2111 := by decide +kernel

private theorem ok_root_1_0_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.r.r T4_0.l.l T5_3.l.l suffix2111 = some suffix2112 := by decide +kernel

private theorem ok_root_1_0_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.r.r T4_0.l.l T5_3.l.r suffix2112 = some suffix2113 := by decide +kernel

private theorem ok_root_1_0_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.r T2_5.r.r T3_1.r.r T4_0.l.r T5_3.l.l suffix2113 = some suffix2139 := by decide +kernel

private theorem ok_root_1_0_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.r T2_5.r.r T3_1.r.r T4_0.l.r T5_3.l.r suffix2139 = some suffix2172 := by decide +kernel

private theorem ok_root_1_0_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_3.l suffix1711 = some suffix2172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_1.r T4_0.l T5_3.l suffix1712 = some suffix2172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
            · exact ok_root_1_0_3_b28_b0
            · exact ok_root_1_0_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_1_0_3_b28_b2
            · exact ok_root_1_0_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
            · exact ok_root_1_0_3_b28_b4
            · exact ok_root_1_0_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
            · exact ok_root_1_0_3_b28_b6
            · exact ok_root_1_0_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1782)
            · exact ok_root_1_0_3_b28_b8
            · exact ok_root_1_0_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
            · exact ok_root_1_0_3_b28_b10
            · exact ok_root_1_0_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_1_0_3_b28_b12
            · exact ok_root_1_0_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
            · exact ok_root_1_0_3_b28_b14
            · exact ok_root_1_0_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1981)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
            · exact ok_root_1_0_3_b28_b16
            · exact ok_root_1_0_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_1_0_3_b28_b18
            · exact ok_root_1_0_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
            · exact ok_root_1_0_3_b28_b20
            · exact ok_root_1_0_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
            · exact ok_root_1_0_3_b28_b22
            · exact ok_root_1_0_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2111)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2012)
            · exact ok_root_1_0_3_b28_b24
            · exact ok_root_1_0_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
            · exact ok_root_1_0_3_b28_b26
            · exact ok_root_1_0_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2112)
            · exact ok_root_1_0_3_b28_b28
            · exact ok_root_1_0_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_1_0_3_b28_b30
            · exact ok_root_1_0_3_b28_b31

private theorem ok_root_1_0_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_3.r suffix2172 = some suffix2317 := by decide +kernel

private theorem ok_root_1_0_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_3.l suffix2317 = some suffix2514 := by decide +kernel

private theorem ok_root_1_0_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_3.r suffix2514 = some suffix2577 := by decide +kernel

private theorem ok_root_1_0_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_0.v).add T5_3.v) T1_4 T2_5 T3_1 T4_0 T5_3 suffix719 = some suffix2577 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_1 T4_0 T5_3 suffix720 = some suffix2577
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_1_0_3_b0
            · exact ok_root_1_0_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
            · exact ok_root_1_0_3_b2
            · exact ok_root_1_0_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_1_0_3_b4
            · exact ok_root_1_0_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
            · exact ok_root_1_0_3_b6
            · exact ok_root_1_0_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
            · exact ok_root_1_0_3_b8
            · exact ok_root_1_0_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
            · exact ok_root_1_0_3_b10
            · exact ok_root_1_0_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix973)
            · exact ok_root_1_0_3_b12
            · exact ok_root_1_0_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_1_0_3_b14
            · exact ok_root_1_0_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_1_0_3_b16
            · exact ok_root_1_0_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_1_0_3_b18
            · exact ok_root_1_0_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_1_0_3_b20
            · exact ok_root_1_0_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_1_0_3_b22
            · exact ok_root_1_0_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1408)
            · exact ok_root_1_0_3_b24
            · exact ok_root_1_0_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_1_0_3_b26
            · exact ok_root_1_0_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2172)
            · exact ok_root_1_0_3_b28
            · exact ok_root_1_0_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
            · exact ok_root_1_0_3_b30
            · exact ok_root_1_0_3_b31

private theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix2577 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_1_0 : run_root_1 T4_0 suffix58 = some suffix2583 := by
  have h12 : allH [] run_root_1_0 suffix2583 = some suffix2583 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

private theorem ok_root_1_1 : run_root_1 T4_1 suffix2583 = some suffix2587 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix2587 = some suffix2587 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix2587 = some suffix2587 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix2587 = some suffix2589 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix2589 = some suffix2642 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix2642 = some suffix2658 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix2660 = some suffix2662 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix2662 = some suffix2666 := by decide +kernel

private noncomputable def run_root_1_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_11.v).add v.v) T1_4 T2_5 T3_1 T4_11 v

private theorem ok_root_1_11_0 : run_root_1_11 T5_0 suffix2666 = some suffix2666 := by decide +kernel

private theorem ok_root_1_11_1 : run_root_1_11 T5_1 suffix2666 = some suffix2668 := by decide +kernel

private theorem ok_root_1_11_2 : run_root_1_11 T5_2 suffix2668 = some suffix2777 := by decide +kernel

private theorem ok_root_1_11_3 : run_root_1_11 T5_3 suffix2777 = some suffix2969 := by decide +kernel

private theorem ok_root_1_11_4 : run_root_1_11 T5_4 suffix2969 = some suffix2970 := by decide +kernel

private theorem ok_root_1_11_5 : run_root_1_11 T5_5 suffix2970 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11_6 : run_root_1_11 T5_6 suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11_7 : run_root_1_11 T5_7 suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11_8 : run_root_1_11 T5_8 suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11_9 : run_root_1_11 T5_9 suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11_10 : run_root_1_11 T5_10 suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11_11 : run_root_1_11 T5_11 suffix2971 = some suffix2971 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix2666 = some suffix2971 := by
  have h12 : allH [] run_root_1_11 suffix2971 = some suffix2971 := rfl
  have h11 := prepend (f := run_root_1_11) ok_root_1_11_11 h12
  have h10 := prepend (f := run_root_1_11) ok_root_1_11_10 h11
  have h9 := prepend (f := run_root_1_11) ok_root_1_11_9 h10
  have h8 := prepend (f := run_root_1_11) ok_root_1_11_8 h9
  have h7 := prepend (f := run_root_1_11) ok_root_1_11_7 h8
  have h6 := prepend (f := run_root_1_11) ok_root_1_11_6 h7
  have h5 := prepend (f := run_root_1_11) ok_root_1_11_5 h6
  have h4 := prepend (f := run_root_1_11) ok_root_1_11_4 h5
  have h3 := prepend (f := run_root_1_11) ok_root_1_11_3 h4
  have h2 := prepend (f := run_root_1_11) ok_root_1_11_2 h3
  have h1 := prepend (f := run_root_1_11) ok_root_1_11_1 h2
  have h0 := prepend (f := run_root_1_11) ok_root_1_11_0 h1
  exact h0

private theorem ok_root_1 : run_root T3_1 suffix58 = some suffix2971 := by
  have h12 : allH [] run_root_1 suffix2971 = some suffix2971 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add v.v) T1_4 T2_5 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix2971 = some suffix3001 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix3001 = some suffix3002 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix3002 = some suffix3002 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix3002 = some suffix3002 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix3002 = some suffix3004 := by decide +kernel

private noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_5.v).add v.v) T1_4 T2_5 T3_2 T4_5 v

private theorem ok_root_2_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_0.l suffix3005 = some suffix3006 := by decide +kernel

private theorem ok_root_2_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_0.r suffix3006 = some suffix3007 := by decide +kernel

private theorem ok_root_2_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.l suffix3007 = some suffix3024 := by decide +kernel

private theorem ok_root_2_5_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.l suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_2_5_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.r suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_2_5_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.l suffix3027 = some suffix3028 := by decide +kernel

private theorem ok_root_2_5_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.r suffix3028 = some suffix3029 := by decide +kernel

private theorem ok_root_2_5_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.l suffix3029 = some suffix3030 := by decide +kernel

private theorem ok_root_2_5_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.r suffix3030 = some suffix3052 := by decide +kernel

private theorem ok_root_2_5_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.l suffix3052 = some suffix3053 := by decide +kernel

private theorem ok_root_2_5_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.r suffix3053 = some suffix3085 := by decide +kernel

private theorem ok_root_2_5_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.l suffix3085 = some suffix3086 := by decide +kernel

private theorem ok_root_2_5_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.r suffix3086 = some suffix3087 := by decide +kernel

private theorem ok_root_2_5_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.l suffix3087 = some suffix3088 := by decide +kernel

private theorem ok_root_2_5_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.r suffix3088 = some suffix3089 := by decide +kernel

private theorem ok_root_2_5_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.l suffix3089 = some suffix3090 := by decide +kernel

private theorem ok_root_2_5_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.r suffix3090 = some suffix3091 := by decide +kernel

private theorem ok_root_2_5_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.l suffix3091 = some suffix3092 := by decide +kernel

private theorem ok_root_2_5_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.r suffix3092 = some suffix3125 := by decide +kernel

private theorem ok_root_2_5_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.l suffix3125 = some suffix3126 := by decide +kernel

private theorem ok_root_2_5_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.r suffix3126 = some suffix3127 := by decide +kernel

private theorem ok_root_2_5_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.l suffix3127 = some suffix3128 := by decide +kernel

private theorem ok_root_2_5_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.r suffix3128 = some suffix3148 := by decide +kernel

private theorem ok_root_2_5_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.l suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_2_5_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.r suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_2_5_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.l suffix3150 = some suffix3183 := by decide +kernel

private theorem ok_root_2_5_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.r suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_2_5_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.l suffix3216 = some suffix3224 := by decide +kernel

private theorem ok_root_2_5_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.r suffix3224 = some suffix3225 := by decide +kernel

private theorem ok_root_2_5_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.l suffix3225 = some suffix3247 := by decide +kernel

private theorem ok_root_2_5_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.r suffix3247 = some suffix3280 := by decide +kernel

private theorem ok_root_2_5_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.l suffix3280 = some suffix3301 := by decide +kernel

private theorem ok_root_2_5_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.r suffix3301 = some suffix3334 := by decide +kernel

private theorem ok_root_2_5_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.l suffix3334 = some suffix3366 := by decide +kernel

private theorem ok_root_2_5_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.r suffix3366 = some suffix3399 := by decide +kernel

private theorem ok_root_2_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.r suffix3024 = some suffix3399 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.r suffix3025 = some suffix3399
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_2_5_0_b3_b0
            · exact ok_root_2_5_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_2_5_0_b3_b2
            · exact ok_root_2_5_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
            · exact ok_root_2_5_0_b3_b4
            · exact ok_root_2_5_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3053)
            · exact ok_root_2_5_0_b3_b6
            · exact ok_root_2_5_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3086)
            · exact ok_root_2_5_0_b3_b8
            · exact ok_root_2_5_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3088)
            · exact ok_root_2_5_0_b3_b10
            · exact ok_root_2_5_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
            · exact ok_root_2_5_0_b3_b12
            · exact ok_root_2_5_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
            · exact ok_root_2_5_0_b3_b14
            · exact ok_root_2_5_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_2_5_0_b3_b16
            · exact ok_root_2_5_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_2_5_0_b3_b18
            · exact ok_root_2_5_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_2_5_0_b3_b20
            · exact ok_root_2_5_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_2_5_0_b3_b22
            · exact ok_root_2_5_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
            · exact ok_root_2_5_0_b3_b24
            · exact ok_root_2_5_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_2_5_0_b3_b26
            · exact ok_root_2_5_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
            · exact ok_root_2_5_0_b3_b28
            · exact ok_root_2_5_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_2_5_0_b3_b30
            · exact ok_root_2_5_0_b3_b31

private theorem ok_root_2_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_0.l suffix3399 = some suffix3400 := by decide +kernel

private theorem ok_root_2_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_0.r suffix3400 = some suffix3401 := by decide +kernel

private theorem ok_root_2_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_0.l suffix3401 = some suffix3408 := by decide +kernel

private theorem ok_root_2_5_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.l suffix3409 = some suffix3410 := by decide +kernel

private theorem ok_root_2_5_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.r suffix3410 = some suffix3423 := by decide +kernel

private theorem ok_root_2_5_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.l suffix3423 = some suffix3424 := by decide +kernel

private theorem ok_root_2_5_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.r suffix3424 = some suffix3453 := by decide +kernel

private theorem ok_root_2_5_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.l suffix3453 = some suffix3454 := by decide +kernel

private theorem ok_root_2_5_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.r suffix3454 = some suffix3455 := by decide +kernel

private theorem ok_root_2_5_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.l suffix3455 = some suffix3456 := by decide +kernel

private theorem ok_root_2_5_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.r suffix3456 = some suffix3457 := by decide +kernel

private theorem ok_root_2_5_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.l suffix3457 = some suffix3458 := by decide +kernel

private theorem ok_root_2_5_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.r suffix3458 = some suffix3487 := by decide +kernel

private theorem ok_root_2_5_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.l suffix3487 = some suffix3488 := by decide +kernel

private theorem ok_root_2_5_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.r suffix3488 = some suffix3521 := by decide +kernel

private theorem ok_root_2_5_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.l T5_0.r.l suffix3521 = some suffix3522 := by decide +kernel

private theorem ok_root_2_5_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.l T5_0.r.r suffix3522 = some suffix3523 := by decide +kernel

private theorem ok_root_2_5_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_0.r.l suffix3523 = some suffix3524 := by decide +kernel

private theorem ok_root_2_5_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_0.r.r suffix3524 = some suffix3549 := by decide +kernel

private theorem ok_root_2_5_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.l suffix3549 = some suffix3550 := by decide +kernel

private theorem ok_root_2_5_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.r suffix3550 = some suffix3551 := by decide +kernel

private theorem ok_root_2_5_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.l suffix3551 = some suffix3582 := by decide +kernel

private theorem ok_root_2_5_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.r suffix3582 = some suffix3615 := by decide +kernel

private theorem ok_root_2_5_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.l suffix3615 = some suffix3616 := by decide +kernel

private theorem ok_root_2_5_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.r suffix3616 = some suffix3617 := by decide +kernel

private theorem ok_root_2_5_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.l suffix3617 = some suffix3618 := by decide +kernel

private theorem ok_root_2_5_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.r suffix3618 = some suffix3642 := by decide +kernel

private theorem ok_root_2_5_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.l suffix3642 = some suffix3643 := by decide +kernel

private theorem ok_root_2_5_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.r suffix3643 = some suffix3644 := by decide +kernel

private theorem ok_root_2_5_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.l suffix3644 = some suffix3677 := by decide +kernel

private theorem ok_root_2_5_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.r suffix3677 = some suffix3710 := by decide +kernel

private theorem ok_root_2_5_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_0.r.l suffix3710 = some suffix3711 := by decide +kernel

private theorem ok_root_2_5_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_0.r.r suffix3711 = some suffix3712 := by decide +kernel

private theorem ok_root_2_5_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_0.r.l suffix3712 = some suffix3713 := by decide +kernel

private theorem ok_root_2_5_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_0.r.r suffix3713 = some suffix3746 := by decide +kernel

private theorem ok_root_2_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_0.r suffix3408 = some suffix3746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.r T4_5.r T5_0.r suffix3409 = some suffix3746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3549)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3457)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
            · exact ok_root_2_5_0_b7_b0
            · exact ok_root_2_5_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3424)
            · exact ok_root_2_5_0_b7_b2
            · exact ok_root_2_5_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3454)
            · exact ok_root_2_5_0_b7_b4
            · exact ok_root_2_5_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
            · exact ok_root_2_5_0_b7_b6
            · exact ok_root_2_5_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3458)
            · exact ok_root_2_5_0_b7_b8
            · exact ok_root_2_5_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3488)
            · exact ok_root_2_5_0_b7_b10
            · exact ok_root_2_5_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
            · exact ok_root_2_5_0_b7_b12
            · exact ok_root_2_5_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
            · exact ok_root_2_5_0_b7_b14
            · exact ok_root_2_5_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3550)
            · exact ok_root_2_5_0_b7_b16
            · exact ok_root_2_5_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_2_5_0_b7_b18
            · exact ok_root_2_5_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
            · exact ok_root_2_5_0_b7_b20
            · exact ok_root_2_5_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
            · exact ok_root_2_5_0_b7_b22
            · exact ok_root_2_5_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
            · exact ok_root_2_5_0_b7_b24
            · exact ok_root_2_5_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
            · exact ok_root_2_5_0_b7_b26
            · exact ok_root_2_5_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
            · exact ok_root_2_5_0_b7_b28
            · exact ok_root_2_5_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_2_5_0_b7_b30
            · exact ok_root_2_5_0_b7_b31

private theorem ok_root_2_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_0.l suffix3746 = some suffix3746 := by decide +kernel

private theorem ok_root_2_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_0.r suffix3746 = some suffix3747 := by decide +kernel

private theorem ok_root_2_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_0.l suffix3747 = some suffix3748 := by decide +kernel

private theorem ok_root_2_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_0.r suffix3748 = some suffix3875 := by decide +kernel

private theorem ok_root_2_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_0.l suffix3875 = some suffix3875 := by decide +kernel

private theorem ok_root_2_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_0.r suffix3875 = some suffix3876 := by decide +kernel

private theorem ok_root_2_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_0.l suffix3876 = some suffix3877 := by decide +kernel

private theorem ok_root_2_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_0.r suffix3877 = some suffix4005 := by decide +kernel

private theorem ok_root_2_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_0.l suffix4005 = some suffix4006 := by decide +kernel

private theorem ok_root_2_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_0.r suffix4006 = some suffix4007 := by decide +kernel

private theorem ok_root_2_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_0.l suffix4007 = some suffix4012 := by decide +kernel

private theorem ok_root_2_5_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_0.r suffix4012 = some suffix4109 := by decide +kernel

private theorem ok_root_2_5_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_0.l suffix4109 = some suffix4109 := by decide +kernel

private theorem ok_root_2_5_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_0.r suffix4109 = some suffix4110 := by decide +kernel

private theorem ok_root_2_5_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_0.l suffix4110 = some suffix4113 := by decide +kernel

private theorem ok_root_2_5_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_0.r suffix4113 = some suffix4247 := by decide +kernel

private theorem ok_root_2_5_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_0.l suffix4247 = some suffix4247 := by decide +kernel

private theorem ok_root_2_5_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_0.r suffix4247 = some suffix4248 := by decide +kernel

private theorem ok_root_2_5_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_0.l suffix4248 = some suffix4249 := by decide +kernel

private theorem ok_root_2_5_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_0.r suffix4249 = some suffix4289 := by decide +kernel

private theorem ok_root_2_5_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_0.l suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_2_5_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_0.r suffix4289 = some suffix4290 := by decide +kernel

private theorem ok_root_2_5_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_0.l suffix4290 = some suffix4291 := by decide +kernel

private theorem ok_root_2_5_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_0.r suffix4291 = some suffix4372 := by decide +kernel

private theorem ok_root_2_5_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_5.v).add T5_0.v) T1_4 T2_5 T3_2 T4_5 T5_0 suffix3004 = some suffix4372 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_5 T5_0 suffix3005 = some suffix4372
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4005)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3006)
            · exact ok_root_2_5_0_b0
            · exact ok_root_2_5_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
            · exact ok_root_2_5_0_b2
            · exact ok_root_2_5_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_2_5_0_b4
            · exact ok_root_2_5_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_2_5_0_b6
            · exact ok_root_2_5_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_2_5_0_b8
            · exact ok_root_2_5_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
            · exact ok_root_2_5_0_b10
            · exact ok_root_2_5_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
            · exact ok_root_2_5_0_b12
            · exact ok_root_2_5_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3877)
            · exact ok_root_2_5_0_b14
            · exact ok_root_2_5_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_2_5_0_b16
            · exact ok_root_2_5_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
            · exact ok_root_2_5_0_b18
            · exact ok_root_2_5_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
            · exact ok_root_2_5_0_b20
            · exact ok_root_2_5_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
            · exact ok_root_2_5_0_b22
            · exact ok_root_2_5_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_2_5_0_b24
            · exact ok_root_2_5_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4249)
            · exact ok_root_2_5_0_b26
            · exact ok_root_2_5_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
            · exact ok_root_2_5_0_b28
            · exact ok_root_2_5_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
            · exact ok_root_2_5_0_b30
            · exact ok_root_2_5_0_b31

private theorem ok_root_2_5_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_1.l suffix4373 = some suffix4377 := by decide +kernel

private theorem ok_root_2_5_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_1.r suffix4377 = some suffix4377 := by decide +kernel

private theorem ok_root_2_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_1.l suffix4377 = some suffix4535 := by decide +kernel

private theorem ok_root_2_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_1.r suffix4535 = some suffix4536 := by decide +kernel

private theorem ok_root_2_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_1.l suffix4536 = some suffix4539 := by decide +kernel

private theorem ok_root_2_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_1.r suffix4539 = some suffix4539 := by decide +kernel

private theorem ok_root_2_5_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.l suffix4540 = some suffix4541 := by decide +kernel

private theorem ok_root_2_5_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.r suffix4541 = some suffix4541 := by decide +kernel

private theorem ok_root_2_5_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.l suffix4541 = some suffix4542 := by decide +kernel

private theorem ok_root_2_5_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.r suffix4542 = some suffix4543 := by decide +kernel

private theorem ok_root_2_5_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.l suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_2_5_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.r suffix4544 = some suffix4544 := by decide +kernel

private theorem ok_root_2_5_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.l suffix4544 = some suffix4545 := by decide +kernel

private theorem ok_root_2_5_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.r suffix4545 = some suffix4546 := by decide +kernel

private theorem ok_root_2_5_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.l suffix4546 = some suffix4563 := by decide +kernel

private theorem ok_root_2_5_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.r suffix4563 = some suffix4564 := by decide +kernel

private theorem ok_root_2_5_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.l suffix4564 = some suffix4597 := by decide +kernel

private theorem ok_root_2_5_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.r suffix4597 = some suffix4598 := by decide +kernel

private theorem ok_root_2_5_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.l suffix4598 = some suffix4604 := by decide +kernel

private theorem ok_root_2_5_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.r suffix4604 = some suffix4605 := by decide +kernel

private theorem ok_root_2_5_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.l suffix4605 = some suffix4632 := by decide +kernel

private theorem ok_root_2_5_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.r suffix4632 = some suffix4633 := by decide +kernel

private theorem ok_root_2_5_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.l suffix4633 = some suffix4634 := by decide +kernel

private theorem ok_root_2_5_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.r suffix4634 = some suffix4634 := by decide +kernel

private theorem ok_root_2_5_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.l suffix4634 = some suffix4659 := by decide +kernel

private theorem ok_root_2_5_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.r suffix4659 = some suffix4660 := by decide +kernel

private theorem ok_root_2_5_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.l suffix4660 = some suffix4661 := by decide +kernel

private theorem ok_root_2_5_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.r suffix4661 = some suffix4661 := by decide +kernel

private theorem ok_root_2_5_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.l suffix4661 = some suffix4677 := by decide +kernel

private theorem ok_root_2_5_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.r suffix4677 = some suffix4678 := by decide +kernel

private theorem ok_root_2_5_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.l suffix4678 = some suffix4703 := by decide +kernel

private theorem ok_root_2_5_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.r suffix4703 = some suffix4704 := by decide +kernel

private theorem ok_root_2_5_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.l suffix4704 = some suffix4737 := by decide +kernel

private theorem ok_root_2_5_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.r suffix4737 = some suffix4764 := by decide +kernel

private theorem ok_root_2_5_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.l suffix4764 = some suffix4778 := by decide +kernel

private theorem ok_root_2_5_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.r suffix4778 = some suffix4779 := by decide +kernel

private theorem ok_root_2_5_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.l suffix4779 = some suffix4812 := by decide +kernel

private theorem ok_root_2_5_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.r suffix4812 = some suffix4832 := by decide +kernel

private theorem ok_root_2_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.l suffix4539 = some suffix4832 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.l suffix4540 = some suffix4832
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
            · exact ok_root_2_5_1_b6_b0
            · exact ok_root_2_5_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_2_5_1_b6_b2
            · exact ok_root_2_5_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
            · exact ok_root_2_5_1_b6_b4
            · exact ok_root_2_5_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_2_5_1_b6_b6
            · exact ok_root_2_5_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4563)
            · exact ok_root_2_5_1_b6_b8
            · exact ok_root_2_5_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_2_5_1_b6_b10
            · exact ok_root_2_5_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
            · exact ok_root_2_5_1_b6_b12
            · exact ok_root_2_5_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
            · exact ok_root_2_5_1_b6_b14
            · exact ok_root_2_5_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_2_5_1_b6_b16
            · exact ok_root_2_5_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
            · exact ok_root_2_5_1_b6_b18
            · exact ok_root_2_5_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4661)
            · exact ok_root_2_5_1_b6_b20
            · exact ok_root_2_5_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4677)
            · exact ok_root_2_5_1_b6_b22
            · exact ok_root_2_5_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_2_5_1_b6_b24
            · exact ok_root_2_5_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4737)
            · exact ok_root_2_5_1_b6_b26
            · exact ok_root_2_5_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
            · exact ok_root_2_5_1_b6_b28
            · exact ok_root_2_5_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4812)
            · exact ok_root_2_5_1_b6_b30
            · exact ok_root_2_5_1_b6_b31

private theorem ok_root_2_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.r suffix4832 = some suffix4837 := by decide +kernel

private theorem ok_root_2_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_1.l suffix4837 = some suffix4838 := by decide +kernel

private theorem ok_root_2_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_1.r suffix4838 = some suffix4838 := by decide +kernel

private theorem ok_root_2_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_1.l suffix4838 = some suffix5010 := by decide +kernel

private theorem ok_root_2_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_1.r suffix5010 = some suffix5015 := by decide +kernel

private theorem ok_root_2_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_1.l suffix5015 = some suffix5016 := by decide +kernel

private theorem ok_root_2_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_1.r suffix5016 = some suffix5017 := by decide +kernel

private theorem ok_root_2_5_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5018 = some suffix5019 := by decide +kernel

private theorem ok_root_2_5_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5019 = some suffix5020 := by decide +kernel

private theorem ok_root_2_5_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5020 = some suffix5053 := by decide +kernel

private theorem ok_root_2_5_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5053 = some suffix5086 := by decide +kernel

private theorem ok_root_2_5_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5086 = some suffix5087 := by decide +kernel

private theorem ok_root_2_5_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5087 = some suffix5088 := by decide +kernel

private theorem ok_root_2_5_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5088 = some suffix5119 := by decide +kernel

private theorem ok_root_2_5_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5119 = some suffix5148 := by decide +kernel

private theorem ok_root_2_5_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5148 = some suffix5149 := by decide +kernel

private theorem ok_root_2_5_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5149 = some suffix5150 := by decide +kernel

private theorem ok_root_2_5_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5150 = some suffix5151 := by decide +kernel

private theorem ok_root_2_5_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5151 = some suffix5152 := by decide +kernel

private theorem ok_root_2_5_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5152 = some suffix5153 := by decide +kernel

private theorem ok_root_2_5_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5153 = some suffix5154 := by decide +kernel

private theorem ok_root_2_5_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5154 = some suffix5155 := by decide +kernel

private theorem ok_root_2_5_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5155 = some suffix5156 := by decide +kernel

private theorem ok_root_2_5_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5156 = some suffix5157 := by decide +kernel

private theorem ok_root_2_5_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5157 = some suffix5158 := by decide +kernel

private theorem ok_root_2_5_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5158 = some suffix5191 := by decide +kernel

private theorem ok_root_2_5_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5191 = some suffix5224 := by decide +kernel

private theorem ok_root_2_5_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5224 = some suffix5225 := by decide +kernel

private theorem ok_root_2_5_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5225 = some suffix5226 := by decide +kernel

private theorem ok_root_2_5_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5226 = some suffix5259 := by decide +kernel

private theorem ok_root_2_5_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5259 = some suffix5292 := by decide +kernel

private theorem ok_root_2_5_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5292 = some suffix5293 := by decide +kernel

private theorem ok_root_2_5_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5293 = some suffix5294 := by decide +kernel

private theorem ok_root_2_5_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5294 = some suffix5327 := by decide +kernel

private theorem ok_root_2_5_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5327 = some suffix5360 := by decide +kernel

private theorem ok_root_2_5_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5360 = some suffix5361 := by decide +kernel

private theorem ok_root_2_5_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5361 = some suffix5362 := by decide +kernel

private theorem ok_root_2_5_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5362 = some suffix5393 := by decide +kernel

private theorem ok_root_2_5_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5393 = some suffix5426 := by decide +kernel

private theorem ok_root_2_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.l suffix5017 = some suffix5426 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.l suffix5018 = some suffix5426
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5019)
            · exact ok_root_2_5_1_b14_b0
            · exact ok_root_2_5_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5053)
            · exact ok_root_2_5_1_b14_b2
            · exact ok_root_2_5_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5087)
            · exact ok_root_2_5_1_b14_b4
            · exact ok_root_2_5_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_2_5_1_b14_b6
            · exact ok_root_2_5_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_2_5_1_b14_b8
            · exact ok_root_2_5_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5151)
            · exact ok_root_2_5_1_b14_b10
            · exact ok_root_2_5_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_2_5_1_b14_b12
            · exact ok_root_2_5_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_2_5_1_b14_b14
            · exact ok_root_2_5_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5292)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5157)
            · exact ok_root_2_5_1_b14_b16
            · exact ok_root_2_5_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_2_5_1_b14_b18
            · exact ok_root_2_5_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
            · exact ok_root_2_5_1_b14_b20
            · exact ok_root_2_5_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5259)
            · exact ok_root_2_5_1_b14_b22
            · exact ok_root_2_5_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
            · exact ok_root_2_5_1_b14_b24
            · exact ok_root_2_5_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
            · exact ok_root_2_5_1_b14_b26
            · exact ok_root_2_5_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
            · exact ok_root_2_5_1_b14_b28
            · exact ok_root_2_5_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
            · exact ok_root_2_5_1_b14_b30
            · exact ok_root_2_5_1_b14_b31

private theorem ok_root_2_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.r suffix5426 = some suffix5464 := by decide +kernel

private theorem ok_root_2_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_1.l suffix5464 = some suffix5464 := by decide +kernel

private theorem ok_root_2_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_1.r suffix5464 = some suffix5464 := by decide +kernel

private theorem ok_root_2_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_1.l suffix5464 = some suffix5501 := by decide +kernel

private theorem ok_root_2_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_1.r suffix5501 = some suffix5501 := by decide +kernel

private theorem ok_root_2_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_1.l suffix5501 = some suffix5501 := by decide +kernel

private theorem ok_root_2_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_1.r suffix5501 = some suffix5501 := by decide +kernel

private theorem ok_root_2_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_1.l suffix5501 = some suffix5627 := by decide +kernel

private theorem ok_root_2_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_5.r T5_1.r suffix5627 = some suffix5628 := by decide +kernel

private theorem ok_root_2_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_1.l suffix5628 = some suffix5629 := by decide +kernel

private theorem ok_root_2_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_5.l T5_1.r suffix5629 = some suffix5629 := by decide +kernel

private theorem ok_root_2_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_1.l suffix5629 = some suffix5706 := by decide +kernel

private theorem ok_root_2_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_5.r T5_1.r suffix5706 = some suffix5708 := by decide +kernel

private theorem ok_root_2_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_1.l suffix5708 = some suffix5709 := by decide +kernel

private theorem ok_root_2_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_5.l T5_1.r suffix5709 = some suffix5709 := by decide +kernel

private theorem ok_root_2_5_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5710 = some suffix5711 := by decide +kernel

private theorem ok_root_2_5_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5711 = some suffix5712 := by decide +kernel

private theorem ok_root_2_5_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5712 = some suffix5745 := by decide +kernel

private theorem ok_root_2_5_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5745 = some suffix5776 := by decide +kernel

private theorem ok_root_2_5_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5776 = some suffix5777 := by decide +kernel

private theorem ok_root_2_5_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5777 = some suffix5778 := by decide +kernel

private theorem ok_root_2_5_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5778 = some suffix5811 := by decide +kernel

private theorem ok_root_2_5_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5811 = some suffix5844 := by decide +kernel

private theorem ok_root_2_5_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5844 = some suffix5845 := by decide +kernel

private theorem ok_root_2_5_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5845 = some suffix5846 := by decide +kernel

private theorem ok_root_2_5_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5846 = some suffix5877 := by decide +kernel

private theorem ok_root_2_5_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5877 = some suffix5902 := by decide +kernel

private theorem ok_root_2_5_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5902 = some suffix5903 := by decide +kernel

private theorem ok_root_2_5_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5903 = some suffix5904 := by decide +kernel

private theorem ok_root_2_5_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5904 = some suffix5937 := by decide +kernel

private theorem ok_root_2_5_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5937 = some suffix5970 := by decide +kernel

private theorem ok_root_2_5_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5970 = some suffix5971 := by decide +kernel

private theorem ok_root_2_5_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5971 = some suffix5971 := by decide +kernel

private theorem ok_root_2_5_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5971 = some suffix5972 := by decide +kernel

private theorem ok_root_2_5_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5972 = some suffix5973 := by decide +kernel

private theorem ok_root_2_5_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5973 = some suffix5974 := by decide +kernel

private theorem ok_root_2_5_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5974 = some suffix5974 := by decide +kernel

private theorem ok_root_2_5_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5974 = some suffix5975 := by decide +kernel

private theorem ok_root_2_5_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5975 = some suffix5976 := by decide +kernel

private theorem ok_root_2_5_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5976 = some suffix5976 := by decide +kernel

private theorem ok_root_2_5_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5976 = some suffix5976 := by decide +kernel

private theorem ok_root_2_5_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5976 = some suffix5977 := by decide +kernel

private theorem ok_root_2_5_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5977 = some suffix5978 := by decide +kernel

private theorem ok_root_2_5_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5978 = some suffix5978 := by decide +kernel

private theorem ok_root_2_5_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5978 = some suffix5978 := by decide +kernel

private theorem ok_root_2_5_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5978 = some suffix5979 := by decide +kernel

private theorem ok_root_2_5_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5979 = some suffix5980 := by decide +kernel

private theorem ok_root_2_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.l suffix5709 = some suffix5980 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.l suffix5710 = some suffix5980
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
            · exact ok_root_2_5_1_b30_b0
            · exact ok_root_2_5_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
            · exact ok_root_2_5_1_b30_b2
            · exact ok_root_2_5_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5777)
            · exact ok_root_2_5_1_b30_b4
            · exact ok_root_2_5_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
            · exact ok_root_2_5_1_b30_b6
            · exact ok_root_2_5_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_2_5_1_b30_b8
            · exact ok_root_2_5_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
            · exact ok_root_2_5_1_b30_b10
            · exact ok_root_2_5_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5903)
            · exact ok_root_2_5_1_b30_b12
            · exact ok_root_2_5_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
            · exact ok_root_2_5_1_b30_b14
            · exact ok_root_2_5_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
            · exact ok_root_2_5_1_b30_b16
            · exact ok_root_2_5_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5972)
            · exact ok_root_2_5_1_b30_b18
            · exact ok_root_2_5_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
            · exact ok_root_2_5_1_b30_b20
            · exact ok_root_2_5_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5975)
            · exact ok_root_2_5_1_b30_b22
            · exact ok_root_2_5_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
            · exact ok_root_2_5_1_b30_b24
            · exact ok_root_2_5_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
            · exact ok_root_2_5_1_b30_b26
            · exact ok_root_2_5_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
            · exact ok_root_2_5_1_b30_b28
            · exact ok_root_2_5_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_2_5_1_b30_b30
            · exact ok_root_2_5_1_b30_b31

private theorem ok_root_2_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_5.r T5_1.r suffix5980 = some suffix5992 := by decide +kernel

private theorem ok_root_2_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_5.v).add T5_1.v) T1_4 T2_5 T3_2 T4_5 T5_1 suffix4372 = some suffix5992 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_5 T5_1 suffix4373 = some suffix5992
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_2_5_1_b0
            · exact ok_root_2_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4535)
            · exact ok_root_2_5_1_b2
            · exact ok_root_2_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
            · exact ok_root_2_5_1_b4
            · exact ok_root_2_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4832)
            · exact ok_root_2_5_1_b6
            · exact ok_root_2_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4838)
            · exact ok_root_2_5_1_b8
            · exact ok_root_2_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
            · exact ok_root_2_5_1_b10
            · exact ok_root_2_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
            · exact ok_root_2_5_1_b12
            · exact ok_root_2_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5426)
            · exact ok_root_2_5_1_b14
            · exact ok_root_2_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5628)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
            · exact ok_root_2_5_1_b16
            · exact ok_root_2_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
            · exact ok_root_2_5_1_b18
            · exact ok_root_2_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5501)
            · exact ok_root_2_5_1_b20
            · exact ok_root_2_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
            · exact ok_root_2_5_1_b22
            · exact ok_root_2_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5629)
            · exact ok_root_2_5_1_b24
            · exact ok_root_2_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
            · exact ok_root_2_5_1_b26
            · exact ok_root_2_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
            · exact ok_root_2_5_1_b28
            · exact ok_root_2_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_2_5_1_b30
            · exact ok_root_2_5_1_b31

private theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix5992 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_4 : run_root_2_5 T5_4 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix5994 = some suffix5994 := by decide +kernel

private theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix5994 = some suffix5995 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix3004 = some suffix5995 := by
  have h12 : allH [] run_root_2_5 suffix5995 = some suffix5995 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

private noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_6.v).add v.v) T1_4 T2_5 T3_2 T4_6 v

private theorem ok_root_2_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_0.l suffix5996 = some suffix6005 := by decide +kernel

private theorem ok_root_2_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_0.r suffix6005 = some suffix6208 := by decide +kernel

private theorem ok_root_2_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_0.l suffix6208 = some suffix6209 := by decide +kernel

private theorem ok_root_2_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_0.r suffix6209 = some suffix6210 := by decide +kernel

private theorem ok_root_2_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_6.l T5_0.l suffix6210 = some suffix6215 := by decide +kernel

private theorem ok_root_2_6_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.l suffix6216 = some suffix6217 := by decide +kernel

private theorem ok_root_2_6_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.r suffix6217 = some suffix6218 := by decide +kernel

private theorem ok_root_2_6_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.l suffix6218 = some suffix6219 := by decide +kernel

private theorem ok_root_2_6_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.r suffix6219 = some suffix6220 := by decide +kernel

private theorem ok_root_2_6_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.l suffix6220 = some suffix6221 := by decide +kernel

private theorem ok_root_2_6_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.r suffix6221 = some suffix6222 := by decide +kernel

private theorem ok_root_2_6_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.l suffix6222 = some suffix6222 := by decide +kernel

private theorem ok_root_2_6_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.r suffix6222 = some suffix6223 := by decide +kernel

private theorem ok_root_2_6_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.l suffix6223 = some suffix6224 := by decide +kernel

private theorem ok_root_2_6_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.r suffix6224 = some suffix6257 := by decide +kernel

private theorem ok_root_2_6_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.l suffix6257 = some suffix6258 := by decide +kernel

private theorem ok_root_2_6_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.r suffix6258 = some suffix6259 := by decide +kernel

private theorem ok_root_2_6_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.l suffix6259 = some suffix6260 := by decide +kernel

private theorem ok_root_2_6_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.r suffix6260 = some suffix6282 := by decide +kernel

private theorem ok_root_2_6_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.l suffix6282 = some suffix6282 := by decide +kernel

private theorem ok_root_2_6_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.r suffix6282 = some suffix6283 := by decide +kernel

private theorem ok_root_2_6_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.l suffix6283 = some suffix6315 := by decide +kernel

private theorem ok_root_2_6_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.r suffix6315 = some suffix6348 := by decide +kernel

private theorem ok_root_2_6_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.l suffix6348 = some suffix6349 := by decide +kernel

private theorem ok_root_2_6_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.r suffix6349 = some suffix6350 := by decide +kernel

private theorem ok_root_2_6_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.l suffix6350 = some suffix6361 := by decide +kernel

private theorem ok_root_2_6_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.r suffix6361 = some suffix6390 := by decide +kernel

private theorem ok_root_2_6_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.l suffix6390 = some suffix6391 := by decide +kernel

private theorem ok_root_2_6_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.r suffix6391 = some suffix6392 := by decide +kernel

private theorem ok_root_2_6_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.l suffix6392 = some suffix6424 := by decide +kernel

private theorem ok_root_2_6_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.r suffix6424 = some suffix6457 := by decide +kernel

private theorem ok_root_2_6_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.l suffix6457 = some suffix6458 := by decide +kernel

private theorem ok_root_2_6_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.r suffix6458 = some suffix6491 := by decide +kernel

private theorem ok_root_2_6_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.l suffix6491 = some suffix6509 := by decide +kernel

private theorem ok_root_2_6_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.r suffix6509 = some suffix6542 := by decide +kernel

private theorem ok_root_2_6_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.l suffix6542 = some suffix6543 := by decide +kernel

private theorem ok_root_2_6_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.r suffix6543 = some suffix6570 := by decide +kernel

private theorem ok_root_2_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.r T4_6.l T5_0.r suffix6215 = some suffix6570 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.r T4_6.l T5_0.r suffix6216 = some suffix6570
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6283)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
            · exact ok_root_2_6_0_b5_b0
            · exact ok_root_2_6_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
            · exact ok_root_2_6_0_b5_b2
            · exact ok_root_2_6_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
            · exact ok_root_2_6_0_b5_b4
            · exact ok_root_2_6_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
            · exact ok_root_2_6_0_b5_b6
            · exact ok_root_2_6_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
            · exact ok_root_2_6_0_b5_b8
            · exact ok_root_2_6_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6258)
            · exact ok_root_2_6_0_b5_b10
            · exact ok_root_2_6_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6260)
            · exact ok_root_2_6_0_b5_b12
            · exact ok_root_2_6_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6282)
            · exact ok_root_2_6_0_b5_b14
            · exact ok_root_2_6_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
            · exact ok_root_2_6_0_b5_b16
            · exact ok_root_2_6_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6349)
            · exact ok_root_2_6_0_b5_b18
            · exact ok_root_2_6_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6361)
            · exact ok_root_2_6_0_b5_b20
            · exact ok_root_2_6_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6391)
            · exact ok_root_2_6_0_b5_b22
            · exact ok_root_2_6_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6424)
            · exact ok_root_2_6_0_b5_b24
            · exact ok_root_2_6_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
            · exact ok_root_2_6_0_b5_b26
            · exact ok_root_2_6_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
            · exact ok_root_2_6_0_b5_b28
            · exact ok_root_2_6_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6543)
            · exact ok_root_2_6_0_b5_b30
            · exact ok_root_2_6_0_b5_b31

private theorem ok_root_2_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_6.r T5_0.l suffix6570 = some suffix6570 := by decide +kernel

private theorem ok_root_2_6_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.r T4_6.r T5_0.r suffix6570 = some suffix6577 := by decide +kernel

private theorem ok_root_2_6_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.l T4_6.l T5_0.l suffix6577 = some suffix6578 := by decide +kernel

private theorem ok_root_2_6_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.l T4_6.l T5_0.r suffix6578 = some suffix6637 := by decide +kernel

private theorem ok_root_2_6_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.l T4_6.r T5_0.l suffix6637 = some suffix6637 := by decide +kernel

private theorem ok_root_2_6_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.l T4_6.r T5_0.r suffix6637 = some suffix6638 := by decide +kernel

private theorem ok_root_2_6_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.r T4_6.l T5_0.l suffix6638 = some suffix6639 := by decide +kernel

private theorem ok_root_2_6_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.r T4_6.l T5_0.r suffix6639 = some suffix6783 := by decide +kernel

private theorem ok_root_2_6_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_2.r T4_6.r T5_0.l suffix6783 = some suffix6783 := by decide +kernel

private theorem ok_root_2_6_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_2.r T4_6.r T5_0.r suffix6783 = some suffix6786 := by decide +kernel

private theorem ok_root_2_6_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.l T4_6.l T5_0.l suffix6786 = some suffix6787 := by decide +kernel

private theorem ok_root_2_6_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.l T4_6.l T5_0.r suffix6787 = some suffix6958 := by decide +kernel

private theorem ok_root_2_6_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.l T4_6.r T5_0.l suffix6958 = some suffix6959 := by decide +kernel

private theorem ok_root_2_6_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.l T4_6.r T5_0.r suffix6959 = some suffix6966 := by decide +kernel

private theorem ok_root_2_6_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.r T4_6.l T5_0.l suffix6966 = some suffix6967 := by decide +kernel

private theorem ok_root_2_6_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.l suffix6968 = some suffix6969 := by decide +kernel

private theorem ok_root_2_6_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.r suffix6969 = some suffix7002 := by decide +kernel

private theorem ok_root_2_6_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.l suffix7002 = some suffix7003 := by decide +kernel

private theorem ok_root_2_6_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.r suffix7003 = some suffix7004 := by decide +kernel

private theorem ok_root_2_6_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.l suffix7004 = some suffix7005 := by decide +kernel

private theorem ok_root_2_6_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.r suffix7005 = some suffix7034 := by decide +kernel

private theorem ok_root_2_6_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.l suffix7034 = some suffix7035 := by decide +kernel

private theorem ok_root_2_6_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.r suffix7035 = some suffix7066 := by decide +kernel

private theorem ok_root_2_6_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.l suffix7066 = some suffix7067 := by decide +kernel

private theorem ok_root_2_6_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.r suffix7067 = some suffix7100 := by decide +kernel

private theorem ok_root_2_6_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.l suffix7100 = some suffix7101 := by decide +kernel

private theorem ok_root_2_6_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.r suffix7101 = some suffix7134 := by decide +kernel

private theorem ok_root_2_6_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.l suffix7134 = some suffix7135 := by decide +kernel

private theorem ok_root_2_6_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.r suffix7135 = some suffix7168 := by decide +kernel

private theorem ok_root_2_6_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.l suffix7168 = some suffix7169 := by decide +kernel

private theorem ok_root_2_6_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.r suffix7169 = some suffix7202 := by decide +kernel

private theorem ok_root_2_6_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.l suffix7202 = some suffix7203 := by decide +kernel

private theorem ok_root_2_6_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.l T5_0.r.r suffix7203 = some suffix7204 := by decide +kernel

private theorem ok_root_2_6_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.l suffix7204 = some suffix7205 := by decide +kernel

private theorem ok_root_2_6_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.r T5_0.r.r suffix7205 = some suffix7206 := by decide +kernel

private theorem ok_root_2_6_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.l suffix7206 = some suffix7207 := by decide +kernel

private theorem ok_root_2_6_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.l T5_0.r.r suffix7207 = some suffix7208 := by decide +kernel

private theorem ok_root_2_6_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.l suffix7208 = some suffix7209 := by decide +kernel

private theorem ok_root_2_6_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.r T5_0.r.r suffix7209 = some suffix7210 := by decide +kernel

private theorem ok_root_2_6_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.l suffix7210 = some suffix7211 := by decide +kernel

private theorem ok_root_2_6_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.l T5_0.r.r suffix7211 = some suffix7244 := by decide +kernel

private theorem ok_root_2_6_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.l suffix7244 = some suffix7245 := by decide +kernel

private theorem ok_root_2_6_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.r T5_0.r.r suffix7245 = some suffix7278 := by decide +kernel

private theorem ok_root_2_6_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.l suffix7278 = some suffix7279 := by decide +kernel

private theorem ok_root_2_6_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.l T5_0.r.r suffix7279 = some suffix7308 := by decide +kernel

private theorem ok_root_2_6_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.l suffix7308 = some suffix7309 := by decide +kernel

private theorem ok_root_2_6_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.r T5_0.r.r suffix7309 = some suffix7342 := by decide +kernel

private theorem ok_root_2_6_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.r T4_6.l T5_0.r suffix6967 = some suffix7342 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.l T3_2.r T4_6.l T5_0.r suffix6968 = some suffix7342
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
            · exact ok_root_2_6_0_b21_b0
            · exact ok_root_2_6_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7003)
            · exact ok_root_2_6_0_b21_b2
            · exact ok_root_2_6_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7005)
            · exact ok_root_2_6_0_b21_b4
            · exact ok_root_2_6_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7035)
            · exact ok_root_2_6_0_b21_b6
            · exact ok_root_2_6_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
            · exact ok_root_2_6_0_b21_b8
            · exact ok_root_2_6_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
            · exact ok_root_2_6_0_b21_b10
            · exact ok_root_2_6_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
            · exact ok_root_2_6_0_b21_b12
            · exact ok_root_2_6_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_2_6_0_b21_b14
            · exact ok_root_2_6_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_2_6_0_b21_b16
            · exact ok_root_2_6_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_2_6_0_b21_b18
            · exact ok_root_2_6_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7207)
            · exact ok_root_2_6_0_b21_b20
            · exact ok_root_2_6_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7209)
            · exact ok_root_2_6_0_b21_b22
            · exact ok_root_2_6_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7211)
            · exact ok_root_2_6_0_b21_b24
            · exact ok_root_2_6_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7245)
            · exact ok_root_2_6_0_b21_b26
            · exact ok_root_2_6_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7279)
            · exact ok_root_2_6_0_b21_b28
            · exact ok_root_2_6_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7309)
            · exact ok_root_2_6_0_b21_b30
            · exact ok_root_2_6_0_b21_b31

private theorem ok_root_2_6_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_0.l suffix7342 = some suffix7343 := by decide +kernel

private theorem ok_root_2_6_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_0.r suffix7343 = some suffix7366 := by decide +kernel

private theorem ok_root_2_6_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_0.l suffix7366 = some suffix7367 := by decide +kernel

private theorem ok_root_2_6_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_0.r suffix7367 = some suffix7459 := by decide +kernel

private theorem ok_root_2_6_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_0.l suffix7459 = some suffix7459 := by decide +kernel

private theorem ok_root_2_6_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_0.r suffix7459 = some suffix7462 := by decide +kernel

private theorem ok_root_2_6_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.l suffix7462 = some suffix7463 := by decide +kernel

private theorem ok_root_2_6_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.l suffix7464 = some suffix7465 := by decide +kernel

private theorem ok_root_2_6_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.r suffix7465 = some suffix7498 := by decide +kernel

private theorem ok_root_2_6_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.l suffix7498 = some suffix7499 := by decide +kernel

private theorem ok_root_2_6_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.r suffix7499 = some suffix7532 := by decide +kernel

private theorem ok_root_2_6_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.l suffix7532 = some suffix7533 := by decide +kernel

private theorem ok_root_2_6_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.r suffix7533 = some suffix7566 := by decide +kernel

private theorem ok_root_2_6_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.l suffix7566 = some suffix7567 := by decide +kernel

private theorem ok_root_2_6_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.r suffix7567 = some suffix7600 := by decide +kernel

private theorem ok_root_2_6_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.l suffix7600 = some suffix7601 := by decide +kernel

private theorem ok_root_2_6_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.r suffix7601 = some suffix7602 := by decide +kernel

private theorem ok_root_2_6_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.l suffix7602 = some suffix7602 := by decide +kernel

private theorem ok_root_2_6_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.r suffix7602 = some suffix7603 := by decide +kernel

private theorem ok_root_2_6_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.l suffix7603 = some suffix7604 := by decide +kernel

private theorem ok_root_2_6_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.r suffix7604 = some suffix7605 := by decide +kernel

private theorem ok_root_2_6_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.l suffix7605 = some suffix7606 := by decide +kernel

private theorem ok_root_2_6_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.r suffix7606 = some suffix7607 := by decide +kernel

private theorem ok_root_2_6_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.l suffix7607 = some suffix7608 := by decide +kernel

private theorem ok_root_2_6_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_0.r.r suffix7608 = some suffix7639 := by decide +kernel

private theorem ok_root_2_6_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.l suffix7639 = some suffix7640 := by decide +kernel

private theorem ok_root_2_6_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_0.r.r suffix7640 = some suffix7671 := by decide +kernel

private theorem ok_root_2_6_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.l suffix7671 = some suffix7672 := by decide +kernel

private theorem ok_root_2_6_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_0.r.r suffix7672 = some suffix7705 := by decide +kernel

private theorem ok_root_2_6_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.l suffix7705 = some suffix7706 := by decide +kernel

private theorem ok_root_2_6_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_0.r.r suffix7706 = some suffix7739 := by decide +kernel

private theorem ok_root_2_6_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.l suffix7739 = some suffix7739 := by decide +kernel

private theorem ok_root_2_6_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_0.r.r suffix7739 = some suffix7740 := by decide +kernel

private theorem ok_root_2_6_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.l suffix7740 = some suffix7740 := by decide +kernel

private theorem ok_root_2_6_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_0.r.r suffix7740 = some suffix7741 := by decide +kernel

private theorem ok_root_2_6_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.l suffix7741 = some suffix7741 := by decide +kernel

private theorem ok_root_2_6_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_0.r.r suffix7741 = some suffix7742 := by decide +kernel

private theorem ok_root_2_6_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.l suffix7742 = some suffix7742 := by decide +kernel

private theorem ok_root_2_6_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_0.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_0.r.r suffix7742 = some suffix7743 := by decide +kernel

private theorem ok_root_2_6_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.r suffix7463 = some suffix7743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.l T5_0.r suffix7464 = some suffix7743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7600)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7465)
            · exact ok_root_2_6_0_b29_b0
            · exact ok_root_2_6_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
            · exact ok_root_2_6_0_b29_b2
            · exact ok_root_2_6_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_2_6_0_b29_b4
            · exact ok_root_2_6_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
            · exact ok_root_2_6_0_b29_b6
            · exact ok_root_2_6_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7601)
            · exact ok_root_2_6_0_b29_b8
            · exact ok_root_2_6_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7602)
            · exact ok_root_2_6_0_b29_b10
            · exact ok_root_2_6_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_2_6_0_b29_b12
            · exact ok_root_2_6_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_2_6_0_b29_b14
            · exact ok_root_2_6_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7608)
            · exact ok_root_2_6_0_b29_b16
            · exact ok_root_2_6_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7640)
            · exact ok_root_2_6_0_b29_b18
            · exact ok_root_2_6_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7672)
            · exact ok_root_2_6_0_b29_b20
            · exact ok_root_2_6_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_2_6_0_b29_b22
            · exact ok_root_2_6_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7739)
            · exact ok_root_2_6_0_b29_b24
            · exact ok_root_2_6_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7740)
            · exact ok_root_2_6_0_b29_b26
            · exact ok_root_2_6_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
            · exact ok_root_2_6_0_b29_b28
            · exact ok_root_2_6_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
            · exact ok_root_2_6_0_b29_b30
            · exact ok_root_2_6_0_b29_b31

private theorem ok_root_2_6_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_0.l suffix7743 = some suffix7743 := by decide +kernel

private theorem ok_root_2_6_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_0.r suffix7743 = some suffix7760 := by decide +kernel

private theorem ok_root_2_6_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_6.v).add T5_0.v) T1_4 T2_5 T3_2 T4_6 T5_0 suffix5995 = some suffix7760 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_6 T5_0 suffix5996 = some suffix7760
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6786)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
            · exact ok_root_2_6_0_b0
            · exact ok_root_2_6_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_2_6_0_b2
            · exact ok_root_2_6_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6215)
            · exact ok_root_2_6_0_b4
            · exact ok_root_2_6_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6570)
            · exact ok_root_2_6_0_b6
            · exact ok_root_2_6_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6578)
            · exact ok_root_2_6_0_b8
            · exact ok_root_2_6_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
            · exact ok_root_2_6_0_b10
            · exact ok_root_2_6_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6639)
            · exact ok_root_2_6_0_b12
            · exact ok_root_2_6_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
            · exact ok_root_2_6_0_b14
            · exact ok_root_2_6_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6787)
            · exact ok_root_2_6_0_b16
            · exact ok_root_2_6_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_2_6_0_b18
            · exact ok_root_2_6_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6967)
            · exact ok_root_2_6_0_b20
            · exact ok_root_2_6_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_2_6_0_b22
            · exact ok_root_2_6_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_2_6_0_b24
            · exact ok_root_2_6_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
            · exact ok_root_2_6_0_b26
            · exact ok_root_2_6_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
            · exact ok_root_2_6_0_b28
            · exact ok_root_2_6_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
            · exact ok_root_2_6_0_b30
            · exact ok_root_2_6_0_b31

private theorem ok_root_2_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_1.l suffix7761 = some suffix7872 := by decide +kernel

private theorem ok_root_2_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_6.l T5_1.r suffix7872 = some suffix7873 := by decide +kernel

private theorem ok_root_2_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_1.l suffix7873 = some suffix7875 := by decide +kernel

private theorem ok_root_2_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.l T4_6.r T5_1.r suffix7875 = some suffix7875 := by decide +kernel

private theorem ok_root_2_6_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l suffix7876 = some suffix7877 := by decide +kernel

private theorem ok_root_2_6_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r suffix7877 = some suffix7878 := by decide +kernel

private theorem ok_root_2_6_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l suffix7878 = some suffix7879 := by decide +kernel

private theorem ok_root_2_6_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r suffix7879 = some suffix7879 := by decide +kernel

private theorem ok_root_2_6_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l suffix7879 = some suffix7880 := by decide +kernel

private theorem ok_root_2_6_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r suffix7880 = some suffix7881 := by decide +kernel

private theorem ok_root_2_6_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.l suffix7881 = some suffix7882 := by decide +kernel

private theorem ok_root_2_6_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.r suffix7882 = some suffix7882 := by decide +kernel

private theorem ok_root_2_6_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.l suffix7882 = some suffix7914 := by decide +kernel

private theorem ok_root_2_6_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.r suffix7914 = some suffix7915 := by decide +kernel

private theorem ok_root_2_6_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.l suffix7915 = some suffix7916 := by decide +kernel

private theorem ok_root_2_6_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.r suffix7916 = some suffix7917 := by decide +kernel

private theorem ok_root_2_6_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.l suffix7917 = some suffix7943 := by decide +kernel

private theorem ok_root_2_6_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.r suffix7943 = some suffix7944 := by decide +kernel

private theorem ok_root_2_6_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.l suffix7944 = some suffix7945 := by decide +kernel

private theorem ok_root_2_6_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.r suffix7945 = some suffix7946 := by decide +kernel

private theorem ok_root_2_6_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l suffix7946 = some suffix7973 := by decide +kernel

private theorem ok_root_2_6_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r suffix7973 = some suffix7974 := by decide +kernel

private theorem ok_root_2_6_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l suffix7974 = some suffix7975 := by decide +kernel

private theorem ok_root_2_6_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r suffix7975 = some suffix7976 := by decide +kernel

private theorem ok_root_2_6_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l suffix7976 = some suffix8001 := by decide +kernel

private theorem ok_root_2_6_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r suffix8001 = some suffix8002 := by decide +kernel

private theorem ok_root_2_6_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.l suffix8002 = some suffix8003 := by decide +kernel

private theorem ok_root_2_6_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.r suffix8003 = some suffix8004 := by decide +kernel

private theorem ok_root_2_6_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.l suffix8004 = some suffix8037 := by decide +kernel

private theorem ok_root_2_6_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.r suffix8037 = some suffix8068 := by decide +kernel

private theorem ok_root_2_6_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.l suffix8068 = some suffix8100 := by decide +kernel

private theorem ok_root_2_6_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.r suffix8100 = some suffix8101 := by decide +kernel

private theorem ok_root_2_6_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.l suffix8101 = some suffix8134 := by decide +kernel

private theorem ok_root_2_6_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.r suffix8134 = some suffix8167 := by decide +kernel

private theorem ok_root_2_6_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.l suffix8167 = some suffix8200 := by decide +kernel

private theorem ok_root_2_6_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.r suffix8200 = some suffix8201 := by decide +kernel

private theorem ok_root_2_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.r T4_6.l T5_1.l suffix7875 = some suffix8201 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.r T4_6.l T5_1.l suffix7876 = some suffix8201
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7877)
            · exact ok_root_2_6_1_b4_b0
            · exact ok_root_2_6_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
            · exact ok_root_2_6_1_b4_b2
            · exact ok_root_2_6_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7880)
            · exact ok_root_2_6_1_b4_b4
            · exact ok_root_2_6_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
            · exact ok_root_2_6_1_b4_b6
            · exact ok_root_2_6_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7914)
            · exact ok_root_2_6_1_b4_b8
            · exact ok_root_2_6_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7916)
            · exact ok_root_2_6_1_b4_b10
            · exact ok_root_2_6_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7943)
            · exact ok_root_2_6_1_b4_b12
            · exact ok_root_2_6_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7945)
            · exact ok_root_2_6_1_b4_b14
            · exact ok_root_2_6_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7973)
            · exact ok_root_2_6_1_b4_b16
            · exact ok_root_2_6_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7975)
            · exact ok_root_2_6_1_b4_b18
            · exact ok_root_2_6_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8001)
            · exact ok_root_2_6_1_b4_b20
            · exact ok_root_2_6_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8003)
            · exact ok_root_2_6_1_b4_b22
            · exact ok_root_2_6_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8037)
            · exact ok_root_2_6_1_b4_b24
            · exact ok_root_2_6_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_2_6_1_b4_b26
            · exact ok_root_2_6_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8134)
            · exact ok_root_2_6_1_b4_b28
            · exact ok_root_2_6_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8200)
            · exact ok_root_2_6_1_b4_b30
            · exact ok_root_2_6_1_b4_b31

private theorem ok_root_2_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.r T4_6.l T5_1.r suffix8201 = some suffix8208 := by decide +kernel

private theorem ok_root_2_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.r T4_6.r T5_1.l suffix8208 = some suffix8215 := by decide +kernel

private theorem ok_root_2_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.r T4_6.r T5_1.r suffix8215 = some suffix8216 := by decide +kernel

private theorem ok_root_2_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_6.l T5_1.l suffix8216 = some suffix8406 := by decide +kernel

private theorem ok_root_2_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_6.l T5_1.r suffix8406 = some suffix8412 := by decide +kernel

private theorem ok_root_2_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_6.r T5_1.l suffix8412 = some suffix8414 := by decide +kernel

private theorem ok_root_2_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_6.r T5_1.r suffix8414 = some suffix8414 := by decide +kernel

private theorem ok_root_2_6_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.l suffix8415 = some suffix8448 := by decide +kernel

private theorem ok_root_2_6_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.r suffix8448 = some suffix8478 := by decide +kernel

private theorem ok_root_2_6_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.l suffix8478 = some suffix8479 := by decide +kernel

private theorem ok_root_2_6_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.r suffix8479 = some suffix8480 := by decide +kernel

private theorem ok_root_2_6_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.l suffix8480 = some suffix8512 := by decide +kernel

private theorem ok_root_2_6_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.r suffix8512 = some suffix8544 := by decide +kernel

private theorem ok_root_2_6_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.l suffix8544 = some suffix8545 := by decide +kernel

private theorem ok_root_2_6_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.r suffix8545 = some suffix8546 := by decide +kernel

private theorem ok_root_2_6_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.l suffix8546 = some suffix8547 := by decide +kernel

private theorem ok_root_2_6_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.r suffix8547 = some suffix8548 := by decide +kernel

private theorem ok_root_2_6_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.l suffix8548 = some suffix8549 := by decide +kernel

private theorem ok_root_2_6_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.r suffix8549 = some suffix8550 := by decide +kernel

private theorem ok_root_2_6_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.l suffix8550 = some suffix8551 := by decide +kernel

private theorem ok_root_2_6_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.r suffix8551 = some suffix8552 := by decide +kernel

private theorem ok_root_2_6_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.l suffix8552 = some suffix8553 := by decide +kernel

private theorem ok_root_2_6_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.r suffix8553 = some suffix8554 := by decide +kernel

private theorem ok_root_2_6_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.l suffix8554 = some suffix8587 := by decide +kernel

private theorem ok_root_2_6_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.r suffix8587 = some suffix8620 := by decide +kernel

private theorem ok_root_2_6_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.l suffix8620 = some suffix8653 := by decide +kernel

private theorem ok_root_2_6_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.r suffix8653 = some suffix8684 := by decide +kernel

private theorem ok_root_2_6_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.l suffix8684 = some suffix8717 := by decide +kernel

private theorem ok_root_2_6_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.r suffix8717 = some suffix8750 := by decide +kernel

private theorem ok_root_2_6_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.l suffix8750 = some suffix8783 := by decide +kernel

private theorem ok_root_2_6_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.r suffix8783 = some suffix8816 := by decide +kernel

private theorem ok_root_2_6_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.l suffix8816 = some suffix8849 := by decide +kernel

private theorem ok_root_2_6_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.r suffix8849 = some suffix8882 := by decide +kernel

private theorem ok_root_2_6_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.l suffix8882 = some suffix8908 := by decide +kernel

private theorem ok_root_2_6_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.r suffix8908 = some suffix8937 := by decide +kernel

private theorem ok_root_2_6_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.l suffix8937 = some suffix8970 := by decide +kernel

private theorem ok_root_2_6_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.r suffix8970 = some suffix9003 := by decide +kernel

private theorem ok_root_2_6_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.l suffix9003 = some suffix9034 := by decide +kernel

private theorem ok_root_2_6_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.r suffix9034 = some suffix9067 := by decide +kernel

private theorem ok_root_2_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_6.l T5_1.l suffix8414 = some suffix9067 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.r T3_2.r T4_6.l T5_1.l suffix8415 = some suffix9067
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8554)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8448)
            · exact ok_root_2_6_1_b12_b0
            · exact ok_root_2_6_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8479)
            · exact ok_root_2_6_1_b12_b2
            · exact ok_root_2_6_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
            · exact ok_root_2_6_1_b12_b4
            · exact ok_root_2_6_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8545)
            · exact ok_root_2_6_1_b12_b6
            · exact ok_root_2_6_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8547)
            · exact ok_root_2_6_1_b12_b8
            · exact ok_root_2_6_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8549)
            · exact ok_root_2_6_1_b12_b10
            · exact ok_root_2_6_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
            · exact ok_root_2_6_1_b12_b12
            · exact ok_root_2_6_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
            · exact ok_root_2_6_1_b12_b14
            · exact ok_root_2_6_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8816)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8587)
            · exact ok_root_2_6_1_b12_b16
            · exact ok_root_2_6_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
            · exact ok_root_2_6_1_b12_b18
            · exact ok_root_2_6_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8717)
            · exact ok_root_2_6_1_b12_b20
            · exact ok_root_2_6_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
            · exact ok_root_2_6_1_b12_b22
            · exact ok_root_2_6_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8849)
            · exact ok_root_2_6_1_b12_b24
            · exact ok_root_2_6_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
            · exact ok_root_2_6_1_b12_b26
            · exact ok_root_2_6_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8970)
            · exact ok_root_2_6_1_b12_b28
            · exact ok_root_2_6_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9034)
            · exact ok_root_2_6_1_b12_b30
            · exact ok_root_2_6_1_b12_b31

private theorem ok_root_2_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_6.l T5_1.r suffix9067 = some suffix9209 := by decide +kernel

private theorem ok_root_2_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_6.r T5_1.l suffix9209 = some suffix9218 := by decide +kernel

private theorem ok_root_2_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_6.r T5_1.r suffix9218 = some suffix9222 := by decide +kernel

private theorem ok_root_2_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_6.l T5_1.l suffix9222 = some suffix9327 := by decide +kernel

private theorem ok_root_2_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_6.l T5_1.r suffix9327 = some suffix9328 := by decide +kernel

private theorem ok_root_2_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_6.r T5_1.l suffix9328 = some suffix9332 := by decide +kernel

private theorem ok_root_2_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_6.r T5_1.r suffix9332 = some suffix9332 := by decide +kernel

private theorem ok_root_2_6_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l suffix9333 = some suffix9361 := by decide +kernel

private theorem ok_root_2_6_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r suffix9361 = some suffix9362 := by decide +kernel

private theorem ok_root_2_6_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l suffix9362 = some suffix9386 := by decide +kernel

private theorem ok_root_2_6_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r suffix9386 = some suffix9387 := by decide +kernel

private theorem ok_root_2_6_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l suffix9387 = some suffix9417 := by decide +kernel

private theorem ok_root_2_6_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r suffix9417 = some suffix9418 := by decide +kernel

private theorem ok_root_2_6_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.l suffix9418 = some suffix9419 := by decide +kernel

private theorem ok_root_2_6_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.r suffix9419 = some suffix9420 := by decide +kernel

private theorem ok_root_2_6_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.l suffix9420 = some suffix9453 := by decide +kernel

private theorem ok_root_2_6_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.r suffix9453 = some suffix9484 := by decide +kernel

private theorem ok_root_2_6_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.l suffix9484 = some suffix9517 := by decide +kernel

private theorem ok_root_2_6_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.r suffix9517 = some suffix9546 := by decide +kernel

private theorem ok_root_2_6_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.l suffix9546 = some suffix9579 := by decide +kernel

private theorem ok_root_2_6_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.r suffix9579 = some suffix9612 := by decide +kernel

private theorem ok_root_2_6_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.l suffix9612 = some suffix9645 := by decide +kernel

private theorem ok_root_2_6_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.r suffix9645 = some suffix9678 := by decide +kernel

private theorem ok_root_2_6_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.l suffix9678 = some suffix9679 := by decide +kernel

private theorem ok_root_2_6_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.l T5_1.l.r suffix9679 = some suffix9680 := by decide +kernel

private theorem ok_root_2_6_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.l suffix9680 = some suffix9681 := by decide +kernel

private theorem ok_root_2_6_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_2.r.l T4_6.l.r T5_1.l.r suffix9681 = some suffix9682 := by decide +kernel

private theorem ok_root_2_6_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.l suffix9682 = some suffix9683 := by decide +kernel

private theorem ok_root_2_6_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.l T5_1.l.r suffix9683 = some suffix9684 := by decide +kernel

private theorem ok_root_2_6_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.l suffix9684 = some suffix9685 := by decide +kernel

private theorem ok_root_2_6_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_2.r.r T4_6.l.r T5_1.l.r suffix9685 = some suffix9686 := by decide +kernel

private theorem ok_root_2_6_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.l suffix9686 = some suffix9718 := by decide +kernel

private theorem ok_root_2_6_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.l T5_1.l.r suffix9718 = some suffix9734 := by decide +kernel

private theorem ok_root_2_6_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.l suffix9734 = some suffix9765 := by decide +kernel

private theorem ok_root_2_6_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_2.r.l T4_6.l.r T5_1.l.r suffix9765 = some suffix9776 := by decide +kernel

private theorem ok_root_2_6_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.l suffix9776 = some suffix9809 := by decide +kernel

private theorem ok_root_2_6_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.l T5_1.l.r suffix9809 = some suffix9839 := by decide +kernel

private theorem ok_root_2_6_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.l suffix9839 = some suffix9872 := by decide +kernel

private theorem ok_root_2_6_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_2.r.r T4_6.l.r T5_1.l.r suffix9872 = some suffix9904 := by decide +kernel

private theorem ok_root_2_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_6.l T5_1.l suffix9332 = some suffix9904 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.l T3_2.r T4_6.l T5_1.l suffix9333 = some suffix9904
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9420)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9361)
            · exact ok_root_2_6_1_b20_b0
            · exact ok_root_2_6_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
            · exact ok_root_2_6_1_b20_b2
            · exact ok_root_2_6_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9417)
            · exact ok_root_2_6_1_b20_b4
            · exact ok_root_2_6_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9419)
            · exact ok_root_2_6_1_b20_b6
            · exact ok_root_2_6_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9453)
            · exact ok_root_2_6_1_b20_b8
            · exact ok_root_2_6_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9517)
            · exact ok_root_2_6_1_b20_b10
            · exact ok_root_2_6_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9579)
            · exact ok_root_2_6_1_b20_b12
            · exact ok_root_2_6_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
            · exact ok_root_2_6_1_b20_b14
            · exact ok_root_2_6_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9679)
            · exact ok_root_2_6_1_b20_b16
            · exact ok_root_2_6_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9681)
            · exact ok_root_2_6_1_b20_b18
            · exact ok_root_2_6_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
            · exact ok_root_2_6_1_b20_b20
            · exact ok_root_2_6_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
            · exact ok_root_2_6_1_b20_b22
            · exact ok_root_2_6_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9718)
            · exact ok_root_2_6_1_b20_b24
            · exact ok_root_2_6_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9765)
            · exact ok_root_2_6_1_b20_b26
            · exact ok_root_2_6_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9809)
            · exact ok_root_2_6_1_b20_b28
            · exact ok_root_2_6_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9872)
            · exact ok_root_2_6_1_b20_b30
            · exact ok_root_2_6_1_b20_b31

private theorem ok_root_2_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_6.l T5_1.r suffix9904 = some suffix9912 := by decide +kernel

private theorem ok_root_2_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_1.l suffix9912 = some suffix10069 := by decide +kernel

private theorem ok_root_2_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.r T4_6.r T5_1.r suffix10069 = some suffix10072 := by decide +kernel

private theorem ok_root_2_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_1.l suffix10072 = some suffix10294 := by decide +kernel

private theorem ok_root_2_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_6.l T5_1.r suffix10294 = some suffix10299 := by decide +kernel

private theorem ok_root_2_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_1.l suffix10299 = some suffix10307 := by decide +kernel

private theorem ok_root_2_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.l T4_6.r T5_1.r suffix10307 = some suffix10308 := by decide +kernel

private theorem ok_root_2_6_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.l suffix10309 = some suffix10342 := by decide +kernel

private theorem ok_root_2_6_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.r suffix10342 = some suffix10375 := by decide +kernel

private theorem ok_root_2_6_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.l suffix10375 = some suffix10408 := by decide +kernel

private theorem ok_root_2_6_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.r suffix10408 = some suffix10441 := by decide +kernel

private theorem ok_root_2_6_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.l suffix10441 = some suffix10474 := by decide +kernel

private theorem ok_root_2_6_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.r suffix10474 = some suffix10507 := by decide +kernel

private theorem ok_root_2_6_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.l suffix10507 = some suffix10540 := by decide +kernel

private theorem ok_root_2_6_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.r suffix10540 = some suffix10573 := by decide +kernel

private theorem ok_root_2_6_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.l suffix10573 = some suffix10606 := by decide +kernel

private theorem ok_root_2_6_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.r suffix10606 = some suffix10639 := by decide +kernel

private theorem ok_root_2_6_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.l suffix10639 = some suffix10672 := by decide +kernel

private theorem ok_root_2_6_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.r suffix10672 = some suffix10705 := by decide +kernel

private theorem ok_root_2_6_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.l suffix10705 = some suffix10738 := by decide +kernel

private theorem ok_root_2_6_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.r suffix10738 = some suffix10771 := by decide +kernel

private theorem ok_root_2_6_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.l suffix10771 = some suffix10804 := by decide +kernel

private theorem ok_root_2_6_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.r suffix10804 = some suffix10837 := by decide +kernel

private theorem ok_root_2_6_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.l suffix10837 = some suffix10870 := by decide +kernel

private theorem ok_root_2_6_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.l.r suffix10870 = some suffix10900 := by decide +kernel

private theorem ok_root_2_6_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.l suffix10900 = some suffix10933 := by decide +kernel

private theorem ok_root_2_6_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.l.r suffix10933 = some suffix10964 := by decide +kernel

private theorem ok_root_2_6_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.l suffix10964 = some suffix10997 := by decide +kernel

private theorem ok_root_2_6_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.l.r suffix10997 = some suffix11030 := by decide +kernel

private theorem ok_root_2_6_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.l suffix11030 = some suffix11063 := by decide +kernel

private theorem ok_root_2_6_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.l.r suffix11063 = some suffix11096 := by decide +kernel

private theorem ok_root_2_6_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.l suffix11096 = some suffix11126 := by decide +kernel

private theorem ok_root_2_6_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.l.r suffix11126 = some suffix11153 := by decide +kernel

private theorem ok_root_2_6_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.l suffix11153 = some suffix11184 := by decide +kernel

private theorem ok_root_2_6_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.l.r suffix11184 = some suffix11216 := by decide +kernel

private theorem ok_root_2_6_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.l suffix11216 = some suffix11249 := by decide +kernel

private theorem ok_root_2_6_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.l.r suffix11249 = some suffix11282 := by decide +kernel

private theorem ok_root_2_6_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.l suffix11282 = some suffix11315 := by decide +kernel

private theorem ok_root_2_6_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.l.r suffix11315 = some suffix11348 := by decide +kernel

private theorem ok_root_2_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_1.l suffix10308 = some suffix11348 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.l T5_1.l suffix10309 = some suffix11348
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10837)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10573)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
            · exact ok_root_2_6_1_b28_b0
            · exact ok_root_2_6_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10408)
            · exact ok_root_2_6_1_b28_b2
            · exact ok_root_2_6_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10474)
            · exact ok_root_2_6_1_b28_b4
            · exact ok_root_2_6_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10540)
            · exact ok_root_2_6_1_b28_b6
            · exact ok_root_2_6_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10606)
            · exact ok_root_2_6_1_b28_b8
            · exact ok_root_2_6_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10672)
            · exact ok_root_2_6_1_b28_b10
            · exact ok_root_2_6_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10738)
            · exact ok_root_2_6_1_b28_b12
            · exact ok_root_2_6_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10804)
            · exact ok_root_2_6_1_b28_b14
            · exact ok_root_2_6_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11096)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
            · exact ok_root_2_6_1_b28_b16
            · exact ok_root_2_6_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
            · exact ok_root_2_6_1_b28_b18
            · exact ok_root_2_6_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10997)
            · exact ok_root_2_6_1_b28_b20
            · exact ok_root_2_6_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11063)
            · exact ok_root_2_6_1_b28_b22
            · exact ok_root_2_6_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11126)
            · exact ok_root_2_6_1_b28_b24
            · exact ok_root_2_6_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11184)
            · exact ok_root_2_6_1_b28_b26
            · exact ok_root_2_6_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11249)
            · exact ok_root_2_6_1_b28_b28
            · exact ok_root_2_6_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11315)
            · exact ok_root_2_6_1_b28_b30
            · exact ok_root_2_6_1_b28_b31

private theorem ok_root_2_6_1_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.l suffix11349 = some suffix11371 := by decide +kernel

private theorem ok_root_2_6_1_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.r suffix11371 = some suffix11371 := by decide +kernel

private theorem ok_root_2_6_1_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.l suffix11371 = some suffix11389 := by decide +kernel

private theorem ok_root_2_6_1_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.r suffix11389 = some suffix11389 := by decide +kernel

private theorem ok_root_2_6_1_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.l suffix11389 = some suffix11422 := by decide +kernel

private theorem ok_root_2_6_1_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.r suffix11422 = some suffix11423 := by decide +kernel

private theorem ok_root_2_6_1_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.l suffix11423 = some suffix11456 := by decide +kernel

private theorem ok_root_2_6_1_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.r suffix11456 = some suffix11457 := by decide +kernel

private theorem ok_root_2_6_1_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.l suffix11457 = some suffix11479 := by decide +kernel

private theorem ok_root_2_6_1_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.r suffix11479 = some suffix11480 := by decide +kernel

private theorem ok_root_2_6_1_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.l suffix11480 = some suffix11503 := by decide +kernel

private theorem ok_root_2_6_1_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.r suffix11503 = some suffix11504 := by decide +kernel

private theorem ok_root_2_6_1_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.l suffix11504 = some suffix11537 := by decide +kernel

private theorem ok_root_2_6_1_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.r suffix11537 = some suffix11538 := by decide +kernel

private theorem ok_root_2_6_1_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.l suffix11538 = some suffix11571 := by decide +kernel

private theorem ok_root_2_6_1_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.r suffix11571 = some suffix11572 := by decide +kernel

private theorem ok_root_2_6_1_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.l suffix11572 = some suffix11579 := by decide +kernel

private theorem ok_root_2_6_1_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.l T5_1.r.r suffix11579 = some suffix11579 := by decide +kernel

private theorem ok_root_2_6_1_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.l suffix11579 = some suffix11589 := by decide +kernel

private theorem ok_root_2_6_1_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.l.r T5_1.r.r suffix11589 = some suffix11589 := by decide +kernel

private theorem ok_root_2_6_1_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.l suffix11589 = some suffix11616 := by decide +kernel

private theorem ok_root_2_6_1_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.l T5_1.r.r suffix11616 = some suffix11617 := by decide +kernel

private theorem ok_root_2_6_1_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.l suffix11617 = some suffix11648 := by decide +kernel

private theorem ok_root_2_6_1_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.l.r T5_1.r.r suffix11648 = some suffix11649 := by decide +kernel

private theorem ok_root_2_6_1_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.l suffix11649 = some suffix11656 := by decide +kernel

private theorem ok_root_2_6_1_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.l T5_1.r.r suffix11656 = some suffix11656 := by decide +kernel

private theorem ok_root_2_6_1_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.l suffix11656 = some suffix11672 := by decide +kernel

private theorem ok_root_2_6_1_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.l.r T5_1.r.r suffix11672 = some suffix11673 := by decide +kernel

private theorem ok_root_2_6_1_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.l suffix11673 = some suffix11698 := by decide +kernel

private theorem ok_root_2_6_1_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.l T5_1.r.r suffix11698 = some suffix11699 := by decide +kernel

private theorem ok_root_2_6_1_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.l suffix11699 = some suffix11732 := by decide +kernel

private theorem ok_root_2_6_1_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.l.r T5_1.r.r suffix11732 = some suffix11733 := by decide +kernel

private theorem ok_root_2_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_6.l T5_1.r suffix11348 = some suffix11733 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.l T5_1.r suffix11349 = some suffix11733
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11572)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11457)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
            · exact ok_root_2_6_1_b29_b0
            · exact ok_root_2_6_1_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
            · exact ok_root_2_6_1_b29_b2
            · exact ok_root_2_6_1_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11422)
            · exact ok_root_2_6_1_b29_b4
            · exact ok_root_2_6_1_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11456)
            · exact ok_root_2_6_1_b29_b6
            · exact ok_root_2_6_1_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11479)
            · exact ok_root_2_6_1_b29_b8
            · exact ok_root_2_6_1_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11503)
            · exact ok_root_2_6_1_b29_b10
            · exact ok_root_2_6_1_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11537)
            · exact ok_root_2_6_1_b29_b12
            · exact ok_root_2_6_1_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
            · exact ok_root_2_6_1_b29_b14
            · exact ok_root_2_6_1_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
            · exact ok_root_2_6_1_b29_b16
            · exact ok_root_2_6_1_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11589)
            · exact ok_root_2_6_1_b29_b18
            · exact ok_root_2_6_1_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
            · exact ok_root_2_6_1_b29_b20
            · exact ok_root_2_6_1_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11648)
            · exact ok_root_2_6_1_b29_b22
            · exact ok_root_2_6_1_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11656)
            · exact ok_root_2_6_1_b29_b24
            · exact ok_root_2_6_1_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11672)
            · exact ok_root_2_6_1_b29_b26
            · exact ok_root_2_6_1_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11698)
            · exact ok_root_2_6_1_b29_b28
            · exact ok_root_2_6_1_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11732)
            · exact ok_root_2_6_1_b29_b30
            · exact ok_root_2_6_1_b29_b31

private theorem ok_root_2_6_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.l suffix11734 = some suffix11762 := by decide +kernel

private theorem ok_root_2_6_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.r suffix11762 = some suffix11784 := by decide +kernel

private theorem ok_root_2_6_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.l suffix11784 = some suffix11785 := by decide +kernel

private theorem ok_root_2_6_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.r suffix11785 = some suffix11786 := by decide +kernel

private theorem ok_root_2_6_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.l suffix11786 = some suffix11819 := by decide +kernel

private theorem ok_root_2_6_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.r suffix11819 = some suffix11852 := by decide +kernel

private theorem ok_root_2_6_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.l suffix11852 = some suffix11853 := by decide +kernel

private theorem ok_root_2_6_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.r suffix11853 = some suffix11854 := by decide +kernel

private theorem ok_root_2_6_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.l suffix11854 = some suffix11855 := by decide +kernel

private theorem ok_root_2_6_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.r suffix11855 = some suffix11872 := by decide +kernel

private theorem ok_root_2_6_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.l suffix11872 = some suffix11872 := by decide +kernel

private theorem ok_root_2_6_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.r suffix11872 = some suffix11873 := by decide +kernel

private theorem ok_root_2_6_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.l suffix11873 = some suffix11902 := by decide +kernel

private theorem ok_root_2_6_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.r suffix11902 = some suffix11935 := by decide +kernel

private theorem ok_root_2_6_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.l suffix11935 = some suffix11936 := by decide +kernel

private theorem ok_root_2_6_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.r suffix11936 = some suffix11937 := by decide +kernel

private theorem ok_root_2_6_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.l suffix11937 = some suffix11965 := by decide +kernel

private theorem ok_root_2_6_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.l T5_1.l.r suffix11965 = some suffix11984 := by decide +kernel

private theorem ok_root_2_6_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.l suffix11984 = some suffix11985 := by decide +kernel

private theorem ok_root_2_6_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.l T4_6.r.r T5_1.l.r suffix11985 = some suffix11986 := by decide +kernel

private theorem ok_root_2_6_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.l suffix11986 = some suffix12019 := by decide +kernel

private theorem ok_root_2_6_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.l T5_1.l.r suffix12019 = some suffix12052 := by decide +kernel

private theorem ok_root_2_6_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.l suffix12052 = some suffix12053 := by decide +kernel

private theorem ok_root_2_6_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_2.r.r T4_6.r.r T5_1.l.r suffix12053 = some suffix12054 := by decide +kernel

private theorem ok_root_2_6_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.l suffix12054 = some suffix12068 := by decide +kernel

private theorem ok_root_2_6_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.l T5_1.l.r suffix12068 = some suffix12087 := by decide +kernel

private theorem ok_root_2_6_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.l suffix12087 = some suffix12088 := by decide +kernel

private theorem ok_root_2_6_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.l T4_6.r.r T5_1.l.r suffix12088 = some suffix12089 := by decide +kernel

private theorem ok_root_2_6_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.l suffix12089 = some suffix12119 := by decide +kernel

private theorem ok_root_2_6_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.l T5_1.l.r suffix12119 = some suffix12152 := by decide +kernel

private theorem ok_root_2_6_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.l suffix12152 = some suffix12153 := by decide +kernel

private theorem ok_root_2_6_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_2.r.r T4_6.r.r T5_1.l.r suffix12153 = some suffix12154 := by decide +kernel

private theorem ok_root_2_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.l suffix11733 = some suffix12154 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.l suffix11734 = some suffix12154
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11937)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11762)
            · exact ok_root_2_6_1_b30_b0
            · exact ok_root_2_6_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11785)
            · exact ok_root_2_6_1_b30_b2
            · exact ok_root_2_6_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11819)
            · exact ok_root_2_6_1_b30_b4
            · exact ok_root_2_6_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11853)
            · exact ok_root_2_6_1_b30_b6
            · exact ok_root_2_6_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11855)
            · exact ok_root_2_6_1_b30_b8
            · exact ok_root_2_6_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
            · exact ok_root_2_6_1_b30_b10
            · exact ok_root_2_6_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11902)
            · exact ok_root_2_6_1_b30_b12
            · exact ok_root_2_6_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11936)
            · exact ok_root_2_6_1_b30_b14
            · exact ok_root_2_6_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11965)
            · exact ok_root_2_6_1_b30_b16
            · exact ok_root_2_6_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11985)
            · exact ok_root_2_6_1_b30_b18
            · exact ok_root_2_6_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12019)
            · exact ok_root_2_6_1_b30_b20
            · exact ok_root_2_6_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12053)
            · exact ok_root_2_6_1_b30_b22
            · exact ok_root_2_6_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12068)
            · exact ok_root_2_6_1_b30_b24
            · exact ok_root_2_6_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12088)
            · exact ok_root_2_6_1_b30_b26
            · exact ok_root_2_6_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_2_6_1_b30_b28
            · exact ok_root_2_6_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12153)
            · exact ok_root_2_6_1_b30_b30
            · exact ok_root_2_6_1_b30_b31

private theorem ok_root_2_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_2.r T4_6.r T5_1.r suffix12154 = some suffix12261 := by decide +kernel

private theorem ok_root_2_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_6.v).add T5_1.v) T1_4 T2_5 T3_2 T4_6 T5_1 suffix7760 = some suffix12261 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_2 T4_6 T5_1 suffix7761 = some suffix12261
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7872)
            · exact ok_root_2_6_1_b0
            · exact ok_root_2_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
            · exact ok_root_2_6_1_b2
            · exact ok_root_2_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8201)
            · exact ok_root_2_6_1_b4
            · exact ok_root_2_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8215)
            · exact ok_root_2_6_1_b6
            · exact ok_root_2_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
            · exact ok_root_2_6_1_b8
            · exact ok_root_2_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
            · exact ok_root_2_6_1_b10
            · exact ok_root_2_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9067)
            · exact ok_root_2_6_1_b12
            · exact ok_root_2_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_2_6_1_b14
            · exact ok_root_2_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9327)
            · exact ok_root_2_6_1_b16
            · exact ok_root_2_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
            · exact ok_root_2_6_1_b18
            · exact ok_root_2_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_2_6_1_b20
            · exact ok_root_2_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
            · exact ok_root_2_6_1_b22
            · exact ok_root_2_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
            · exact ok_root_2_6_1_b24
            · exact ok_root_2_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
            · exact ok_root_2_6_1_b26
            · exact ok_root_2_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11348)
            · exact ok_root_2_6_1_b28
            · exact ok_root_2_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12154)
            · exact ok_root_2_6_1_b30
            · exact ok_root_2_6_1_b31

private theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix12261 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix12265 = some suffix12265 := by decide +kernel

private theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix12265 = some suffix12266 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix5995 = some suffix12266 := by
  have h12 : allH [] run_root_2_6 suffix12266 = some suffix12266 := rfl
  have h11 := prepend (f := run_root_2_6) ok_root_2_6_11 h12
  have h10 := prepend (f := run_root_2_6) ok_root_2_6_10 h11
  have h9 := prepend (f := run_root_2_6) ok_root_2_6_9 h10
  have h8 := prepend (f := run_root_2_6) ok_root_2_6_8 h9
  have h7 := prepend (f := run_root_2_6) ok_root_2_6_7 h8
  have h6 := prepend (f := run_root_2_6) ok_root_2_6_6 h7
  have h5 := prepend (f := run_root_2_6) ok_root_2_6_5 h6
  have h4 := prepend (f := run_root_2_6) ok_root_2_6_4 h5
  have h3 := prepend (f := run_root_2_6) ok_root_2_6_3 h4
  have h2 := prepend (f := run_root_2_6) ok_root_2_6_2 h3
  have h1 := prepend (f := run_root_2_6) ok_root_2_6_1 h2
  have h0 := prepend (f := run_root_2_6) ok_root_2_6_0 h1
  exact h0

private theorem ok_root_2_7 : run_root_2 T4_7 suffix12266 = some suffix12276 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix12276 = some suffix12280 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix12280 = some suffix12283 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix12283 = some suffix12284 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix12284 = some suffix12295 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix2971 = some suffix12295 := by
  have h12 : allH [] run_root_2 suffix12295 = some suffix12295 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add v.v) T1_4 T2_5 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix12295 = some suffix12309 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix12309 = some suffix12314 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix12314 = some suffix12314 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix12314 = some suffix12314 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix12314 = some suffix12314 := by decide +kernel

private noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_5.v).add v.v) T1_4 T2_5 T3_3 T4_5 v

private theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix12314 = some suffix12393 := by decide +kernel

private theorem ok_root_3_5_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_5.l T5_1.l suffix12394 = some suffix12394 := by decide +kernel

private theorem ok_root_3_5_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_5.l T5_1.r suffix12394 = some suffix12394 := by decide +kernel

private theorem ok_root_3_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_5.r T5_1.l suffix12394 = some suffix12439 := by decide +kernel

private theorem ok_root_3_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_5.r T5_1.r suffix12439 = some suffix12441 := by decide +kernel

private theorem ok_root_3_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_5.l T5_1.l suffix12441 = some suffix12441 := by decide +kernel

private theorem ok_root_3_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_5.l T5_1.r suffix12441 = some suffix12441 := by decide +kernel

private theorem ok_root_3_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_5.r T5_1.l suffix12441 = some suffix12441 := by decide +kernel

private theorem ok_root_3_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_5.r T5_1.r suffix12441 = some suffix12441 := by decide +kernel

private theorem ok_root_3_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_5.l T5_1.l suffix12441 = some suffix12442 := by decide +kernel

private theorem ok_root_3_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_5.l T5_1.r suffix12442 = some suffix12442 := by decide +kernel

private theorem ok_root_3_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_5.r T5_1.l suffix12442 = some suffix12593 := by decide +kernel

private theorem ok_root_3_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_5.r T5_1.r suffix12593 = some suffix12607 := by decide +kernel

private theorem ok_root_3_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_5.l T5_1.l suffix12607 = some suffix12607 := by decide +kernel

private theorem ok_root_3_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_5.l T5_1.r suffix12607 = some suffix12607 := by decide +kernel

private theorem ok_root_3_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_5.r T5_1.l suffix12607 = some suffix12608 := by decide +kernel

private theorem ok_root_3_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_5.r T5_1.r suffix12608 = some suffix12609 := by decide +kernel

private theorem ok_root_3_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_5.l T5_1.l suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_3_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_5.l T5_1.r suffix12609 = some suffix12609 := by decide +kernel

private theorem ok_root_3_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_5.r T5_1.l suffix12609 = some suffix12645 := by decide +kernel

private theorem ok_root_3_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_5.r T5_1.r suffix12645 = some suffix12646 := by decide +kernel

private theorem ok_root_3_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_5.l T5_1.l suffix12646 = some suffix12646 := by decide +kernel

private theorem ok_root_3_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_5.l T5_1.r suffix12646 = some suffix12646 := by decide +kernel

private theorem ok_root_3_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_5.r T5_1.l suffix12646 = some suffix12647 := by decide +kernel

private theorem ok_root_3_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_5.r T5_1.r suffix12647 = some suffix12647 := by decide +kernel

private theorem ok_root_3_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_5.l T5_1.l suffix12647 = some suffix12647 := by decide +kernel

private theorem ok_root_3_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_5.l T5_1.r suffix12647 = some suffix12647 := by decide +kernel

private theorem ok_root_3_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_5.r T5_1.l suffix12647 = some suffix12813 := by decide +kernel

private theorem ok_root_3_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_5.r T5_1.r suffix12813 = some suffix12828 := by decide +kernel

private theorem ok_root_3_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_5.l T5_1.l suffix12828 = some suffix12828 := by decide +kernel

private theorem ok_root_3_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_5.l T5_1.r suffix12828 = some suffix12828 := by decide +kernel

private theorem ok_root_3_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_5.r T5_1.l suffix12828 = some suffix12832 := by decide +kernel

private theorem ok_root_3_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_5.r T5_1.r suffix12832 = some suffix12835 := by decide +kernel

private theorem ok_root_3_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_5.v).add T5_1.v) T1_4 T2_5 T3_3 T4_5 T5_1 suffix12393 = some suffix12835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_3 T4_5 T5_1 suffix12394 = some suffix12835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12394)
            · exact ok_root_3_5_1_b0
            · exact ok_root_3_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12439)
            · exact ok_root_3_5_1_b2
            · exact ok_root_3_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
            · exact ok_root_3_5_1_b4
            · exact ok_root_3_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12441)
            · exact ok_root_3_5_1_b6
            · exact ok_root_3_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12442)
            · exact ok_root_3_5_1_b8
            · exact ok_root_3_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12593)
            · exact ok_root_3_5_1_b10
            · exact ok_root_3_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12607)
            · exact ok_root_3_5_1_b12
            · exact ok_root_3_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12608)
            · exact ok_root_3_5_1_b14
            · exact ok_root_3_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
            · exact ok_root_3_5_1_b16
            · exact ok_root_3_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12645)
            · exact ok_root_3_5_1_b18
            · exact ok_root_3_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12646)
            · exact ok_root_3_5_1_b20
            · exact ok_root_3_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_3_5_1_b22
            · exact ok_root_3_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_3_5_1_b24
            · exact ok_root_3_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12813)
            · exact ok_root_3_5_1_b26
            · exact ok_root_3_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
            · exact ok_root_3_5_1_b28
            · exact ok_root_3_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12832)
            · exact ok_root_3_5_1_b30
            · exact ok_root_3_5_1_b31

private theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix12835 = some suffix12838 := by decide +kernel

private theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix12838 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_4 : run_root_3_5 T5_4 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_5 : run_root_3_5 T5_5 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix12839 = some suffix12839 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix12314 = some suffix12839 := by
  have h12 : allH [] run_root_3_5 suffix12839 = some suffix12839 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

private noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_6.v).add v.v) T1_4 T2_5 T3_3 T4_6 v

private theorem ok_root_3_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_0.l suffix12840 = some suffix12840 := by decide +kernel

private theorem ok_root_3_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_0.r suffix12840 = some suffix12878 := by decide +kernel

private theorem ok_root_3_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_0.l suffix12878 = some suffix12878 := by decide +kernel

private theorem ok_root_3_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_0.r suffix12878 = some suffix12879 := by decide +kernel

private theorem ok_root_3_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_0.l suffix12879 = some suffix12879 := by decide +kernel

private theorem ok_root_3_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_0.r suffix12879 = some suffix12879 := by decide +kernel

private theorem ok_root_3_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_0.l suffix12879 = some suffix12879 := by decide +kernel

private theorem ok_root_3_6_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_0.r suffix12879 = some suffix12879 := by decide +kernel

private theorem ok_root_3_6_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_0.l suffix12879 = some suffix12879 := by decide +kernel

private theorem ok_root_3_6_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_0.r suffix12879 = some suffix12908 := by decide +kernel

private theorem ok_root_3_6_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_0.l suffix12908 = some suffix12908 := by decide +kernel

private theorem ok_root_3_6_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_0.r suffix12908 = some suffix12909 := by decide +kernel

private theorem ok_root_3_6_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_0.l suffix12909 = some suffix12909 := by decide +kernel

private theorem ok_root_3_6_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_0.r suffix12909 = some suffix12909 := by decide +kernel

private theorem ok_root_3_6_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_0.l suffix12909 = some suffix12909 := by decide +kernel

private theorem ok_root_3_6_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_0.r suffix12909 = some suffix12909 := by decide +kernel

private theorem ok_root_3_6_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_0.l suffix12909 = some suffix12910 := by decide +kernel

private theorem ok_root_3_6_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_0.r suffix12910 = some suffix13062 := by decide +kernel

private theorem ok_root_3_6_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_0.l suffix13062 = some suffix13062 := by decide +kernel

private theorem ok_root_3_6_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_0.r suffix13062 = some suffix13075 := by decide +kernel

private theorem ok_root_3_6_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_0.l suffix13075 = some suffix13075 := by decide +kernel

private theorem ok_root_3_6_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_0.r suffix13075 = some suffix13076 := by decide +kernel

private theorem ok_root_3_6_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.l T3_3.r T4_6.r T5_0.l suffix13076 = some suffix13076 := by decide +kernel

private theorem ok_root_3_6_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.l T3_3.r T4_6.r T5_0.r suffix13076 = some suffix13076 := by decide +kernel

private theorem ok_root_3_6_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_3.l T4_6.l T5_0.l suffix13076 = some suffix13076 := by decide +kernel

private theorem ok_root_3_6_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_3.l T4_6.l T5_0.r suffix13076 = some suffix13232 := by decide +kernel

private theorem ok_root_3_6_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_3.l T4_6.r T5_0.l suffix13232 = some suffix13232 := by decide +kernel

private theorem ok_root_3_6_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_3.l T4_6.r T5_0.r suffix13232 = some suffix13242 := by decide +kernel

private theorem ok_root_3_6_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.l.v) T1_4.r T2_5.r T3_3.r T4_6.l T5_0.l suffix13242 = some suffix13242 := by decide +kernel

private theorem ok_root_3_6_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_0.r.v) T1_4.r T2_5.r T3_3.r T4_6.l T5_0.r suffix13242 = some suffix13244 := by decide +kernel

private theorem ok_root_3_6_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.l.v) T1_4.r T2_5.r T3_3.r T4_6.r T5_0.l suffix13244 = some suffix13244 := by decide +kernel

private theorem ok_root_3_6_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_0.r.v) T1_4.r T2_5.r T3_3.r T4_6.r T5_0.r suffix13244 = some suffix13245 := by decide +kernel

private theorem ok_root_3_6_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_6.v).add T5_0.v) T1_4 T2_5 T3_3 T4_6 T5_0 suffix12839 = some suffix13245 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_3 T4_6 T5_0 suffix12840 = some suffix13245
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12909)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12879)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12840)
            · exact ok_root_3_6_0_b0
            · exact ok_root_3_6_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12878)
            · exact ok_root_3_6_0_b2
            · exact ok_root_3_6_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12879)
            · exact ok_root_3_6_0_b4
            · exact ok_root_3_6_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12879)
            · exact ok_root_3_6_0_b6
            · exact ok_root_3_6_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12879)
            · exact ok_root_3_6_0_b8
            · exact ok_root_3_6_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12908)
            · exact ok_root_3_6_0_b10
            · exact ok_root_3_6_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12909)
            · exact ok_root_3_6_0_b12
            · exact ok_root_3_6_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12909)
            · exact ok_root_3_6_0_b14
            · exact ok_root_3_6_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12910)
            · exact ok_root_3_6_0_b16
            · exact ok_root_3_6_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13062)
            · exact ok_root_3_6_0_b18
            · exact ok_root_3_6_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13075)
            · exact ok_root_3_6_0_b20
            · exact ok_root_3_6_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
            · exact ok_root_3_6_0_b22
            · exact ok_root_3_6_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
            · exact ok_root_3_6_0_b24
            · exact ok_root_3_6_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13232)
            · exact ok_root_3_6_0_b26
            · exact ok_root_3_6_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13242)
            · exact ok_root_3_6_0_b28
            · exact ok_root_3_6_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13244)
            · exact ok_root_3_6_0_b30
            · exact ok_root_3_6_0_b31

private theorem ok_root_3_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_1.l suffix13246 = some suffix13353 := by decide +kernel

private theorem ok_root_3_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_6.l T5_1.r suffix13353 = some suffix13357 := by decide +kernel

private theorem ok_root_3_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_1.l suffix13357 = some suffix13360 := by decide +kernel

private theorem ok_root_3_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.l T4_6.r T5_1.r suffix13360 = some suffix13361 := by decide +kernel

private theorem ok_root_3_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_1.l suffix13361 = some suffix13362 := by decide +kernel

private theorem ok_root_3_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_6.l T5_1.r suffix13362 = some suffix13362 := by decide +kernel

private theorem ok_root_3_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_1.l suffix13362 = some suffix13362 := by decide +kernel

private theorem ok_root_3_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_3.r T4_6.r T5_1.r suffix13362 = some suffix13362 := by decide +kernel

private theorem ok_root_3_6_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.l suffix13363 = some suffix13364 := by decide +kernel

private theorem ok_root_3_6_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.r suffix13364 = some suffix13365 := by decide +kernel

private theorem ok_root_3_6_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.l suffix13365 = some suffix13366 := by decide +kernel

private theorem ok_root_3_6_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.r suffix13366 = some suffix13367 := by decide +kernel

private theorem ok_root_3_6_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.l suffix13367 = some suffix13368 := by decide +kernel

private theorem ok_root_3_6_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.r suffix13368 = some suffix13369 := by decide +kernel

private theorem ok_root_3_6_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.l suffix13369 = some suffix13369 := by decide +kernel

private theorem ok_root_3_6_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.r suffix13369 = some suffix13369 := by decide +kernel

private theorem ok_root_3_6_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.l suffix13369 = some suffix13370 := by decide +kernel

private theorem ok_root_3_6_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.r suffix13370 = some suffix13371 := by decide +kernel

private theorem ok_root_3_6_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.l suffix13371 = some suffix13372 := by decide +kernel

private theorem ok_root_3_6_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.r suffix13372 = some suffix13373 := by decide +kernel

private theorem ok_root_3_6_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.l suffix13373 = some suffix13373 := by decide +kernel

private theorem ok_root_3_6_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.r suffix13373 = some suffix13374 := by decide +kernel

private theorem ok_root_3_6_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.l suffix13374 = some suffix13374 := by decide +kernel

private theorem ok_root_3_6_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.r suffix13374 = some suffix13374 := by decide +kernel

private theorem ok_root_3_6_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.l suffix13374 = some suffix13407 := by decide +kernel

private theorem ok_root_3_6_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.r suffix13407 = some suffix13440 := by decide +kernel

private theorem ok_root_3_6_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.l suffix13440 = some suffix13471 := by decide +kernel

private theorem ok_root_3_6_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.r suffix13471 = some suffix13504 := by decide +kernel

private theorem ok_root_3_6_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.l suffix13504 = some suffix13520 := by decide +kernel

private theorem ok_root_3_6_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.r suffix13520 = some suffix13543 := by decide +kernel

private theorem ok_root_3_6_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.l suffix13543 = some suffix13553 := by decide +kernel

private theorem ok_root_3_6_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.r suffix13553 = some suffix13571 := by decide +kernel

private theorem ok_root_3_6_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.l suffix13571 = some suffix13596 := by decide +kernel

private theorem ok_root_3_6_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.r suffix13596 = some suffix13629 := by decide +kernel

private theorem ok_root_3_6_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.l suffix13629 = some suffix13656 := by decide +kernel

private theorem ok_root_3_6_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.r suffix13656 = some suffix13689 := by decide +kernel

private theorem ok_root_3_6_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.l suffix13689 = some suffix13696 := by decide +kernel

private theorem ok_root_3_6_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.r suffix13696 = some suffix13718 := by decide +kernel

private theorem ok_root_3_6_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.l suffix13718 = some suffix13725 := by decide +kernel

private theorem ok_root_3_6_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.r suffix13725 = some suffix13747 := by decide +kernel

private theorem ok_root_3_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_1.l suffix13362 = some suffix13747 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.r T3_3.l T4_6.l T5_1.l suffix13363 = some suffix13747
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13374)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13364)
            · exact ok_root_3_6_1_b8_b0
            · exact ok_root_3_6_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13366)
            · exact ok_root_3_6_1_b8_b2
            · exact ok_root_3_6_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13368)
            · exact ok_root_3_6_1_b8_b4
            · exact ok_root_3_6_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13369)
            · exact ok_root_3_6_1_b8_b6
            · exact ok_root_3_6_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13370)
            · exact ok_root_3_6_1_b8_b8
            · exact ok_root_3_6_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13372)
            · exact ok_root_3_6_1_b8_b10
            · exact ok_root_3_6_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13373)
            · exact ok_root_3_6_1_b8_b12
            · exact ok_root_3_6_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13374)
            · exact ok_root_3_6_1_b8_b14
            · exact ok_root_3_6_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13407)
            · exact ok_root_3_6_1_b8_b16
            · exact ok_root_3_6_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13471)
            · exact ok_root_3_6_1_b8_b18
            · exact ok_root_3_6_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13520)
            · exact ok_root_3_6_1_b8_b20
            · exact ok_root_3_6_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13553)
            · exact ok_root_3_6_1_b8_b22
            · exact ok_root_3_6_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13596)
            · exact ok_root_3_6_1_b8_b24
            · exact ok_root_3_6_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13656)
            · exact ok_root_3_6_1_b8_b26
            · exact ok_root_3_6_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13696)
            · exact ok_root_3_6_1_b8_b28
            · exact ok_root_3_6_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13725)
            · exact ok_root_3_6_1_b8_b30
            · exact ok_root_3_6_1_b8_b31

private theorem ok_root_3_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_6.l T5_1.r suffix13747 = some suffix13889 := by decide +kernel

private theorem ok_root_3_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_1.l suffix13889 = some suffix13897 := by decide +kernel

private theorem ok_root_3_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.l T4_6.r T5_1.r suffix13897 = some suffix13904 := by decide +kernel

private theorem ok_root_3_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_1.l suffix13904 = some suffix13909 := by decide +kernel

private theorem ok_root_3_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_6.l T5_1.r suffix13909 = some suffix13915 := by decide +kernel

private theorem ok_root_3_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_1.l suffix13915 = some suffix13916 := by decide +kernel

private theorem ok_root_3_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_3.r T4_6.r T5_1.r suffix13916 = some suffix13917 := by decide +kernel

private theorem ok_root_3_6_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_3.l.l T4_6.l.l T5_1.l.l suffix13918 = some suffix13919 := by decide +kernel

private theorem ok_root_3_6_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_3.l.l T4_6.l.l T5_1.l.r suffix13919 = some suffix13920 := by decide +kernel

private theorem ok_root_3_6_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_3.l.l T4_6.l.r T5_1.l.l suffix13920 = some suffix13921 := by decide +kernel

private theorem ok_root_3_6_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_3.l.l T4_6.l.r T5_1.l.r suffix13921 = some suffix13922 := by decide +kernel

private theorem ok_root_3_6_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_3.l.r T4_6.l.l T5_1.l.l suffix13922 = some suffix13923 := by decide +kernel

private theorem ok_root_3_6_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_3.l.r T4_6.l.l T5_1.l.r suffix13923 = some suffix13924 := by decide +kernel

private theorem ok_root_3_6_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.l T3_3.l.r T4_6.l.r T5_1.l.l suffix13924 = some suffix13925 := by decide +kernel

private theorem ok_root_3_6_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.l T3_3.l.r T4_6.l.r T5_1.l.r suffix13925 = some suffix13926 := by decide +kernel

private theorem ok_root_3_6_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_3.l.l T4_6.l.l T5_1.l.l suffix13926 = some suffix13959 := by decide +kernel

private theorem ok_root_3_6_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_3.l.l T4_6.l.l T5_1.l.r suffix13959 = some suffix13992 := by decide +kernel

private theorem ok_root_3_6_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_3.l.l T4_6.l.r T5_1.l.l suffix13992 = some suffix14025 := by decide +kernel

private theorem ok_root_3_6_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_3.l.l T4_6.l.r T5_1.l.r suffix14025 = some suffix14058 := by decide +kernel

private theorem ok_root_3_6_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_3.l.r T4_6.l.l T5_1.l.l suffix14058 = some suffix14077 := by decide +kernel

private theorem ok_root_3_6_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_3.l.r T4_6.l.l T5_1.l.r suffix14077 = some suffix14094 := by decide +kernel

private theorem ok_root_3_6_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.l.r T3_3.l.r T4_6.l.r T5_1.l.l suffix14094 = some suffix14113 := by decide +kernel

private theorem ok_root_3_6_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.l.r T3_3.l.r T4_6.l.r T5_1.l.r suffix14113 = some suffix14135 := by decide +kernel

private theorem ok_root_3_6_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_3.l.l T4_6.l.l T5_1.l.l suffix14135 = some suffix14136 := by decide +kernel

private theorem ok_root_3_6_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_3.l.l T4_6.l.l T5_1.l.r suffix14136 = some suffix14137 := by decide +kernel

private theorem ok_root_3_6_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_3.l.l T4_6.l.r T5_1.l.l suffix14137 = some suffix14138 := by decide +kernel

private theorem ok_root_3_6_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_3.l.l T4_6.l.r T5_1.l.r suffix14138 = some suffix14139 := by decide +kernel

private theorem ok_root_3_6_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_3.l.r T4_6.l.l T5_1.l.l suffix14139 = some suffix14140 := by decide +kernel

private theorem ok_root_3_6_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_3.l.r T4_6.l.l T5_1.l.r suffix14140 = some suffix14140 := by decide +kernel

private theorem ok_root_3_6_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.l T3_3.l.r T4_6.l.r T5_1.l.l suffix14140 = some suffix14141 := by decide +kernel

private theorem ok_root_3_6_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.l T3_3.l.r T4_6.l.r T5_1.l.r suffix14141 = some suffix14142 := by decide +kernel

private theorem ok_root_3_6_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_3.l.l T4_6.l.l T5_1.l.l suffix14142 = some suffix14172 := by decide +kernel

private theorem ok_root_3_6_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_3.l.l T4_6.l.l T5_1.l.r suffix14172 = some suffix14201 := by decide +kernel

private theorem ok_root_3_6_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_3.l.l T4_6.l.r T5_1.l.l suffix14201 = some suffix14234 := by decide +kernel

private theorem ok_root_3_6_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_3.l.l T4_6.l.r T5_1.l.r suffix14234 = some suffix14267 := by decide +kernel

private theorem ok_root_3_6_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_3.l.r T4_6.l.l T5_1.l.l suffix14267 = some suffix14281 := by decide +kernel

private theorem ok_root_3_6_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_3.l.r T4_6.l.l T5_1.l.r suffix14281 = some suffix14282 := by decide +kernel

private theorem ok_root_3_6_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.l.r T3_3.l.r T4_6.l.r T5_1.l.l suffix14282 = some suffix14310 := by decide +kernel

private theorem ok_root_3_6_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.l.r T3_3.l.r T4_6.l.r T5_1.l.r suffix14310 = some suffix14338 := by decide +kernel

private theorem ok_root_3_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_1.l suffix13917 = some suffix14338 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.l T3_3.l T4_6.l T5_1.l suffix13918 = some suffix14338
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14135)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13919)
            · exact ok_root_3_6_1_b16_b0
            · exact ok_root_3_6_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13921)
            · exact ok_root_3_6_1_b16_b2
            · exact ok_root_3_6_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13923)
            · exact ok_root_3_6_1_b16_b4
            · exact ok_root_3_6_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13925)
            · exact ok_root_3_6_1_b16_b6
            · exact ok_root_3_6_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13959)
            · exact ok_root_3_6_1_b16_b8
            · exact ok_root_3_6_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14025)
            · exact ok_root_3_6_1_b16_b10
            · exact ok_root_3_6_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14077)
            · exact ok_root_3_6_1_b16_b12
            · exact ok_root_3_6_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14113)
            · exact ok_root_3_6_1_b16_b14
            · exact ok_root_3_6_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14142)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14136)
            · exact ok_root_3_6_1_b16_b16
            · exact ok_root_3_6_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14138)
            · exact ok_root_3_6_1_b16_b18
            · exact ok_root_3_6_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14140)
            · exact ok_root_3_6_1_b16_b20
            · exact ok_root_3_6_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14141)
            · exact ok_root_3_6_1_b16_b22
            · exact ok_root_3_6_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14172)
            · exact ok_root_3_6_1_b16_b24
            · exact ok_root_3_6_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14234)
            · exact ok_root_3_6_1_b16_b26
            · exact ok_root_3_6_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14281)
            · exact ok_root_3_6_1_b16_b28
            · exact ok_root_3_6_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14310)
            · exact ok_root_3_6_1_b16_b30
            · exact ok_root_3_6_1_b16_b31

private theorem ok_root_3_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_6.l T5_1.r suffix14338 = some suffix14347 := by decide +kernel

private theorem ok_root_3_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_1.l suffix14347 = some suffix14504 := by decide +kernel

private theorem ok_root_3_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.l T4_6.r T5_1.r suffix14504 = some suffix14511 := by decide +kernel

private theorem ok_root_3_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_1.l suffix14511 = some suffix14519 := by decide +kernel

private theorem ok_root_3_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_6.l T5_1.r suffix14519 = some suffix14521 := by decide +kernel

private theorem ok_root_3_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_3.r T4_6.r T5_1.l suffix14521 = some suffix14525 := by decide +kernel

private theorem ok_root_3_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_3.r T4_6.r T5_1.r suffix14525 = some suffix14527 := by decide +kernel

private theorem ok_root_3_6_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.l suffix14528 = some suffix14561 := by decide +kernel

private theorem ok_root_3_6_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.r suffix14561 = some suffix14594 := by decide +kernel

private theorem ok_root_3_6_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.l suffix14594 = some suffix14627 := by decide +kernel

private theorem ok_root_3_6_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.r suffix14627 = some suffix14660 := by decide +kernel

private theorem ok_root_3_6_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.l suffix14660 = some suffix14692 := by decide +kernel

private theorem ok_root_3_6_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.r suffix14692 = some suffix14725 := by decide +kernel

private theorem ok_root_3_6_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.l suffix14725 = some suffix14756 := by decide +kernel

private theorem ok_root_3_6_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.r suffix14756 = some suffix14789 := by decide +kernel

private theorem ok_root_3_6_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.l suffix14789 = some suffix14822 := by decide +kernel

private theorem ok_root_3_6_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.r suffix14822 = some suffix14855 := by decide +kernel

private theorem ok_root_3_6_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.l suffix14855 = some suffix14888 := by decide +kernel

private theorem ok_root_3_6_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.r suffix14888 = some suffix14921 := by decide +kernel

private theorem ok_root_3_6_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.l suffix14921 = some suffix14948 := by decide +kernel

private theorem ok_root_3_6_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.r suffix14948 = some suffix14981 := by decide +kernel

private theorem ok_root_3_6_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.l suffix14981 = some suffix15011 := by decide +kernel

private theorem ok_root_3_6_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.r suffix15011 = some suffix15044 := by decide +kernel

private theorem ok_root_3_6_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.l suffix15044 = some suffix15077 := by decide +kernel

private theorem ok_root_3_6_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.r suffix15077 = some suffix15110 := by decide +kernel

private theorem ok_root_3_6_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.l suffix15110 = some suffix15143 := by decide +kernel

private theorem ok_root_3_6_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.r suffix15143 = some suffix15176 := by decide +kernel

private theorem ok_root_3_6_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.l suffix15176 = some suffix15207 := by decide +kernel

private theorem ok_root_3_6_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.r suffix15207 = some suffix15240 := by decide +kernel

private theorem ok_root_3_6_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.l suffix15240 = some suffix15273 := by decide +kernel

private theorem ok_root_3_6_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.r suffix15273 = some suffix15306 := by decide +kernel

private theorem ok_root_3_6_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.l suffix15306 = some suffix15339 := by decide +kernel

private theorem ok_root_3_6_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.r suffix15339 = some suffix15372 := by decide +kernel

private theorem ok_root_3_6_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.l suffix15372 = some suffix15405 := by decide +kernel

private theorem ok_root_3_6_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.r suffix15405 = some suffix15438 := by decide +kernel

private theorem ok_root_3_6_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.l suffix15438 = some suffix15468 := by decide +kernel

private theorem ok_root_3_6_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.r suffix15468 = some suffix15501 := by decide +kernel

private theorem ok_root_3_6_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.l suffix15501 = some suffix15534 := by decide +kernel

private theorem ok_root_3_6_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.r suffix15534 = some suffix15567 := by decide +kernel

private theorem ok_root_3_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_6.l T5_1.l suffix14527 = some suffix15567 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_3.l T4_6.l T5_1.l suffix14528 = some suffix15567
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15044)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14789)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14561)
            · exact ok_root_3_6_1_b24_b0
            · exact ok_root_3_6_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14627)
            · exact ok_root_3_6_1_b24_b2
            · exact ok_root_3_6_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14692)
            · exact ok_root_3_6_1_b24_b4
            · exact ok_root_3_6_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14756)
            · exact ok_root_3_6_1_b24_b6
            · exact ok_root_3_6_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14822)
            · exact ok_root_3_6_1_b24_b8
            · exact ok_root_3_6_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14888)
            · exact ok_root_3_6_1_b24_b10
            · exact ok_root_3_6_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14948)
            · exact ok_root_3_6_1_b24_b12
            · exact ok_root_3_6_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15011)
            · exact ok_root_3_6_1_b24_b14
            · exact ok_root_3_6_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15306)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15077)
            · exact ok_root_3_6_1_b24_b16
            · exact ok_root_3_6_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15143)
            · exact ok_root_3_6_1_b24_b18
            · exact ok_root_3_6_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15207)
            · exact ok_root_3_6_1_b24_b20
            · exact ok_root_3_6_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15273)
            · exact ok_root_3_6_1_b24_b22
            · exact ok_root_3_6_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15339)
            · exact ok_root_3_6_1_b24_b24
            · exact ok_root_3_6_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15405)
            · exact ok_root_3_6_1_b24_b26
            · exact ok_root_3_6_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15468)
            · exact ok_root_3_6_1_b24_b28
            · exact ok_root_3_6_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15534)
            · exact ok_root_3_6_1_b24_b30
            · exact ok_root_3_6_1_b24_b31

private theorem ok_root_3_6_1_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.r.l suffix15568 = some suffix15601 := by decide +kernel

private theorem ok_root_3_6_1_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.r.r suffix15601 = some suffix15602 := by decide +kernel

private theorem ok_root_3_6_1_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.r.l suffix15602 = some suffix15635 := by decide +kernel

private theorem ok_root_3_6_1_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.r.r suffix15635 = some suffix15636 := by decide +kernel

private theorem ok_root_3_6_1_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.r.l suffix15636 = some suffix15665 := by decide +kernel

private theorem ok_root_3_6_1_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.r.r suffix15665 = some suffix15666 := by decide +kernel

private theorem ok_root_3_6_1_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.r.l suffix15666 = some suffix15697 := by decide +kernel

private theorem ok_root_3_6_1_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.r.r suffix15697 = some suffix15698 := by decide +kernel

private theorem ok_root_3_6_1_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.r.l suffix15698 = some suffix15731 := by decide +kernel

private theorem ok_root_3_6_1_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.r.r suffix15731 = some suffix15732 := by decide +kernel

private theorem ok_root_3_6_1_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.r.l suffix15732 = some suffix15765 := by decide +kernel

private theorem ok_root_3_6_1_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.r.r suffix15765 = some suffix15797 := by decide +kernel

private theorem ok_root_3_6_1_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.r.l suffix15797 = some suffix15830 := by decide +kernel

private theorem ok_root_3_6_1_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.r.r suffix15830 = some suffix15831 := by decide +kernel

private theorem ok_root_3_6_1_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.r.l suffix15831 = some suffix15864 := by decide +kernel

private theorem ok_root_3_6_1_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.r.r suffix15864 = some suffix15894 := by decide +kernel

private theorem ok_root_3_6_1_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.r.l suffix15894 = some suffix15925 := by decide +kernel

private theorem ok_root_3_6_1_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.r.r suffix15925 = some suffix15926 := by decide +kernel

private theorem ok_root_3_6_1_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.r.l suffix15926 = some suffix15959 := by decide +kernel

private theorem ok_root_3_6_1_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.r.r suffix15959 = some suffix15960 := by decide +kernel

private theorem ok_root_3_6_1_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.r.l suffix15960 = some suffix15986 := by decide +kernel

private theorem ok_root_3_6_1_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.r.r suffix15986 = some suffix15987 := by decide +kernel

private theorem ok_root_3_6_1_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.r.l suffix15987 = some suffix16020 := by decide +kernel

private theorem ok_root_3_6_1_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.r.r suffix16020 = some suffix16021 := by decide +kernel

private theorem ok_root_3_6_1_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.r.l suffix16021 = some suffix16054 := by decide +kernel

private theorem ok_root_3_6_1_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.r.r suffix16054 = some suffix16055 := by decide +kernel

private theorem ok_root_3_6_1_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.r.l suffix16055 = some suffix16088 := by decide +kernel

private theorem ok_root_3_6_1_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.r.r suffix16088 = some suffix16120 := by decide +kernel

private theorem ok_root_3_6_1_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.r.l suffix16120 = some suffix16153 := by decide +kernel

private theorem ok_root_3_6_1_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.r.r suffix16153 = some suffix16154 := by decide +kernel

private theorem ok_root_3_6_1_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.r.l suffix16154 = some suffix16187 := by decide +kernel

private theorem ok_root_3_6_1_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.r.r suffix16187 = some suffix16220 := by decide +kernel

private theorem ok_root_3_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_6.l T5_1.r suffix15567 = some suffix16220 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_3.l T4_6.l T5_1.r suffix15568 = some suffix16220
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15894)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15698)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15601)
            · exact ok_root_3_6_1_b25_b0
            · exact ok_root_3_6_1_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15635)
            · exact ok_root_3_6_1_b25_b2
            · exact ok_root_3_6_1_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15665)
            · exact ok_root_3_6_1_b25_b4
            · exact ok_root_3_6_1_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15697)
            · exact ok_root_3_6_1_b25_b6
            · exact ok_root_3_6_1_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15797)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15731)
            · exact ok_root_3_6_1_b25_b8
            · exact ok_root_3_6_1_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15765)
            · exact ok_root_3_6_1_b25_b10
            · exact ok_root_3_6_1_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15830)
            · exact ok_root_3_6_1_b25_b12
            · exact ok_root_3_6_1_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15864)
            · exact ok_root_3_6_1_b25_b14
            · exact ok_root_3_6_1_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15925)
            · exact ok_root_3_6_1_b25_b16
            · exact ok_root_3_6_1_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15959)
            · exact ok_root_3_6_1_b25_b18
            · exact ok_root_3_6_1_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15986)
            · exact ok_root_3_6_1_b25_b20
            · exact ok_root_3_6_1_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16020)
            · exact ok_root_3_6_1_b25_b22
            · exact ok_root_3_6_1_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16054)
            · exact ok_root_3_6_1_b25_b24
            · exact ok_root_3_6_1_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16088)
            · exact ok_root_3_6_1_b25_b26
            · exact ok_root_3_6_1_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16153)
            · exact ok_root_3_6_1_b25_b28
            · exact ok_root_3_6_1_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16187)
            · exact ok_root_3_6_1_b25_b30
            · exact ok_root_3_6_1_b25_b31

private theorem ok_root_3_6_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.l suffix16221 = some suffix16253 := by decide +kernel

private theorem ok_root_3_6_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.r suffix16253 = some suffix16286 := by decide +kernel

private theorem ok_root_3_6_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.l suffix16286 = some suffix16287 := by decide +kernel

private theorem ok_root_3_6_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.r suffix16287 = some suffix16288 := by decide +kernel

private theorem ok_root_3_6_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.l suffix16288 = some suffix16299 := by decide +kernel

private theorem ok_root_3_6_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.r suffix16299 = some suffix16328 := by decide +kernel

private theorem ok_root_3_6_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.l suffix16328 = some suffix16329 := by decide +kernel

private theorem ok_root_3_6_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.r suffix16329 = some suffix16330 := by decide +kernel

private theorem ok_root_3_6_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.l suffix16330 = some suffix16360 := by decide +kernel

private theorem ok_root_3_6_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.r suffix16360 = some suffix16393 := by decide +kernel

private theorem ok_root_3_6_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.l suffix16393 = some suffix16394 := by decide +kernel

private theorem ok_root_3_6_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.r suffix16394 = some suffix16395 := by decide +kernel

private theorem ok_root_3_6_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.l suffix16395 = some suffix16411 := by decide +kernel

private theorem ok_root_3_6_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.r suffix16411 = some suffix16442 := by decide +kernel

private theorem ok_root_3_6_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.l suffix16442 = some suffix16443 := by decide +kernel

private theorem ok_root_3_6_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.r suffix16443 = some suffix16444 := by decide +kernel

private theorem ok_root_3_6_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.l suffix16444 = some suffix16477 := by decide +kernel

private theorem ok_root_3_6_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.r suffix16477 = some suffix16510 := by decide +kernel

private theorem ok_root_3_6_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.l suffix16510 = some suffix16511 := by decide +kernel

private theorem ok_root_3_6_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.r suffix16511 = some suffix16512 := by decide +kernel

private theorem ok_root_3_6_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.l suffix16512 = some suffix16543 := by decide +kernel

private theorem ok_root_3_6_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.r suffix16543 = some suffix16576 := by decide +kernel

private theorem ok_root_3_6_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.l suffix16576 = some suffix16577 := by decide +kernel

private theorem ok_root_3_6_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.r suffix16577 = some suffix16601 := by decide +kernel

private theorem ok_root_3_6_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.l suffix16601 = some suffix16634 := by decide +kernel

private theorem ok_root_3_6_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.r suffix16634 = some suffix16667 := by decide +kernel

private theorem ok_root_3_6_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.l suffix16667 = some suffix16668 := by decide +kernel

private theorem ok_root_3_6_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.r suffix16668 = some suffix16698 := by decide +kernel

private theorem ok_root_3_6_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.l suffix16698 = some suffix16730 := by decide +kernel

private theorem ok_root_3_6_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.r suffix16730 = some suffix16763 := by decide +kernel

private theorem ok_root_3_6_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.l suffix16763 = some suffix16764 := by decide +kernel

private theorem ok_root_3_6_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.r suffix16764 = some suffix16792 := by decide +kernel

private theorem ok_root_3_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.l T4_6.r T5_1.l suffix16220 = some suffix16792 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_3.l T4_6.r T5_1.l suffix16221 = some suffix16792
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16444)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16253)
            · exact ok_root_3_6_1_b26_b0
            · exact ok_root_3_6_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16287)
            · exact ok_root_3_6_1_b26_b2
            · exact ok_root_3_6_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16299)
            · exact ok_root_3_6_1_b26_b4
            · exact ok_root_3_6_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16329)
            · exact ok_root_3_6_1_b26_b6
            · exact ok_root_3_6_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16360)
            · exact ok_root_3_6_1_b26_b8
            · exact ok_root_3_6_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16394)
            · exact ok_root_3_6_1_b26_b10
            · exact ok_root_3_6_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16411)
            · exact ok_root_3_6_1_b26_b12
            · exact ok_root_3_6_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16443)
            · exact ok_root_3_6_1_b26_b14
            · exact ok_root_3_6_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16601)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16477)
            · exact ok_root_3_6_1_b26_b16
            · exact ok_root_3_6_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16511)
            · exact ok_root_3_6_1_b26_b18
            · exact ok_root_3_6_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16543)
            · exact ok_root_3_6_1_b26_b20
            · exact ok_root_3_6_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16577)
            · exact ok_root_3_6_1_b26_b22
            · exact ok_root_3_6_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16634)
            · exact ok_root_3_6_1_b26_b24
            · exact ok_root_3_6_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16668)
            · exact ok_root_3_6_1_b26_b26
            · exact ok_root_3_6_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16730)
            · exact ok_root_3_6_1_b26_b28
            · exact ok_root_3_6_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16764)
            · exact ok_root_3_6_1_b26_b30
            · exact ok_root_3_6_1_b26_b31

private theorem ok_root_3_6_1_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.l suffix16793 = some suffix16794 := by decide +kernel

private theorem ok_root_3_6_1_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.r suffix16794 = some suffix16795 := by decide +kernel

private theorem ok_root_3_6_1_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.l suffix16795 = some suffix16796 := by decide +kernel

private theorem ok_root_3_6_1_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.r suffix16796 = some suffix16796 := by decide +kernel

private theorem ok_root_3_6_1_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.l suffix16796 = some suffix16797 := by decide +kernel

private theorem ok_root_3_6_1_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.r suffix16797 = some suffix16798 := by decide +kernel

private theorem ok_root_3_6_1_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.l suffix16798 = some suffix16799 := by decide +kernel

private theorem ok_root_3_6_1_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.r suffix16799 = some suffix16799 := by decide +kernel

private theorem ok_root_3_6_1_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.l suffix16799 = some suffix16832 := by decide +kernel

private theorem ok_root_3_6_1_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.r suffix16832 = some suffix16833 := by decide +kernel

private theorem ok_root_3_6_1_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.l suffix16833 = some suffix16834 := by decide +kernel

private theorem ok_root_3_6_1_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.r suffix16834 = some suffix16835 := by decide +kernel

private theorem ok_root_3_6_1_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.l suffix16835 = some suffix16866 := by decide +kernel

private theorem ok_root_3_6_1_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.r suffix16866 = some suffix16867 := by decide +kernel

private theorem ok_root_3_6_1_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.l suffix16867 = some suffix16868 := by decide +kernel

private theorem ok_root_3_6_1_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.r suffix16868 = some suffix16869 := by decide +kernel

private theorem ok_root_3_6_1_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.l suffix16869 = some suffix16902 := by decide +kernel

private theorem ok_root_3_6_1_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.r suffix16902 = some suffix16903 := by decide +kernel

private theorem ok_root_3_6_1_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.l suffix16903 = some suffix16904 := by decide +kernel

private theorem ok_root_3_6_1_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.r suffix16904 = some suffix16905 := by decide +kernel

private theorem ok_root_3_6_1_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.l suffix16905 = some suffix16937 := by decide +kernel

private theorem ok_root_3_6_1_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.r suffix16937 = some suffix16938 := by decide +kernel

private theorem ok_root_3_6_1_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.l suffix16938 = some suffix16939 := by decide +kernel

private theorem ok_root_3_6_1_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.r suffix16939 = some suffix16940 := by decide +kernel

private theorem ok_root_3_6_1_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.l suffix16940 = some suffix16973 := by decide +kernel

private theorem ok_root_3_6_1_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.r suffix16973 = some suffix16999 := by decide +kernel

private theorem ok_root_3_6_1_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.l suffix16999 = some suffix17024 := by decide +kernel

private theorem ok_root_3_6_1_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.r suffix17024 = some suffix17025 := by decide +kernel

private theorem ok_root_3_6_1_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.l suffix17025 = some suffix17058 := by decide +kernel

private theorem ok_root_3_6_1_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.r suffix17058 = some suffix17090 := by decide +kernel

private theorem ok_root_3_6_1_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.l suffix17090 = some suffix17117 := by decide +kernel

private theorem ok_root_3_6_1_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_4.r.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.r suffix17117 = some suffix17118 := by decide +kernel

private theorem ok_root_3_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.l T4_6.r T5_1.r suffix16792 = some suffix17118 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_5.r T3_3.l T4_6.r T5_1.r suffix16793 = some suffix17118
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16869)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16794)
            · exact ok_root_3_6_1_b27_b0
            · exact ok_root_3_6_1_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16796)
            · exact ok_root_3_6_1_b27_b2
            · exact ok_root_3_6_1_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16797)
            · exact ok_root_3_6_1_b27_b4
            · exact ok_root_3_6_1_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16799)
            · exact ok_root_3_6_1_b27_b6
            · exact ok_root_3_6_1_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16832)
            · exact ok_root_3_6_1_b27_b8
            · exact ok_root_3_6_1_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16834)
            · exact ok_root_3_6_1_b27_b10
            · exact ok_root_3_6_1_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16866)
            · exact ok_root_3_6_1_b27_b12
            · exact ok_root_3_6_1_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16868)
            · exact ok_root_3_6_1_b27_b14
            · exact ok_root_3_6_1_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16940)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16902)
            · exact ok_root_3_6_1_b27_b16
            · exact ok_root_3_6_1_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16904)
            · exact ok_root_3_6_1_b27_b18
            · exact ok_root_3_6_1_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16937)
            · exact ok_root_3_6_1_b27_b20
            · exact ok_root_3_6_1_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16939)
            · exact ok_root_3_6_1_b27_b22
            · exact ok_root_3_6_1_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16973)
            · exact ok_root_3_6_1_b27_b24
            · exact ok_root_3_6_1_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17024)
            · exact ok_root_3_6_1_b27_b26
            · exact ok_root_3_6_1_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17058)
            · exact ok_root_3_6_1_b27_b28
            · exact ok_root_3_6_1_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17117)
            · exact ok_root_3_6_1_b27_b30
            · exact ok_root_3_6_1_b27_b31

private theorem ok_root_3_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_6.l T5_1.l suffix17118 = some suffix17340 := by decide +kernel

private theorem ok_root_3_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_6.l T5_1.r suffix17340 = some suffix17530 := by decide +kernel

private theorem ok_root_3_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_5.r T3_3.r T4_6.r T5_1.l suffix17530 = some suffix17635 := by decide +kernel

private theorem ok_root_3_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_5.r T3_3.r T4_6.r T5_1.r suffix17635 = some suffix17746 := by decide +kernel

private theorem ok_root_3_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_3.v).add T4_6.v).add T5_1.v) T1_4 T2_5 T3_3 T4_6 T5_1 suffix13245 = some suffix17746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_3 T4_6 T5_1 suffix13246 = some suffix17746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13917)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13362)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13353)
            · exact ok_root_3_6_1_b0
            · exact ok_root_3_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13360)
            · exact ok_root_3_6_1_b2
            · exact ok_root_3_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13362)
            · exact ok_root_3_6_1_b4
            · exact ok_root_3_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13362)
            · exact ok_root_3_6_1_b6
            · exact ok_root_3_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13747)
            · exact ok_root_3_6_1_b8
            · exact ok_root_3_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13897)
            · exact ok_root_3_6_1_b10
            · exact ok_root_3_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13909)
            · exact ok_root_3_6_1_b12
            · exact ok_root_3_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13916)
            · exact ok_root_3_6_1_b14
            · exact ok_root_3_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14527)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14338)
            · exact ok_root_3_6_1_b16
            · exact ok_root_3_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14504)
            · exact ok_root_3_6_1_b18
            · exact ok_root_3_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14519)
            · exact ok_root_3_6_1_b20
            · exact ok_root_3_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14525)
            · exact ok_root_3_6_1_b22
            · exact ok_root_3_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15567)
            · exact ok_root_3_6_1_b24
            · exact ok_root_3_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16792)
            · exact ok_root_3_6_1_b26
            · exact ok_root_3_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17340)
            · exact ok_root_3_6_1_b28
            · exact ok_root_3_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17635)
            · exact ok_root_3_6_1_b30
            · exact ok_root_3_6_1_b31

private theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix17746 = some suffix17759 := by decide +kernel

private theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix17759 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix17760 = some suffix17760 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix12839 = some suffix17760 := by
  have h12 : allH [] run_root_3_6 suffix17760 = some suffix17760 := rfl
  have h11 := prepend (f := run_root_3_6) ok_root_3_6_11 h12
  have h10 := prepend (f := run_root_3_6) ok_root_3_6_10 h11
  have h9 := prepend (f := run_root_3_6) ok_root_3_6_9 h10
  have h8 := prepend (f := run_root_3_6) ok_root_3_6_8 h9
  have h7 := prepend (f := run_root_3_6) ok_root_3_6_7 h8
  have h6 := prepend (f := run_root_3_6) ok_root_3_6_6 h7
  have h5 := prepend (f := run_root_3_6) ok_root_3_6_5 h6
  have h4 := prepend (f := run_root_3_6) ok_root_3_6_4 h5
  have h3 := prepend (f := run_root_3_6) ok_root_3_6_3 h4
  have h2 := prepend (f := run_root_3_6) ok_root_3_6_2 h3
  have h1 := prepend (f := run_root_3_6) ok_root_3_6_1 h2
  have h0 := prepend (f := run_root_3_6) ok_root_3_6_0 h1
  exact h0

private theorem ok_root_3_7 : run_root_3 T4_7 suffix17760 = some suffix17771 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix17771 = some suffix17773 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix17773 = some suffix17775 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix17775 = some suffix17777 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix17777 = some suffix17785 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix12295 = some suffix17785 := by
  have h12 : allH [] run_root_3 suffix17785 = some suffix17785 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix17785 = some suffix17836 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix17836 = some suffix17852 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix17852 = some suffix17871 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix17871 = some suffix17928 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix17928 = some suffix17941 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix17941 = some suffix17944 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix17944 = some suffix17947 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix17947 = some suffix17953 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_5.v) T1_4 T2_5 L3 L4 L5 suffix0 = some suffix17953 := by
  have h12 : allH [] run_root suffix17953 = some suffix17953 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_5 L3 L4 L5 hs_4_5 = true := by
  rw [Replay04_05.original]
  exact Replay04_05.checked
#print axioms sub2_4_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
