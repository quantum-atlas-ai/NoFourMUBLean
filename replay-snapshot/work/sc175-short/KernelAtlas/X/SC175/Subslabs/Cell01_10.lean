import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_10.v).add v.v) T1_1 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add v.v) T1_1 T2_10 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix31 = some suffix33 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix33 = some suffix34 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix34 = some suffix34 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix34 = some suffix34 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix34 = some suffix34 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix34 = some suffix37 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix37 = some suffix40 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix40 = some suffix52 := by decide +kernel

private noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_8.v).add v.v) T1_1 T2_10 T3_1 T4_8 v

private theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix52 = some suffix53 := by decide +kernel

private theorem ok_root_1_8_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_6.l suffix54 = some suffix55 := by decide +kernel

private theorem ok_root_1_8_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_6.r suffix55 = some suffix140 := by decide +kernel

private theorem ok_root_1_8_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_6.l suffix140 = some suffix141 := by decide +kernel

private theorem ok_root_1_8_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_6.r suffix141 = some suffix278 := by decide +kernel

private theorem ok_root_1_8_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_6.l suffix278 = some suffix279 := by decide +kernel

private theorem ok_root_1_8_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_6.r suffix279 = some suffix350 := by decide +kernel

private theorem ok_root_1_8_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_6.l suffix350 = some suffix351 := by decide +kernel

private theorem ok_root_1_8_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_6.r suffix351 = some suffix492 := by decide +kernel

private theorem ok_root_1_8_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_6.l suffix492 = some suffix493 := by decide +kernel

private theorem ok_root_1_8_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_6.r suffix493 = some suffix540 := by decide +kernel

private theorem ok_root_1_8_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_6.l suffix540 = some suffix541 := by decide +kernel

private theorem ok_root_1_8_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_6.r suffix541 = some suffix654 := by decide +kernel

private theorem ok_root_1_8_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_6.l suffix654 = some suffix655 := by decide +kernel

private theorem ok_root_1_8_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_6.r suffix655 = some suffix692 := by decide +kernel

private theorem ok_root_1_8_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_6.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_1_8_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_6.r suffix693 = some suffix811 := by decide +kernel

private theorem ok_root_1_8_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_6.l suffix811 = some suffix811 := by decide +kernel

private theorem ok_root_1_8_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_6.r suffix811 = some suffix811 := by decide +kernel

private theorem ok_root_1_8_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_6.l suffix811 = some suffix811 := by decide +kernel

private theorem ok_root_1_8_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_6.r suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_1_8_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_6.l suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_1_8_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_6.r suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_1_8_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_6.l suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_1_8_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_6.r suffix812 = some suffix813 := by decide +kernel

private theorem ok_root_1_8_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_6.l suffix813 = some suffix813 := by decide +kernel

private theorem ok_root_1_8_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_6.r suffix813 = some suffix814 := by decide +kernel

private theorem ok_root_1_8_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_6.l suffix814 = some suffix814 := by decide +kernel

private theorem ok_root_1_8_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_6.r suffix814 = some suffix815 := by decide +kernel

private theorem ok_root_1_8_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_6.l suffix815 = some suffix815 := by decide +kernel

private theorem ok_root_1_8_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_6.r suffix815 = some suffix816 := by decide +kernel

private theorem ok_root_1_8_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_6.l suffix816 = some suffix816 := by decide +kernel

private theorem ok_root_1_8_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_6.r suffix816 = some suffix818 := by decide +kernel

private theorem ok_root_1_8_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_6.v) T1_1 T2_10 T3_1 T4_8 T5_6 suffix53 = some suffix818 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_1 T4_8 T5_6 suffix54 = some suffix818
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
            · exact ok_root_1_8_6_b0
            · exact ok_root_1_8_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix141)
            · exact ok_root_1_8_6_b2
            · exact ok_root_1_8_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix279)
            · exact ok_root_1_8_6_b4
            · exact ok_root_1_8_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix351)
            · exact ok_root_1_8_6_b6
            · exact ok_root_1_8_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_1_8_6_b8
            · exact ok_root_1_8_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
            · exact ok_root_1_8_6_b10
            · exact ok_root_1_8_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
            · exact ok_root_1_8_6_b12
            · exact ok_root_1_8_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_1_8_6_b14
            · exact ok_root_1_8_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
            · exact ok_root_1_8_6_b16
            · exact ok_root_1_8_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
            · exact ok_root_1_8_6_b18
            · exact ok_root_1_8_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_1_8_6_b20
            · exact ok_root_1_8_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_1_8_6_b22
            · exact ok_root_1_8_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
            · exact ok_root_1_8_6_b24
            · exact ok_root_1_8_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_1_8_6_b26
            · exact ok_root_1_8_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
            · exact ok_root_1_8_6_b28
            · exact ok_root_1_8_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_1_8_6_b30
            · exact ok_root_1_8_6_b31

private theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_7.l suffix819 = some suffix976 := by decide +kernel

private theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_7.r suffix976 = some suffix1048 := by decide +kernel

private theorem ok_root_1_8_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l suffix1049 = some suffix1050 := by decide +kernel

private theorem ok_root_1_8_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_1_8_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_1_8_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r suffix1052 = some suffix1053 := by decide +kernel

private theorem ok_root_1_8_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l suffix1053 = some suffix1086 := by decide +kernel

private theorem ok_root_1_8_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r suffix1086 = some suffix1119 := by decide +kernel

private theorem ok_root_1_8_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l suffix1119 = some suffix1149 := by decide +kernel

private theorem ok_root_1_8_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r suffix1149 = some suffix1182 := by decide +kernel

private theorem ok_root_1_8_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l suffix1182 = some suffix1183 := by decide +kernel

private theorem ok_root_1_8_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r suffix1183 = some suffix1184 := by decide +kernel

private theorem ok_root_1_8_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l suffix1184 = some suffix1185 := by decide +kernel

private theorem ok_root_1_8_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r suffix1185 = some suffix1186 := by decide +kernel

private theorem ok_root_1_8_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l suffix1186 = some suffix1219 := by decide +kernel

private theorem ok_root_1_8_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r suffix1219 = some suffix1252 := by decide +kernel

private theorem ok_root_1_8_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l suffix1252 = some suffix1285 := by decide +kernel

private theorem ok_root_1_8_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r suffix1285 = some suffix1318 := by decide +kernel

private theorem ok_root_1_8_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l suffix1318 = some suffix1319 := by decide +kernel

private theorem ok_root_1_8_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r suffix1319 = some suffix1320 := by decide +kernel

private theorem ok_root_1_8_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l suffix1320 = some suffix1321 := by decide +kernel

private theorem ok_root_1_8_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r suffix1321 = some suffix1322 := by decide +kernel

private theorem ok_root_1_8_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l suffix1322 = some suffix1350 := by decide +kernel

private theorem ok_root_1_8_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r suffix1350 = some suffix1383 := by decide +kernel

private theorem ok_root_1_8_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l suffix1383 = some suffix1399 := by decide +kernel

private theorem ok_root_1_8_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r suffix1399 = some suffix1428 := by decide +kernel

private theorem ok_root_1_8_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l suffix1428 = some suffix1429 := by decide +kernel

private theorem ok_root_1_8_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r suffix1429 = some suffix1430 := by decide +kernel

private theorem ok_root_1_8_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l suffix1430 = some suffix1431 := by decide +kernel

private theorem ok_root_1_8_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r suffix1431 = some suffix1432 := by decide +kernel

private theorem ok_root_1_8_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l suffix1432 = some suffix1465 := by decide +kernel

private theorem ok_root_1_8_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r suffix1465 = some suffix1498 := by decide +kernel

private theorem ok_root_1_8_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l suffix1498 = some suffix1530 := by decide +kernel

private theorem ok_root_1_8_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r suffix1530 = some suffix1563 := by decide +kernel

private theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.l suffix1048 = some suffix1563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.l suffix1049 = some suffix1563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_1_8_7_b2_b0
            · exact ok_root_1_8_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_1_8_7_b2_b2
            · exact ok_root_1_8_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
            · exact ok_root_1_8_7_b2_b4
            · exact ok_root_1_8_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_1_8_7_b2_b6
            · exact ok_root_1_8_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_1_8_7_b2_b8
            · exact ok_root_1_8_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
            · exact ok_root_1_8_7_b2_b10
            · exact ok_root_1_8_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
            · exact ok_root_1_8_7_b2_b12
            · exact ok_root_1_8_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_1_8_7_b2_b14
            · exact ok_root_1_8_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_1_8_7_b2_b16
            · exact ok_root_1_8_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_1_8_7_b2_b18
            · exact ok_root_1_8_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_1_8_7_b2_b20
            · exact ok_root_1_8_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_1_8_7_b2_b22
            · exact ok_root_1_8_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_1_8_7_b2_b24
            · exact ok_root_1_8_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_1_8_7_b2_b26
            · exact ok_root_1_8_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
            · exact ok_root_1_8_7_b2_b28
            · exact ok_root_1_8_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_1_8_7_b2_b30
            · exact ok_root_1_8_7_b2_b31

private theorem ok_root_1_8_7_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.l suffix1564 = some suffix1565 := by decide +kernel

private theorem ok_root_1_8_7_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.r suffix1565 = some suffix1566 := by decide +kernel

private theorem ok_root_1_8_7_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.l suffix1566 = some suffix1567 := by decide +kernel

private theorem ok_root_1_8_7_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_1_8_7_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.l suffix1567 = some suffix1600 := by decide +kernel

private theorem ok_root_1_8_7_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.r suffix1600 = some suffix1601 := by decide +kernel

private theorem ok_root_1_8_7_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.l suffix1601 = some suffix1633 := by decide +kernel

private theorem ok_root_1_8_7_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.r suffix1633 = some suffix1643 := by decide +kernel

private theorem ok_root_1_8_7_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.l suffix1643 = some suffix1644 := by decide +kernel

private theorem ok_root_1_8_7_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.r suffix1644 = some suffix1644 := by decide +kernel

private theorem ok_root_1_8_7_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.l suffix1644 = some suffix1645 := by decide +kernel

private theorem ok_root_1_8_7_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.r suffix1645 = some suffix1645 := by decide +kernel

private theorem ok_root_1_8_7_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.l suffix1645 = some suffix1678 := by decide +kernel

private theorem ok_root_1_8_7_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.r suffix1678 = some suffix1679 := by decide +kernel

private theorem ok_root_1_8_7_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.l suffix1679 = some suffix1710 := by decide +kernel

private theorem ok_root_1_8_7_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.r suffix1710 = some suffix1719 := by decide +kernel

private theorem ok_root_1_8_7_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.l suffix1719 = some suffix1720 := by decide +kernel

private theorem ok_root_1_8_7_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.r.r suffix1720 = some suffix1720 := by decide +kernel

private theorem ok_root_1_8_7_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.l suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_1_8_7_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.r.r suffix1721 = some suffix1721 := by decide +kernel

private theorem ok_root_1_8_7_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.l suffix1721 = some suffix1752 := by decide +kernel

private theorem ok_root_1_8_7_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.r.r suffix1752 = some suffix1763 := by decide +kernel

private theorem ok_root_1_8_7_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.l suffix1763 = some suffix1795 := by decide +kernel

private theorem ok_root_1_8_7_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.r.r suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_1_8_7_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.l suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_1_8_7_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.r.r suffix1797 = some suffix1797 := by decide +kernel

private theorem ok_root_1_8_7_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.l suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_1_8_7_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.r.r suffix1798 = some suffix1798 := by decide +kernel

private theorem ok_root_1_8_7_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.l suffix1798 = some suffix1829 := by decide +kernel

private theorem ok_root_1_8_7_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.r.r suffix1829 = some suffix1830 := by decide +kernel

private theorem ok_root_1_8_7_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.l suffix1830 = some suffix1863 := by decide +kernel

private theorem ok_root_1_8_7_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.r.r suffix1863 = some suffix1864 := by decide +kernel

private theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.r suffix1563 = some suffix1864 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.l T4_8.r T5_7.r suffix1564 = some suffix1864
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
            · exact ok_root_1_8_7_b3_b0
            · exact ok_root_1_8_7_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_1_8_7_b3_b2
            · exact ok_root_1_8_7_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
            · exact ok_root_1_8_7_b3_b4
            · exact ok_root_1_8_7_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_1_8_7_b3_b6
            · exact ok_root_1_8_7_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
            · exact ok_root_1_8_7_b3_b8
            · exact ok_root_1_8_7_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
            · exact ok_root_1_8_7_b3_b10
            · exact ok_root_1_8_7_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_1_8_7_b3_b12
            · exact ok_root_1_8_7_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_1_8_7_b3_b14
            · exact ok_root_1_8_7_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_1_8_7_b3_b16
            · exact ok_root_1_8_7_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_1_8_7_b3_b18
            · exact ok_root_1_8_7_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_1_8_7_b3_b20
            · exact ok_root_1_8_7_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_1_8_7_b3_b22
            · exact ok_root_1_8_7_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
            · exact ok_root_1_8_7_b3_b24
            · exact ok_root_1_8_7_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
            · exact ok_root_1_8_7_b3_b26
            · exact ok_root_1_8_7_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_1_8_7_b3_b28
            · exact ok_root_1_8_7_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_1_8_7_b3_b30
            · exact ok_root_1_8_7_b3_b31

private theorem ok_root_1_8_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix1865 = some suffix1866 := by decide +kernel

private theorem ok_root_1_8_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix1866 = some suffix1867 := by decide +kernel

private theorem ok_root_1_8_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix1867 = some suffix1900 := by decide +kernel

private theorem ok_root_1_8_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix1900 = some suffix1933 := by decide +kernel

private theorem ok_root_1_8_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix1933 = some suffix1934 := by decide +kernel

private theorem ok_root_1_8_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix1934 = some suffix1935 := by decide +kernel

private theorem ok_root_1_8_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix1935 = some suffix1960 := by decide +kernel

private theorem ok_root_1_8_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix1960 = some suffix1993 := by decide +kernel

private theorem ok_root_1_8_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix1993 = some suffix1994 := by decide +kernel

private theorem ok_root_1_8_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix1994 = some suffix1995 := by decide +kernel

private theorem ok_root_1_8_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix1995 = some suffix2028 := by decide +kernel

private theorem ok_root_1_8_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2028 = some suffix2061 := by decide +kernel

private theorem ok_root_1_8_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2061 = some suffix2062 := by decide +kernel

private theorem ok_root_1_8_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2062 = some suffix2063 := by decide +kernel

private theorem ok_root_1_8_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2063 = some suffix2094 := by decide +kernel

private theorem ok_root_1_8_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2094 = some suffix2127 := by decide +kernel

private theorem ok_root_1_8_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix2127 = some suffix2128 := by decide +kernel

private theorem ok_root_1_8_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix2128 = some suffix2129 := by decide +kernel

private theorem ok_root_1_8_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix2129 = some suffix2130 := by decide +kernel

private theorem ok_root_1_8_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix2130 = some suffix2131 := by decide +kernel

private theorem ok_root_1_8_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix2131 = some suffix2131 := by decide +kernel

private theorem ok_root_1_8_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix2131 = some suffix2131 := by decide +kernel

private theorem ok_root_1_8_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix2131 = some suffix2132 := by decide +kernel

private theorem ok_root_1_8_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix2132 = some suffix2133 := by decide +kernel

private theorem ok_root_1_8_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix2133 = some suffix2134 := by decide +kernel

private theorem ok_root_1_8_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix2134 = some suffix2135 := by decide +kernel

private theorem ok_root_1_8_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix2135 = some suffix2136 := by decide +kernel

private theorem ok_root_1_8_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix2136 = some suffix2137 := by decide +kernel

private theorem ok_root_1_8_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix2137 = some suffix2137 := by decide +kernel

private theorem ok_root_1_8_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix2137 = some suffix2137 := by decide +kernel

private theorem ok_root_1_8_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix2137 = some suffix2138 := by decide +kernel

private theorem ok_root_1_8_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix2138 = some suffix2139 := by decide +kernel

private theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.l suffix1864 = some suffix2139 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.l suffix1865 = some suffix2139
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_1_8_7_b4_b0
            · exact ok_root_1_8_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_1_8_7_b4_b2
            · exact ok_root_1_8_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
            · exact ok_root_1_8_7_b4_b4
            · exact ok_root_1_8_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_1_8_7_b4_b6
            · exact ok_root_1_8_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1994)
            · exact ok_root_1_8_7_b4_b8
            · exact ok_root_1_8_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
            · exact ok_root_1_8_7_b4_b10
            · exact ok_root_1_8_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2062)
            · exact ok_root_1_8_7_b4_b12
            · exact ok_root_1_8_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_1_8_7_b4_b14
            · exact ok_root_1_8_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
            · exact ok_root_1_8_7_b4_b16
            · exact ok_root_1_8_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2130)
            · exact ok_root_1_8_7_b4_b18
            · exact ok_root_1_8_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
            · exact ok_root_1_8_7_b4_b20
            · exact ok_root_1_8_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_1_8_7_b4_b22
            · exact ok_root_1_8_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2134)
            · exact ok_root_1_8_7_b4_b24
            · exact ok_root_1_8_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2136)
            · exact ok_root_1_8_7_b4_b26
            · exact ok_root_1_8_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_1_8_7_b4_b28
            · exact ok_root_1_8_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_1_8_7_b4_b30
            · exact ok_root_1_8_7_b4_b31

private theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_7.r suffix2139 = some suffix2312 := by decide +kernel

private theorem ok_root_1_8_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix2313 = some suffix2346 := by decide +kernel

private theorem ok_root_1_8_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r suffix2346 = some suffix2379 := by decide +kernel

private theorem ok_root_1_8_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l suffix2379 = some suffix2412 := by decide +kernel

private theorem ok_root_1_8_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r suffix2412 = some suffix2445 := by decide +kernel

private theorem ok_root_1_8_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l suffix2445 = some suffix2476 := by decide +kernel

private theorem ok_root_1_8_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r suffix2476 = some suffix2509 := by decide +kernel

private theorem ok_root_1_8_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l suffix2509 = some suffix2532 := by decide +kernel

private theorem ok_root_1_8_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r suffix2532 = some suffix2565 := by decide +kernel

private theorem ok_root_1_8_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l suffix2565 = some suffix2598 := by decide +kernel

private theorem ok_root_1_8_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r suffix2598 = some suffix2631 := by decide +kernel

private theorem ok_root_1_8_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l suffix2631 = some suffix2664 := by decide +kernel

private theorem ok_root_1_8_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r suffix2664 = some suffix2697 := by decide +kernel

private theorem ok_root_1_8_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l suffix2697 = some suffix2730 := by decide +kernel

private theorem ok_root_1_8_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r suffix2730 = some suffix2763 := by decide +kernel

private theorem ok_root_1_8_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l suffix2763 = some suffix2796 := by decide +kernel

private theorem ok_root_1_8_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r suffix2796 = some suffix2829 := by decide +kernel

private theorem ok_root_1_8_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix2829 = some suffix2857 := by decide +kernel

private theorem ok_root_1_8_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r suffix2857 = some suffix2890 := by decide +kernel

private theorem ok_root_1_8_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l suffix2890 = some suffix2914 := by decide +kernel

private theorem ok_root_1_8_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r suffix2914 = some suffix2947 := by decide +kernel

private theorem ok_root_1_8_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l suffix2947 = some suffix2948 := by decide +kernel

private theorem ok_root_1_8_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r suffix2948 = some suffix2977 := by decide +kernel

private theorem ok_root_1_8_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l suffix2977 = some suffix2987 := by decide +kernel

private theorem ok_root_1_8_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r suffix2987 = some suffix3016 := by decide +kernel

private theorem ok_root_1_8_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l suffix3016 = some suffix3049 := by decide +kernel

private theorem ok_root_1_8_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r suffix3049 = some suffix3082 := by decide +kernel

private theorem ok_root_1_8_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l suffix3082 = some suffix3115 := by decide +kernel

private theorem ok_root_1_8_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r suffix3115 = some suffix3148 := by decide +kernel

private theorem ok_root_1_8_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l suffix3148 = some suffix3172 := by decide +kernel

private theorem ok_root_1_8_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r suffix3172 = some suffix3205 := by decide +kernel

private theorem ok_root_1_8_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l suffix3205 = some suffix3225 := by decide +kernel

private theorem ok_root_1_8_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r suffix3225 = some suffix3258 := by decide +kernel

private theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_7.l suffix2312 = some suffix3258 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_8.r T5_7.l suffix2313 = some suffix3258
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_1_8_7_b6_b0
            · exact ok_root_1_8_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_1_8_7_b6_b2
            · exact ok_root_1_8_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_1_8_7_b6_b4
            · exact ok_root_1_8_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_1_8_7_b6_b6
            · exact ok_root_1_8_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
            · exact ok_root_1_8_7_b6_b8
            · exact ok_root_1_8_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
            · exact ok_root_1_8_7_b6_b10
            · exact ok_root_1_8_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_1_8_7_b6_b12
            · exact ok_root_1_8_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_1_8_7_b6_b14
            · exact ok_root_1_8_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2857)
            · exact ok_root_1_8_7_b6_b16
            · exact ok_root_1_8_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
            · exact ok_root_1_8_7_b6_b18
            · exact ok_root_1_8_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_1_8_7_b6_b20
            · exact ok_root_1_8_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_1_8_7_b6_b22
            · exact ok_root_1_8_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
            · exact ok_root_1_8_7_b6_b24
            · exact ok_root_1_8_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_1_8_7_b6_b26
            · exact ok_root_1_8_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_1_8_7_b6_b28
            · exact ok_root_1_8_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_1_8_7_b6_b30
            · exact ok_root_1_8_7_b6_b31

private theorem ok_root_1_8_7_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l suffix3259 = some suffix3292 := by decide +kernel

private theorem ok_root_1_8_7_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r suffix3292 = some suffix3325 := by decide +kernel

private theorem ok_root_1_8_7_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l suffix3325 = some suffix3358 := by decide +kernel

private theorem ok_root_1_8_7_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r suffix3358 = some suffix3385 := by decide +kernel

private theorem ok_root_1_8_7_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l suffix3385 = some suffix3418 := by decide +kernel

private theorem ok_root_1_8_7_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r suffix3418 = some suffix3419 := by decide +kernel

private theorem ok_root_1_8_7_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.l suffix3419 = some suffix3451 := by decide +kernel

private theorem ok_root_1_8_7_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.r suffix3451 = some suffix3465 := by decide +kernel

private theorem ok_root_1_8_7_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.l suffix3465 = some suffix3498 := by decide +kernel

private theorem ok_root_1_8_7_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.r suffix3498 = some suffix3530 := by decide +kernel

private theorem ok_root_1_8_7_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.l suffix3530 = some suffix3563 := by decide +kernel

private theorem ok_root_1_8_7_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.r suffix3563 = some suffix3594 := by decide +kernel

private theorem ok_root_1_8_7_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.l suffix3594 = some suffix3627 := by decide +kernel

private theorem ok_root_1_8_7_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.r suffix3627 = some suffix3660 := by decide +kernel

private theorem ok_root_1_8_7_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.l suffix3660 = some suffix3693 := by decide +kernel

private theorem ok_root_1_8_7_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.r suffix3693 = some suffix3725 := by decide +kernel

private theorem ok_root_1_8_7_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l suffix3725 = some suffix3758 := by decide +kernel

private theorem ok_root_1_8_7_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r suffix3758 = some suffix3788 := by decide +kernel

private theorem ok_root_1_8_7_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l suffix3788 = some suffix3821 := by decide +kernel

private theorem ok_root_1_8_7_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r suffix3821 = some suffix3854 := by decide +kernel

private theorem ok_root_1_8_7_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l suffix3854 = some suffix3887 := by decide +kernel

private theorem ok_root_1_8_7_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r suffix3887 = some suffix3888 := by decide +kernel

private theorem ok_root_1_8_7_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.l suffix3888 = some suffix3921 := by decide +kernel

private theorem ok_root_1_8_7_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.r suffix3921 = some suffix3947 := by decide +kernel

private theorem ok_root_1_8_7_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.l suffix3947 = some suffix3980 := by decide +kernel

private theorem ok_root_1_8_7_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.r suffix3980 = some suffix4010 := by decide +kernel

private theorem ok_root_1_8_7_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.l suffix4010 = some suffix4043 := by decide +kernel

private theorem ok_root_1_8_7_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.r suffix4043 = some suffix4076 := by decide +kernel

private theorem ok_root_1_8_7_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.l suffix4076 = some suffix4109 := by decide +kernel

private theorem ok_root_1_8_7_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.r suffix4109 = some suffix4110 := by decide +kernel

private theorem ok_root_1_8_7_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.l suffix4110 = some suffix4143 := by decide +kernel

private theorem ok_root_1_8_7_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.r suffix4143 = some suffix4176 := by decide +kernel

private theorem ok_root_1_8_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_7.r suffix3258 = some suffix4176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_8.r T5_7.r suffix3259 = some suffix4176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3465)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_1_8_7_b7_b0
            · exact ok_root_1_8_7_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3358)
            · exact ok_root_1_8_7_b7_b2
            · exact ok_root_1_8_7_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3418)
            · exact ok_root_1_8_7_b7_b4
            · exact ok_root_1_8_7_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3451)
            · exact ok_root_1_8_7_b7_b6
            · exact ok_root_1_8_7_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3498)
            · exact ok_root_1_8_7_b7_b8
            · exact ok_root_1_8_7_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
            · exact ok_root_1_8_7_b7_b10
            · exact ok_root_1_8_7_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_1_8_7_b7_b12
            · exact ok_root_1_8_7_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
            · exact ok_root_1_8_7_b7_b14
            · exact ok_root_1_8_7_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3947)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
            · exact ok_root_1_8_7_b7_b16
            · exact ok_root_1_8_7_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
            · exact ok_root_1_8_7_b7_b18
            · exact ok_root_1_8_7_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_1_8_7_b7_b20
            · exact ok_root_1_8_7_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_1_8_7_b7_b22
            · exact ok_root_1_8_7_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_1_8_7_b7_b24
            · exact ok_root_1_8_7_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_1_8_7_b7_b26
            · exact ok_root_1_8_7_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
            · exact ok_root_1_8_7_b7_b28
            · exact ok_root_1_8_7_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
            · exact ok_root_1_8_7_b7_b30
            · exact ok_root_1_8_7_b7_b31

private theorem ok_root_1_8_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_7.l suffix4176 = some suffix4257 := by decide +kernel

private theorem ok_root_1_8_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_7.r suffix4257 = some suffix4260 := by decide +kernel

private theorem ok_root_1_8_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.l.l T4_8.r.l T5_7.l.l suffix4261 = some suffix4262 := by decide +kernel

private theorem ok_root_1_8_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.l.l T4_8.r.l T5_7.l.r suffix4262 = some suffix4263 := by decide +kernel

private theorem ok_root_1_8_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.l.l T4_8.r.r T5_7.l.l suffix4263 = some suffix4264 := by decide +kernel

private theorem ok_root_1_8_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.l.l T4_8.r.r T5_7.l.r suffix4264 = some suffix4265 := by decide +kernel

private theorem ok_root_1_8_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.l.r T4_8.r.l T5_7.l.l suffix4265 = some suffix4298 := by decide +kernel

private theorem ok_root_1_8_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.l.r T4_8.r.l T5_7.l.r suffix4298 = some suffix4331 := by decide +kernel

private theorem ok_root_1_8_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.l.r T4_8.r.r T5_7.l.l suffix4331 = some suffix4364 := by decide +kernel

private theorem ok_root_1_8_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.l.r T4_8.r.r T5_7.l.r suffix4364 = some suffix4397 := by decide +kernel

private theorem ok_root_1_8_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.l.l T4_8.r.l T5_7.l.l suffix4397 = some suffix4398 := by decide +kernel

private theorem ok_root_1_8_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.l.l T4_8.r.l T5_7.l.r suffix4398 = some suffix4399 := by decide +kernel

private theorem ok_root_1_8_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.l.l T4_8.r.r T5_7.l.l suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_1_8_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.l.l T4_8.r.r T5_7.l.r suffix4400 = some suffix4401 := by decide +kernel

private theorem ok_root_1_8_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.l.r T4_8.r.l T5_7.l.l suffix4401 = some suffix4426 := by decide +kernel

private theorem ok_root_1_8_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.l.r T4_8.r.l T5_7.l.r suffix4426 = some suffix4444 := by decide +kernel

private theorem ok_root_1_8_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.l.r T4_8.r.r T5_7.l.l suffix4444 = some suffix4468 := by decide +kernel

private theorem ok_root_1_8_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.l.r T4_8.r.r T5_7.l.r suffix4468 = some suffix4490 := by decide +kernel

private theorem ok_root_1_8_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.l.l T4_8.r.l T5_7.l.l suffix4490 = some suffix4491 := by decide +kernel

private theorem ok_root_1_8_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.l.l T4_8.r.l T5_7.l.r suffix4491 = some suffix4492 := by decide +kernel

private theorem ok_root_1_8_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.l.l T4_8.r.r T5_7.l.l suffix4492 = some suffix4493 := by decide +kernel

private theorem ok_root_1_8_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.l.l T4_8.r.r T5_7.l.r suffix4493 = some suffix4494 := by decide +kernel

private theorem ok_root_1_8_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.l.r T4_8.r.l T5_7.l.l suffix4494 = some suffix4525 := by decide +kernel

private theorem ok_root_1_8_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.l.r T4_8.r.l T5_7.l.r suffix4525 = some suffix4555 := by decide +kernel

private theorem ok_root_1_8_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.l.r T4_8.r.r T5_7.l.l suffix4555 = some suffix4587 := by decide +kernel

private theorem ok_root_1_8_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.l.r T4_8.r.r T5_7.l.r suffix4587 = some suffix4620 := by decide +kernel

private theorem ok_root_1_8_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.l.l T4_8.r.l T5_7.l.l suffix4620 = some suffix4621 := by decide +kernel

private theorem ok_root_1_8_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.l.l T4_8.r.l T5_7.l.r suffix4621 = some suffix4621 := by decide +kernel

private theorem ok_root_1_8_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.l.l T4_8.r.r T5_7.l.l suffix4621 = some suffix4622 := by decide +kernel

private theorem ok_root_1_8_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.l.l T4_8.r.r T5_7.l.r suffix4622 = some suffix4623 := by decide +kernel

private theorem ok_root_1_8_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.l.r T4_8.r.l T5_7.l.l suffix4623 = some suffix4635 := by decide +kernel

private theorem ok_root_1_8_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.l.r T4_8.r.l T5_7.l.r suffix4635 = some suffix4645 := by decide +kernel

private theorem ok_root_1_8_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.l.r T4_8.r.r T5_7.l.l suffix4645 = some suffix4665 := by decide +kernel

private theorem ok_root_1_8_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.l.r T4_8.r.r T5_7.l.r suffix4665 = some suffix4688 := by decide +kernel

private theorem ok_root_1_8_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_7.l suffix4260 = some suffix4688 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.r T3_1.l T4_8.r T5_7.l suffix4261 = some suffix4688
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
            · exact ok_root_1_8_7_b10_b0
            · exact ok_root_1_8_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_1_8_7_b10_b2
            · exact ok_root_1_8_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
            · exact ok_root_1_8_7_b10_b4
            · exact ok_root_1_8_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4364)
            · exact ok_root_1_8_7_b10_b6
            · exact ok_root_1_8_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_1_8_7_b10_b8
            · exact ok_root_1_8_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_1_8_7_b10_b10
            · exact ok_root_1_8_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
            · exact ok_root_1_8_7_b10_b12
            · exact ok_root_1_8_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
            · exact ok_root_1_8_7_b10_b14
            · exact ok_root_1_8_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4620)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_1_8_7_b10_b16
            · exact ok_root_1_8_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
            · exact ok_root_1_8_7_b10_b18
            · exact ok_root_1_8_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4525)
            · exact ok_root_1_8_7_b10_b20
            · exact ok_root_1_8_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
            · exact ok_root_1_8_7_b10_b22
            · exact ok_root_1_8_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
            · exact ok_root_1_8_7_b10_b24
            · exact ok_root_1_8_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
            · exact ok_root_1_8_7_b10_b26
            · exact ok_root_1_8_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
            · exact ok_root_1_8_7_b10_b28
            · exact ok_root_1_8_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_1_8_7_b10_b30
            · exact ok_root_1_8_7_b10_b31

private theorem ok_root_1_8_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_7.r suffix4688 = some suffix4806 := by decide +kernel

private theorem ok_root_1_8_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_7.l suffix4806 = some suffix4958 := by decide +kernel

private theorem ok_root_1_8_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_7.r suffix4958 = some suffix4990 := by decide +kernel

private theorem ok_root_1_8_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.l suffix4991 = some suffix5024 := by decide +kernel

private theorem ok_root_1_8_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.r suffix5024 = some suffix5057 := by decide +kernel

private theorem ok_root_1_8_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.l suffix5057 = some suffix5090 := by decide +kernel

private theorem ok_root_1_8_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.r suffix5090 = some suffix5123 := by decide +kernel

private theorem ok_root_1_8_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.l suffix5123 = some suffix5156 := by decide +kernel

private theorem ok_root_1_8_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.r suffix5156 = some suffix5189 := by decide +kernel

private theorem ok_root_1_8_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.l suffix5189 = some suffix5221 := by decide +kernel

private theorem ok_root_1_8_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.r suffix5221 = some suffix5254 := by decide +kernel

private theorem ok_root_1_8_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.l suffix5254 = some suffix5287 := by decide +kernel

private theorem ok_root_1_8_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.r suffix5287 = some suffix5319 := by decide +kernel

private theorem ok_root_1_8_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.l suffix5319 = some suffix5349 := by decide +kernel

private theorem ok_root_1_8_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.r suffix5349 = some suffix5382 := by decide +kernel

private theorem ok_root_1_8_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.l suffix5382 = some suffix5399 := by decide +kernel

private theorem ok_root_1_8_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.r suffix5399 = some suffix5426 := by decide +kernel

private theorem ok_root_1_8_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.l suffix5426 = some suffix5443 := by decide +kernel

private theorem ok_root_1_8_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.r suffix5443 = some suffix5475 := by decide +kernel

private theorem ok_root_1_8_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.l suffix5475 = some suffix5508 := by decide +kernel

private theorem ok_root_1_8_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.r suffix5508 = some suffix5541 := by decide +kernel

private theorem ok_root_1_8_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.l suffix5541 = some suffix5574 := by decide +kernel

private theorem ok_root_1_8_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.r suffix5574 = some suffix5607 := by decide +kernel

private theorem ok_root_1_8_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.l suffix5607 = some suffix5631 := by decide +kernel

private theorem ok_root_1_8_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.r suffix5631 = some suffix5664 := by decide +kernel

private theorem ok_root_1_8_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.l suffix5664 = some suffix5692 := by decide +kernel

private theorem ok_root_1_8_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.r suffix5692 = some suffix5725 := by decide +kernel

private theorem ok_root_1_8_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.l suffix5725 = some suffix5748 := by decide +kernel

private theorem ok_root_1_8_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.r suffix5748 = some suffix5774 := by decide +kernel

private theorem ok_root_1_8_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.l suffix5774 = some suffix5803 := by decide +kernel

private theorem ok_root_1_8_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.r suffix5803 = some suffix5836 := by decide +kernel

private theorem ok_root_1_8_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.l suffix5836 = some suffix5837 := by decide +kernel

private theorem ok_root_1_8_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.r suffix5837 = some suffix5858 := by decide +kernel

private theorem ok_root_1_8_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.l suffix5858 = some suffix5875 := by decide +kernel

private theorem ok_root_1_8_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.r suffix5875 = some suffix5908 := by decide +kernel

private theorem ok_root_1_8_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_7.l suffix4990 = some suffix5908 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.r T3_1.r T4_8.r T5_7.l suffix4991 = some suffix5908
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5475)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
            · exact ok_root_1_8_7_b14_b0
            · exact ok_root_1_8_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5090)
            · exact ok_root_1_8_7_b14_b2
            · exact ok_root_1_8_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
            · exact ok_root_1_8_7_b14_b4
            · exact ok_root_1_8_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5221)
            · exact ok_root_1_8_7_b14_b6
            · exact ok_root_1_8_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5287)
            · exact ok_root_1_8_7_b14_b8
            · exact ok_root_1_8_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
            · exact ok_root_1_8_7_b14_b10
            · exact ok_root_1_8_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5399)
            · exact ok_root_1_8_7_b14_b12
            · exact ok_root_1_8_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5443)
            · exact ok_root_1_8_7_b14_b14
            · exact ok_root_1_8_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5508)
            · exact ok_root_1_8_7_b14_b16
            · exact ok_root_1_8_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5574)
            · exact ok_root_1_8_7_b14_b18
            · exact ok_root_1_8_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
            · exact ok_root_1_8_7_b14_b20
            · exact ok_root_1_8_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5692)
            · exact ok_root_1_8_7_b14_b22
            · exact ok_root_1_8_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5748)
            · exact ok_root_1_8_7_b14_b24
            · exact ok_root_1_8_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5803)
            · exact ok_root_1_8_7_b14_b26
            · exact ok_root_1_8_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
            · exact ok_root_1_8_7_b14_b28
            · exact ok_root_1_8_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
            · exact ok_root_1_8_7_b14_b30
            · exact ok_root_1_8_7_b14_b31

private theorem ok_root_1_8_7_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.l T5_7.r.l suffix5909 = some suffix5942 := by decide +kernel

private theorem ok_root_1_8_7_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.l T5_7.r.r suffix5942 = some suffix5961 := by decide +kernel

private theorem ok_root_1_8_7_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.r T5_7.r.l suffix5961 = some suffix5994 := by decide +kernel

private theorem ok_root_1_8_7_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_8.r.r T5_7.r.r suffix5994 = some suffix6015 := by decide +kernel

private theorem ok_root_1_8_7_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.l T5_7.r.l suffix6015 = some suffix6048 := by decide +kernel

private theorem ok_root_1_8_7_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.l T5_7.r.r suffix6048 = some suffix6049 := by decide +kernel

private theorem ok_root_1_8_7_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.r T5_7.r.l suffix6049 = some suffix6082 := by decide +kernel

private theorem ok_root_1_8_7_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_8.r.r T5_7.r.r suffix6082 = some suffix6111 := by decide +kernel

private theorem ok_root_1_8_7_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.l T5_7.r.l suffix6111 = some suffix6129 := by decide +kernel

private theorem ok_root_1_8_7_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.l T5_7.r.r suffix6129 = some suffix6130 := by decide +kernel

private theorem ok_root_1_8_7_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.r T5_7.r.l suffix6130 = some suffix6156 := by decide +kernel

private theorem ok_root_1_8_7_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_8.r.r T5_7.r.r suffix6156 = some suffix6157 := by decide +kernel

private theorem ok_root_1_8_7_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.l T5_7.r.l suffix6157 = some suffix6174 := by decide +kernel

private theorem ok_root_1_8_7_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.l T5_7.r.r suffix6174 = some suffix6175 := by decide +kernel

private theorem ok_root_1_8_7_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.r T5_7.r.l suffix6175 = some suffix6204 := by decide +kernel

private theorem ok_root_1_8_7_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_8.r.r T5_7.r.r suffix6204 = some suffix6205 := by decide +kernel

private theorem ok_root_1_8_7_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.l T5_7.r.l suffix6205 = some suffix6235 := by decide +kernel

private theorem ok_root_1_8_7_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.l T5_7.r.r suffix6235 = some suffix6251 := by decide +kernel

private theorem ok_root_1_8_7_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.r T5_7.r.l suffix6251 = some suffix6284 := by decide +kernel

private theorem ok_root_1_8_7_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_8.r.r T5_7.r.r suffix6284 = some suffix6315 := by decide +kernel

private theorem ok_root_1_8_7_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.l T5_7.r.l suffix6315 = some suffix6348 := by decide +kernel

private theorem ok_root_1_8_7_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.l T5_7.r.r suffix6348 = some suffix6349 := by decide +kernel

private theorem ok_root_1_8_7_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.r T5_7.r.l suffix6349 = some suffix6382 := by decide +kernel

private theorem ok_root_1_8_7_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_8.r.r T5_7.r.r suffix6382 = some suffix6415 := by decide +kernel

private theorem ok_root_1_8_7_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.l T5_7.r.l suffix6415 = some suffix6426 := by decide +kernel

private theorem ok_root_1_8_7_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.l T5_7.r.r suffix6426 = some suffix6427 := by decide +kernel

private theorem ok_root_1_8_7_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.r T5_7.r.l suffix6427 = some suffix6457 := by decide +kernel

private theorem ok_root_1_8_7_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_8.r.r T5_7.r.r suffix6457 = some suffix6458 := by decide +kernel

private theorem ok_root_1_8_7_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.l T5_7.r.l suffix6458 = some suffix6459 := by decide +kernel

private theorem ok_root_1_8_7_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.l T5_7.r.r suffix6459 = some suffix6460 := by decide +kernel

private theorem ok_root_1_8_7_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.r T5_7.r.l suffix6460 = some suffix6493 := by decide +kernel

private theorem ok_root_1_8_7_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_8.r.r T5_7.r.r suffix6493 = some suffix6494 := by decide +kernel

private theorem ok_root_1_8_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_7.r suffix5908 = some suffix6494 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.r T3_1.r T4_8.r T5_7.r suffix5909 = some suffix6494
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_1_8_7_b15_b0
            · exact ok_root_1_8_7_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
            · exact ok_root_1_8_7_b15_b2
            · exact ok_root_1_8_7_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6048)
            · exact ok_root_1_8_7_b15_b4
            · exact ok_root_1_8_7_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6082)
            · exact ok_root_1_8_7_b15_b6
            · exact ok_root_1_8_7_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6129)
            · exact ok_root_1_8_7_b15_b8
            · exact ok_root_1_8_7_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
            · exact ok_root_1_8_7_b15_b10
            · exact ok_root_1_8_7_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6174)
            · exact ok_root_1_8_7_b15_b12
            · exact ok_root_1_8_7_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
            · exact ok_root_1_8_7_b15_b14
            · exact ok_root_1_8_7_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6415)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
            · exact ok_root_1_8_7_b15_b16
            · exact ok_root_1_8_7_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6284)
            · exact ok_root_1_8_7_b15_b18
            · exact ok_root_1_8_7_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
            · exact ok_root_1_8_7_b15_b20
            · exact ok_root_1_8_7_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6382)
            · exact ok_root_1_8_7_b15_b22
            · exact ok_root_1_8_7_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6426)
            · exact ok_root_1_8_7_b15_b24
            · exact ok_root_1_8_7_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_1_8_7_b15_b26
            · exact ok_root_1_8_7_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6459)
            · exact ok_root_1_8_7_b15_b28
            · exact ok_root_1_8_7_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
            · exact ok_root_1_8_7_b15_b30
            · exact ok_root_1_8_7_b15_b31

private theorem ok_root_1_8_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_7.l suffix6494 = some suffix6495 := by decide +kernel

private theorem ok_root_1_8_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_7.r suffix6495 = some suffix6496 := by decide +kernel

private theorem ok_root_1_8_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_7.l suffix6496 = some suffix6506 := by decide +kernel

private theorem ok_root_1_8_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_7.r suffix6506 = some suffix6515 := by decide +kernel

private theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_7.l suffix6515 = some suffix6516 := by decide +kernel

private theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_7.r suffix6516 = some suffix6519 := by decide +kernel

private theorem ok_root_1_8_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_7.l suffix6519 = some suffix6590 := by decide +kernel

private theorem ok_root_1_8_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_7.r suffix6590 = some suffix6734 := by decide +kernel

private theorem ok_root_1_8_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_7.l suffix6734 = some suffix6735 := by decide +kernel

private theorem ok_root_1_8_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_7.r suffix6735 = some suffix6735 := by decide +kernel

private theorem ok_root_1_8_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_7.l suffix6735 = some suffix6745 := by decide +kernel

private theorem ok_root_1_8_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_7.r suffix6745 = some suffix6750 := by decide +kernel

private theorem ok_root_1_8_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_7.l suffix6750 = some suffix6751 := by decide +kernel

private theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_7.r suffix6751 = some suffix6752 := by decide +kernel

private theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_7.l suffix6752 = some suffix6854 := by decide +kernel

private theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_7.r suffix6854 = some suffix6955 := by decide +kernel

private theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_1 T2_10 T3_1 T4_8 T5_7 suffix818 = some suffix6955 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_1 T4_8 T5_7 suffix819 = some suffix6955
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6494)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix976)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1563)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4688)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6734)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6495)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6590)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6735)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6745)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6854)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

private theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix6955 = some suffix7001 := by decide +kernel

private theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix7001 = some suffix7002 := by decide +kernel

private theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix52 = some suffix7002 := by
  have h12 : allH [] run_root_1_8 suffix7002 = some suffix7002 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

private noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_9.v).add v.v) T1_1 T2_10 T3_1 T4_9 v

private theorem ok_root_1_9_0 : run_root_1_9 T5_0 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_9_1 : run_root_1_9 T5_1 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_9_2 : run_root_1_9 T5_2 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix7002 = some suffix7002 := by decide +kernel

private theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix7002 = some suffix7029 := by decide +kernel

private theorem ok_root_1_9_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_9.l T5_7.l suffix7030 = some suffix7143 := by decide +kernel

private theorem ok_root_1_9_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_9.l T5_7.r suffix7143 = some suffix7204 := by decide +kernel

private theorem ok_root_1_9_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_9.r T5_7.l suffix7204 = some suffix7205 := by decide +kernel

private theorem ok_root_1_9_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_9.r T5_7.r suffix7205 = some suffix7205 := by decide +kernel

private theorem ok_root_1_9_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.l suffix7205 = some suffix7442 := by decide +kernel

private theorem ok_root_1_9_7_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.l suffix7443 = some suffix7463 := by decide +kernel

private theorem ok_root_1_9_7_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.r suffix7463 = some suffix7468 := by decide +kernel

private theorem ok_root_1_9_7_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.l suffix7468 = some suffix7468 := by decide +kernel

private theorem ok_root_1_9_7_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.r suffix7468 = some suffix7468 := by decide +kernel

private theorem ok_root_1_9_7_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.l suffix7468 = some suffix7469 := by decide +kernel

private theorem ok_root_1_9_7_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.r suffix7469 = some suffix7470 := by decide +kernel

private theorem ok_root_1_9_7_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.l suffix7470 = some suffix7470 := by decide +kernel

private theorem ok_root_1_9_7_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.r suffix7470 = some suffix7470 := by decide +kernel

private theorem ok_root_1_9_7_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.l suffix7470 = some suffix7501 := by decide +kernel

private theorem ok_root_1_9_7_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.r suffix7501 = some suffix7512 := by decide +kernel

private theorem ok_root_1_9_7_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.l suffix7512 = some suffix7513 := by decide +kernel

private theorem ok_root_1_9_7_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.r suffix7513 = some suffix7513 := by decide +kernel

private theorem ok_root_1_9_7_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.l suffix7513 = some suffix7514 := by decide +kernel

private theorem ok_root_1_9_7_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.r suffix7514 = some suffix7515 := by decide +kernel

private theorem ok_root_1_9_7_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.l suffix7515 = some suffix7516 := by decide +kernel

private theorem ok_root_1_9_7_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.r suffix7516 = some suffix7517 := by decide +kernel

private theorem ok_root_1_9_7_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.l suffix7517 = some suffix7542 := by decide +kernel

private theorem ok_root_1_9_7_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.l T5_7.r.r suffix7542 = some suffix7558 := by decide +kernel

private theorem ok_root_1_9_7_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.l suffix7558 = some suffix7559 := by decide +kernel

private theorem ok_root_1_9_7_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.l T4_9.l.r T5_7.r.r suffix7559 = some suffix7560 := by decide +kernel

private theorem ok_root_1_9_7_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.l suffix7560 = some suffix7584 := by decide +kernel

private theorem ok_root_1_9_7_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.l T5_7.r.r suffix7584 = some suffix7597 := by decide +kernel

private theorem ok_root_1_9_7_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.l suffix7597 = some suffix7598 := by decide +kernel

private theorem ok_root_1_9_7_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.l T3_1.r.r T4_9.l.r T5_7.r.r suffix7598 = some suffix7599 := by decide +kernel

private theorem ok_root_1_9_7_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.l suffix7599 = some suffix7632 := by decide +kernel

private theorem ok_root_1_9_7_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.l T5_7.r.r suffix7632 = some suffix7662 := by decide +kernel

private theorem ok_root_1_9_7_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.l suffix7662 = some suffix7678 := by decide +kernel

private theorem ok_root_1_9_7_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.l T4_9.l.r T5_7.r.r suffix7678 = some suffix7679 := by decide +kernel

private theorem ok_root_1_9_7_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.l suffix7679 = some suffix7712 := by decide +kernel

private theorem ok_root_1_9_7_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.l T5_7.r.r suffix7712 = some suffix7744 := by decide +kernel

private theorem ok_root_1_9_7_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.l suffix7744 = some suffix7745 := by decide +kernel

private theorem ok_root_1_9_7_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.l.r T3_1.r.r T4_9.l.r T5_7.r.r suffix7745 = some suffix7746 := by decide +kernel

private theorem ok_root_1_9_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.r suffix7442 = some suffix7746 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_1.r T4_9.l T5_7.r suffix7443 = some suffix7746
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7517)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
            · exact ok_root_1_9_7_b5_b0
            · exact ok_root_1_9_7_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
            · exact ok_root_1_9_7_b5_b2
            · exact ok_root_1_9_7_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_1_9_7_b5_b4
            · exact ok_root_1_9_7_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
            · exact ok_root_1_9_7_b5_b6
            · exact ok_root_1_9_7_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
            · exact ok_root_1_9_7_b5_b8
            · exact ok_root_1_9_7_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
            · exact ok_root_1_9_7_b5_b10
            · exact ok_root_1_9_7_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7514)
            · exact ok_root_1_9_7_b5_b12
            · exact ok_root_1_9_7_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7516)
            · exact ok_root_1_9_7_b5_b14
            · exact ok_root_1_9_7_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7542)
            · exact ok_root_1_9_7_b5_b16
            · exact ok_root_1_9_7_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_1_9_7_b5_b18
            · exact ok_root_1_9_7_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7584)
            · exact ok_root_1_9_7_b5_b20
            · exact ok_root_1_9_7_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7598)
            · exact ok_root_1_9_7_b5_b22
            · exact ok_root_1_9_7_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_1_9_7_b5_b24
            · exact ok_root_1_9_7_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
            · exact ok_root_1_9_7_b5_b26
            · exact ok_root_1_9_7_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
            · exact ok_root_1_9_7_b5_b28
            · exact ok_root_1_9_7_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7745)
            · exact ok_root_1_9_7_b5_b30
            · exact ok_root_1_9_7_b5_b31

private theorem ok_root_1_9_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.r T4_9.r T5_7.l suffix7746 = some suffix7747 := by decide +kernel

private theorem ok_root_1_9_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.r T4_9.r T5_7.r suffix7747 = some suffix7748 := by decide +kernel

private theorem ok_root_1_9_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_9.l T5_7.l suffix7748 = some suffix7833 := by decide +kernel

private theorem ok_root_1_9_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_9.l T5_7.r suffix7833 = some suffix7865 := by decide +kernel

private theorem ok_root_1_9_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.l T4_9.r T5_7.l suffix7865 = some suffix7866 := by decide +kernel

private theorem ok_root_1_9_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.l T4_9.r T5_7.r suffix7866 = some suffix7867 := by decide +kernel

private theorem ok_root_1_9_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.l suffix7868 = some suffix7897 := by decide +kernel

private theorem ok_root_1_9_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.r suffix7897 = some suffix7930 := by decide +kernel

private theorem ok_root_1_9_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.l suffix7930 = some suffix7931 := by decide +kernel

private theorem ok_root_1_9_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.r suffix7931 = some suffix7932 := by decide +kernel

private theorem ok_root_1_9_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.l suffix7932 = some suffix7933 := by decide +kernel

private theorem ok_root_1_9_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.r suffix7933 = some suffix7934 := by decide +kernel

private theorem ok_root_1_9_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.l suffix7934 = some suffix7935 := by decide +kernel

private theorem ok_root_1_9_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.r suffix7935 = some suffix7936 := by decide +kernel

private theorem ok_root_1_9_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.l.l suffix7936 = some suffix7937 := by decide +kernel

private theorem ok_root_1_9_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.l.r suffix7937 = some suffix7959 := by decide +kernel

private theorem ok_root_1_9_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.l.l suffix7959 = some suffix7960 := by decide +kernel

private theorem ok_root_1_9_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.l.r suffix7960 = some suffix7961 := by decide +kernel

private theorem ok_root_1_9_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.l.l suffix7961 = some suffix7962 := by decide +kernel

private theorem ok_root_1_9_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.l.r suffix7962 = some suffix7963 := by decide +kernel

private theorem ok_root_1_9_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.l.l suffix7963 = some suffix7963 := by decide +kernel

private theorem ok_root_1_9_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.l.r suffix7963 = some suffix7964 := by decide +kernel

private theorem ok_root_1_9_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.l suffix7964 = some suffix7993 := by decide +kernel

private theorem ok_root_1_9_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.l.r suffix7993 = some suffix8026 := by decide +kernel

private theorem ok_root_1_9_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.l suffix8026 = some suffix8027 := by decide +kernel

private theorem ok_root_1_9_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.l.r suffix8027 = some suffix8028 := by decide +kernel

private theorem ok_root_1_9_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.l suffix8028 = some suffix8043 := by decide +kernel

private theorem ok_root_1_9_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.l.r suffix8043 = some suffix8076 := by decide +kernel

private theorem ok_root_1_9_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.l suffix8076 = some suffix8077 := by decide +kernel

private theorem ok_root_1_9_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.l.r suffix8077 = some suffix8078 := by decide +kernel

private theorem ok_root_1_9_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.l.l suffix8078 = some suffix8097 := by decide +kernel

private theorem ok_root_1_9_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.l.r suffix8097 = some suffix8130 := by decide +kernel

private theorem ok_root_1_9_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.l.l suffix8130 = some suffix8131 := by decide +kernel

private theorem ok_root_1_9_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.l.r suffix8131 = some suffix8132 := by decide +kernel

private theorem ok_root_1_9_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.l.l suffix8132 = some suffix8142 := by decide +kernel

private theorem ok_root_1_9_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.l.r suffix8142 = some suffix8175 := by decide +kernel

private theorem ok_root_1_9_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.l.l suffix8175 = some suffix8176 := by decide +kernel

private theorem ok_root_1_9_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.l.r suffix8176 = some suffix8177 := by decide +kernel

private theorem ok_root_1_9_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.r T4_9.l T5_7.l suffix7867 = some suffix8177 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.r T3_1.r T4_9.l T5_7.l suffix7868 = some suffix8177
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7964)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7897)
            · exact ok_root_1_9_7_b12_b0
            · exact ok_root_1_9_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7931)
            · exact ok_root_1_9_7_b12_b2
            · exact ok_root_1_9_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
            · exact ok_root_1_9_7_b12_b4
            · exact ok_root_1_9_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
            · exact ok_root_1_9_7_b12_b6
            · exact ok_root_1_9_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
            · exact ok_root_1_9_7_b12_b8
            · exact ok_root_1_9_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_1_9_7_b12_b10
            · exact ok_root_1_9_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_1_9_7_b12_b12
            · exact ok_root_1_9_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
            · exact ok_root_1_9_7_b12_b14
            · exact ok_root_1_9_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
            · exact ok_root_1_9_7_b12_b16
            · exact ok_root_1_9_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8027)
            · exact ok_root_1_9_7_b12_b18
            · exact ok_root_1_9_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
            · exact ok_root_1_9_7_b12_b20
            · exact ok_root_1_9_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
            · exact ok_root_1_9_7_b12_b22
            · exact ok_root_1_9_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8097)
            · exact ok_root_1_9_7_b12_b24
            · exact ok_root_1_9_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
            · exact ok_root_1_9_7_b12_b26
            · exact ok_root_1_9_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8142)
            · exact ok_root_1_9_7_b12_b28
            · exact ok_root_1_9_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8176)
            · exact ok_root_1_9_7_b12_b30
            · exact ok_root_1_9_7_b12_b31

private theorem ok_root_1_9_7_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l suffix8178 = some suffix8205 := by decide +kernel

private theorem ok_root_1_9_7_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r suffix8205 = some suffix8206 := by decide +kernel

private theorem ok_root_1_9_7_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l suffix8206 = some suffix8207 := by decide +kernel

private theorem ok_root_1_9_7_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r suffix8207 = some suffix8207 := by decide +kernel

private theorem ok_root_1_9_7_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l suffix8207 = some suffix8208 := by decide +kernel

private theorem ok_root_1_9_7_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r suffix8208 = some suffix8209 := by decide +kernel

private theorem ok_root_1_9_7_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l suffix8209 = some suffix8210 := by decide +kernel

private theorem ok_root_1_9_7_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r suffix8210 = some suffix8211 := by decide +kernel

private theorem ok_root_1_9_7_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l suffix8211 = some suffix8227 := by decide +kernel

private theorem ok_root_1_9_7_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r suffix8227 = some suffix8228 := by decide +kernel

private theorem ok_root_1_9_7_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l suffix8228 = some suffix8229 := by decide +kernel

private theorem ok_root_1_9_7_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r suffix8229 = some suffix8229 := by decide +kernel

private theorem ok_root_1_9_7_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l suffix8229 = some suffix8230 := by decide +kernel

private theorem ok_root_1_9_7_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r suffix8230 = some suffix8231 := by decide +kernel

private theorem ok_root_1_9_7_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l suffix8231 = some suffix8232 := by decide +kernel

private theorem ok_root_1_9_7_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r suffix8232 = some suffix8233 := by decide +kernel

private theorem ok_root_1_9_7_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l suffix8233 = some suffix8266 := by decide +kernel

private theorem ok_root_1_9_7_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r suffix8266 = some suffix8289 := by decide +kernel

private theorem ok_root_1_9_7_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l suffix8289 = some suffix8309 := by decide +kernel

private theorem ok_root_1_9_7_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r suffix8309 = some suffix8312 := by decide +kernel

private theorem ok_root_1_9_7_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l suffix8312 = some suffix8345 := by decide +kernel

private theorem ok_root_1_9_7_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r suffix8345 = some suffix8378 := by decide +kernel

private theorem ok_root_1_9_7_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l suffix8378 = some suffix8379 := by decide +kernel

private theorem ok_root_1_9_7_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r suffix8379 = some suffix8380 := by decide +kernel

private theorem ok_root_1_9_7_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l suffix8380 = some suffix8412 := by decide +kernel

private theorem ok_root_1_9_7_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r suffix8412 = some suffix8413 := by decide +kernel

private theorem ok_root_1_9_7_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l suffix8413 = some suffix8426 := by decide +kernel

private theorem ok_root_1_9_7_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r suffix8426 = some suffix8427 := by decide +kernel

private theorem ok_root_1_9_7_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l suffix8427 = some suffix8460 := by decide +kernel

private theorem ok_root_1_9_7_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r suffix8460 = some suffix8461 := by decide +kernel

private theorem ok_root_1_9_7_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l suffix8461 = some suffix8462 := by decide +kernel

private theorem ok_root_1_9_7_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.l.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r suffix8462 = some suffix8463 := by decide +kernel

private theorem ok_root_1_9_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.r T4_9.l T5_7.r suffix8177 = some suffix8463 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.r T3_1.r T4_9.l T5_7.r suffix8178 = some suffix8463
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8205)
            · exact ok_root_1_9_7_b13_b0
            · exact ok_root_1_9_7_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
            · exact ok_root_1_9_7_b13_b2
            · exact ok_root_1_9_7_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
            · exact ok_root_1_9_7_b13_b4
            · exact ok_root_1_9_7_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8210)
            · exact ok_root_1_9_7_b13_b6
            · exact ok_root_1_9_7_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8227)
            · exact ok_root_1_9_7_b13_b8
            · exact ok_root_1_9_7_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
            · exact ok_root_1_9_7_b13_b10
            · exact ok_root_1_9_7_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8230)
            · exact ok_root_1_9_7_b13_b12
            · exact ok_root_1_9_7_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_1_9_7_b13_b14
            · exact ok_root_1_9_7_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8266)
            · exact ok_root_1_9_7_b13_b16
            · exact ok_root_1_9_7_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8309)
            · exact ok_root_1_9_7_b13_b18
            · exact ok_root_1_9_7_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
            · exact ok_root_1_9_7_b13_b20
            · exact ok_root_1_9_7_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8379)
            · exact ok_root_1_9_7_b13_b22
            · exact ok_root_1_9_7_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8412)
            · exact ok_root_1_9_7_b13_b24
            · exact ok_root_1_9_7_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8426)
            · exact ok_root_1_9_7_b13_b26
            · exact ok_root_1_9_7_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8460)
            · exact ok_root_1_9_7_b13_b28
            · exact ok_root_1_9_7_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_1_9_7_b13_b30
            · exact ok_root_1_9_7_b13_b31

private theorem ok_root_1_9_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_10.r T3_1.r T4_9.r T5_7.l suffix8463 = some suffix8464 := by decide +kernel

private theorem ok_root_1_9_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_10.r T3_1.r T4_9.r T5_7.r suffix8464 = some suffix8471 := by decide +kernel

private theorem ok_root_1_9_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.l T4_9.l T5_7.l suffix8471 = some suffix8483 := by decide +kernel

private theorem ok_root_1_9_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.l T4_9.l T5_7.r suffix8483 = some suffix8490 := by decide +kernel

private theorem ok_root_1_9_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.l T4_9.r T5_7.l suffix8490 = some suffix8490 := by decide +kernel

private theorem ok_root_1_9_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.l T4_9.r T5_7.r suffix8490 = some suffix8491 := by decide +kernel

private theorem ok_root_1_9_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.r T4_9.l T5_7.l suffix8491 = some suffix8538 := by decide +kernel

private theorem ok_root_1_9_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.r T4_9.l T5_7.r suffix8538 = some suffix8719 := by decide +kernel

private theorem ok_root_1_9_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.l T3_1.r T4_9.r T5_7.l suffix8719 = some suffix8720 := by decide +kernel

private theorem ok_root_1_9_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.l T3_1.r T4_9.r T5_7.r suffix8720 = some suffix8721 := by decide +kernel

private theorem ok_root_1_9_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.l T4_9.l T5_7.l suffix8721 = some suffix8728 := by decide +kernel

private theorem ok_root_1_9_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_9.l T5_7.r suffix8728 = some suffix8737 := by decide +kernel

private theorem ok_root_1_9_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.l T4_9.r T5_7.l suffix8737 = some suffix8738 := by decide +kernel

private theorem ok_root_1_9_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.l T4_9.r T5_7.r suffix8738 = some suffix8739 := by decide +kernel

private theorem ok_root_1_9_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.l suffix8739 = some suffix8892 := by decide +kernel

private theorem ok_root_1_9_7_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l suffix8893 = some suffix8926 := by decide +kernel

private theorem ok_root_1_9_7_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r suffix8926 = some suffix8954 := by decide +kernel

private theorem ok_root_1_9_7_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l suffix8954 = some suffix8978 := by decide +kernel

private theorem ok_root_1_9_7_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r suffix8978 = some suffix8979 := by decide +kernel

private theorem ok_root_1_9_7_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l suffix8979 = some suffix9012 := by decide +kernel

private theorem ok_root_1_9_7_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r suffix9012 = some suffix9045 := by decide +kernel

private theorem ok_root_1_9_7_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l suffix9045 = some suffix9074 := by decide +kernel

private theorem ok_root_1_9_7_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r suffix9074 = some suffix9075 := by decide +kernel

private theorem ok_root_1_9_7_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l suffix9075 = some suffix9100 := by decide +kernel

private theorem ok_root_1_9_7_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r suffix9100 = some suffix9101 := by decide +kernel

private theorem ok_root_1_9_7_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l suffix9101 = some suffix9102 := by decide +kernel

private theorem ok_root_1_9_7_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r suffix9102 = some suffix9103 := by decide +kernel

private theorem ok_root_1_9_7_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l suffix9103 = some suffix9136 := by decide +kernel

private theorem ok_root_1_9_7_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r suffix9136 = some suffix9137 := by decide +kernel

private theorem ok_root_1_9_7_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l suffix9137 = some suffix9168 := by decide +kernel

private theorem ok_root_1_9_7_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.l T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r suffix9168 = some suffix9169 := by decide +kernel

private theorem ok_root_1_9_7_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.l suffix9169 = some suffix9170 := by decide +kernel

private theorem ok_root_1_9_7_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.l T5_7.r.r suffix9170 = some suffix9171 := by decide +kernel

private theorem ok_root_1_9_7_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.l suffix9171 = some suffix9172 := by decide +kernel

private theorem ok_root_1_9_7_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.l T4_9.l.r T5_7.r.r suffix9172 = some suffix9173 := by decide +kernel

private theorem ok_root_1_9_7_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.l suffix9173 = some suffix9174 := by decide +kernel

private theorem ok_root_1_9_7_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.l T5_7.r.r suffix9174 = some suffix9175 := by decide +kernel

private theorem ok_root_1_9_7_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.l suffix9175 = some suffix9180 := by decide +kernel

private theorem ok_root_1_9_7_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.l T3_1.r.r T4_9.l.r T5_7.r.r suffix9180 = some suffix9181 := by decide +kernel

private theorem ok_root_1_9_7_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.l suffix9181 = some suffix9182 := by decide +kernel

private theorem ok_root_1_9_7_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.l T5_7.r.r suffix9182 = some suffix9183 := by decide +kernel

private theorem ok_root_1_9_7_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.l suffix9183 = some suffix9184 := by decide +kernel

private theorem ok_root_1_9_7_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.l T4_9.l.r T5_7.r.r suffix9184 = some suffix9185 := by decide +kernel

private theorem ok_root_1_9_7_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.l suffix9185 = some suffix9186 := by decide +kernel

private theorem ok_root_1_9_7_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.l.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.l T5_7.r.r suffix9186 = some suffix9187 := by decide +kernel

private theorem ok_root_1_9_7_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.l.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.l suffix9187 = some suffix9188 := by decide +kernel

private theorem ok_root_1_9_7_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_9.l.r.v).add T5_7.r.r.v) T1_1.r.r T2_10.r.r T3_1.r.r T4_9.l.r T5_7.r.r suffix9188 = some suffix9189 := by decide +kernel

private theorem ok_root_1_9_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.r suffix8892 = some suffix9189 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_10.r T3_1.r T4_9.l T5_7.r suffix8893 = some suffix9189
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_1_9_7_b29_b0
            · exact ok_root_1_9_7_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_1_9_7_b29_b2
            · exact ok_root_1_9_7_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_1_9_7_b29_b4
            · exact ok_root_1_9_7_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9074)
            · exact ok_root_1_9_7_b29_b6
            · exact ok_root_1_9_7_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9100)
            · exact ok_root_1_9_7_b29_b8
            · exact ok_root_1_9_7_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
            · exact ok_root_1_9_7_b29_b10
            · exact ok_root_1_9_7_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_1_9_7_b29_b12
            · exact ok_root_1_9_7_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
            · exact ok_root_1_9_7_b29_b14
            · exact ok_root_1_9_7_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
            · exact ok_root_1_9_7_b29_b16
            · exact ok_root_1_9_7_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9172)
            · exact ok_root_1_9_7_b29_b18
            · exact ok_root_1_9_7_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9174)
            · exact ok_root_1_9_7_b29_b20
            · exact ok_root_1_9_7_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
            · exact ok_root_1_9_7_b29_b22
            · exact ok_root_1_9_7_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9182)
            · exact ok_root_1_9_7_b29_b24
            · exact ok_root_1_9_7_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
            · exact ok_root_1_9_7_b29_b26
            · exact ok_root_1_9_7_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_1_9_7_b29_b28
            · exact ok_root_1_9_7_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9188)
            · exact ok_root_1_9_7_b29_b30
            · exact ok_root_1_9_7_b29_b31

private theorem ok_root_1_9_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_10.r T3_1.r T4_9.r T5_7.l suffix9189 = some suffix9194 := by decide +kernel

private theorem ok_root_1_9_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_10.r T3_1.r T4_9.r T5_7.r suffix9194 = some suffix9210 := by decide +kernel

private theorem ok_root_1_9_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_9.v).add T5_7.v) T1_1 T2_10 T3_1 T4_9 T5_7 suffix7029 = some suffix9210 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_1 T4_9 T5_7 suffix7030 = some suffix9210
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7143)
            · exact ok_root_1_9_7_b0
            · exact ok_root_1_9_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_1_9_7_b2
            · exact ok_root_1_9_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7442)
            · exact ok_root_1_9_7_b4
            · exact ok_root_1_9_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7747)
            · exact ok_root_1_9_7_b6
            · exact ok_root_1_9_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
            · exact ok_root_1_9_7_b8
            · exact ok_root_1_9_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7866)
            · exact ok_root_1_9_7_b10
            · exact ok_root_1_9_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
            · exact ok_root_1_9_7_b12
            · exact ok_root_1_9_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8464)
            · exact ok_root_1_9_7_b14
            · exact ok_root_1_9_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8483)
            · exact ok_root_1_9_7_b16
            · exact ok_root_1_9_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
            · exact ok_root_1_9_7_b18
            · exact ok_root_1_9_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_1_9_7_b20
            · exact ok_root_1_9_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8720)
            · exact ok_root_1_9_7_b22
            · exact ok_root_1_9_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
            · exact ok_root_1_9_7_b24
            · exact ok_root_1_9_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8738)
            · exact ok_root_1_9_7_b26
            · exact ok_root_1_9_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_1_9_7_b28
            · exact ok_root_1_9_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9194)
            · exact ok_root_1_9_7_b30
            · exact ok_root_1_9_7_b31

private theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix9210 = some suffix9262 := by decide +kernel

private theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix9262 = some suffix9262 := by decide +kernel

private theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix9262 = some suffix9262 := by decide +kernel

private theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix9262 = some suffix9262 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix7002 = some suffix9262 := by
  have h12 : allH [] run_root_1_9 suffix9262 = some suffix9262 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

private theorem ok_root_1_10 : run_root_1 T4_10 suffix9262 = some suffix9266 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix9266 = some suffix9268 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix31 = some suffix9268 := by
  have h12 : allH [] run_root_1 suffix9268 = some suffix9268 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_2.v).add v.v) T1_1 T2_10 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix9268 = some suffix9268 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix9268 = some suffix9270 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix9270 = some suffix9353 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix9353 = some suffix9356 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix9356 = some suffix9358 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix9358 = some suffix9360 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix9360 = some suffix9360 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix9360 = some suffix9362 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix9362 = some suffix9507 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix9507 = some suffix9639 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix9639 = some suffix9643 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix9643 = some suffix9643 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9268 = some suffix9643 := by
  have h12 : allH [] run_root_2 suffix9643 = some suffix9643 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_3.v).add v.v) T1_1 T2_10 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9643 = some suffix9643 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix9643 = some suffix9648 := by decide +kernel

private noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_3.v).add T4_2.v).add v.v) T1_1 T2_10 T3_3 T4_2 v

private theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix9648 = some suffix9648 := by decide +kernel

private theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix9648 = some suffix9648 := by decide +kernel

private theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix9648 = some suffix9648 := by decide +kernel

private theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix9648 = some suffix9648 := by decide +kernel

private theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix9648 = some suffix9652 := by decide +kernel

private theorem ok_root_3_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.l T4_2.l T5_5.l suffix9653 = some suffix9734 := by decide +kernel

private theorem ok_root_3_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_10.l T3_3.l T4_2.l T5_5.r suffix9734 = some suffix9862 := by decide +kernel

private theorem ok_root_3_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.l T4_2.r T5_5.l suffix9862 = some suffix10015 := by decide +kernel

private theorem ok_root_3_2_5_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.l suffix10016 = some suffix10049 := by decide +kernel

private theorem ok_root_3_2_5_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.r suffix10049 = some suffix10074 := by decide +kernel

private theorem ok_root_3_2_5_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.l suffix10074 = some suffix10098 := by decide +kernel

private theorem ok_root_3_2_5_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.r suffix10098 = some suffix10105 := by decide +kernel

private theorem ok_root_3_2_5_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.l suffix10105 = some suffix10138 := by decide +kernel

private theorem ok_root_3_2_5_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.r suffix10138 = some suffix10171 := by decide +kernel

private theorem ok_root_3_2_5_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.l suffix10171 = some suffix10204 := by decide +kernel

private theorem ok_root_3_2_5_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.r suffix10204 = some suffix10233 := by decide +kernel

private theorem ok_root_3_2_5_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.l suffix10233 = some suffix10246 := by decide +kernel

private theorem ok_root_3_2_5_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.r suffix10246 = some suffix10253 := by decide +kernel

private theorem ok_root_3_2_5_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.l suffix10253 = some suffix10254 := by decide +kernel

private theorem ok_root_3_2_5_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.r suffix10254 = some suffix10255 := by decide +kernel

private theorem ok_root_3_2_5_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.l suffix10255 = some suffix10285 := by decide +kernel

private theorem ok_root_3_2_5_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.r suffix10285 = some suffix10314 := by decide +kernel

private theorem ok_root_3_2_5_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.l suffix10314 = some suffix10328 := by decide +kernel

private theorem ok_root_3_2_5_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.r suffix10328 = some suffix10341 := by decide +kernel

private theorem ok_root_3_2_5_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.l suffix10341 = some suffix10355 := by decide +kernel

private theorem ok_root_3_2_5_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.r suffix10355 = some suffix10356 := by decide +kernel

private theorem ok_root_3_2_5_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.l suffix10356 = some suffix10364 := by decide +kernel

private theorem ok_root_3_2_5_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.r suffix10364 = some suffix10365 := by decide +kernel

private theorem ok_root_3_2_5_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.l suffix10365 = some suffix10398 := by decide +kernel

private theorem ok_root_3_2_5_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.r suffix10398 = some suffix10420 := by decide +kernel

private theorem ok_root_3_2_5_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.l suffix10420 = some suffix10451 := by decide +kernel

private theorem ok_root_3_2_5_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.r suffix10451 = some suffix10471 := by decide +kernel

private theorem ok_root_3_2_5_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.l suffix10471 = some suffix10472 := by decide +kernel

private theorem ok_root_3_2_5_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.r suffix10472 = some suffix10473 := by decide +kernel

private theorem ok_root_3_2_5_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.l suffix10473 = some suffix10474 := by decide +kernel

private theorem ok_root_3_2_5_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.r suffix10474 = some suffix10475 := by decide +kernel

private theorem ok_root_3_2_5_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.l suffix10475 = some suffix10476 := by decide +kernel

private theorem ok_root_3_2_5_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.r suffix10476 = some suffix10477 := by decide +kernel

private theorem ok_root_3_2_5_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.l suffix10477 = some suffix10478 := by decide +kernel

private theorem ok_root_3_2_5_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.r suffix10478 = some suffix10479 := by decide +kernel

private theorem ok_root_3_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_10.l T3_3.l T4_2.r T5_5.r suffix10015 = some suffix10479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_10.l T3_3.l T4_2.r T5_5.r suffix10016 = some suffix10479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10233)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10049)
            · exact ok_root_3_2_5_b3_b0
            · exact ok_root_3_2_5_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10098)
            · exact ok_root_3_2_5_b3_b2
            · exact ok_root_3_2_5_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10138)
            · exact ok_root_3_2_5_b3_b4
            · exact ok_root_3_2_5_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10204)
            · exact ok_root_3_2_5_b3_b6
            · exact ok_root_3_2_5_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
            · exact ok_root_3_2_5_b3_b8
            · exact ok_root_3_2_5_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10254)
            · exact ok_root_3_2_5_b3_b10
            · exact ok_root_3_2_5_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10285)
            · exact ok_root_3_2_5_b3_b12
            · exact ok_root_3_2_5_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
            · exact ok_root_3_2_5_b3_b14
            · exact ok_root_3_2_5_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10471)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
            · exact ok_root_3_2_5_b3_b16
            · exact ok_root_3_2_5_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10364)
            · exact ok_root_3_2_5_b3_b18
            · exact ok_root_3_2_5_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10398)
            · exact ok_root_3_2_5_b3_b20
            · exact ok_root_3_2_5_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10451)
            · exact ok_root_3_2_5_b3_b22
            · exact ok_root_3_2_5_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10472)
            · exact ok_root_3_2_5_b3_b24
            · exact ok_root_3_2_5_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10474)
            · exact ok_root_3_2_5_b3_b26
            · exact ok_root_3_2_5_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10476)
            · exact ok_root_3_2_5_b3_b28
            · exact ok_root_3_2_5_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10478)
            · exact ok_root_3_2_5_b3_b30
            · exact ok_root_3_2_5_b3_b31

private theorem ok_root_3_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.r T4_2.l T5_5.l suffix10479 = some suffix10515 := by decide +kernel

private theorem ok_root_3_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_10.l T3_3.r T4_2.l T5_5.r suffix10515 = some suffix10600 := by decide +kernel

private theorem ok_root_3_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_10.l T3_3.r T4_2.r T5_5.l suffix10600 = some suffix10697 := by decide +kernel

private theorem ok_root_3_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_10.l T3_3.r T4_2.r T5_5.r suffix10697 = some suffix10941 := by decide +kernel

private theorem ok_root_3_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_10.r T3_3.l T4_2.l T5_5.l suffix10941 = some suffix10942 := by decide +kernel

private theorem ok_root_3_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_10.r T3_3.l T4_2.l T5_5.r suffix10942 = some suffix10943 := by decide +kernel

private theorem ok_root_3_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_10.r T3_3.l T4_2.r T5_5.l suffix10943 = some suffix10944 := by decide +kernel

private theorem ok_root_3_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_10.r T3_3.l T4_2.r T5_5.r suffix10944 = some suffix10945 := by decide +kernel

private theorem ok_root_3_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_10.r T3_3.r T4_2.l T5_5.l suffix10945 = some suffix10946 := by decide +kernel

private theorem ok_root_3_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_10.r T3_3.r T4_2.l T5_5.r suffix10946 = some suffix10947 := by decide +kernel

private theorem ok_root_3_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_10.r T3_3.r T4_2.r T5_5.l suffix10947 = some suffix10948 := by decide +kernel

private theorem ok_root_3_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_10.r T3_3.r T4_2.r T5_5.r suffix10948 = some suffix10965 := by decide +kernel

private theorem ok_root_3_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_10.l T3_3.l T4_2.l T5_5.l suffix10965 = some suffix10966 := by decide +kernel

private theorem ok_root_3_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_10.l T3_3.l T4_2.l T5_5.r suffix10966 = some suffix10967 := by decide +kernel

private theorem ok_root_3_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_10.l T3_3.l T4_2.r T5_5.l suffix10967 = some suffix10968 := by decide +kernel

private theorem ok_root_3_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_10.l T3_3.l T4_2.r T5_5.r suffix10968 = some suffix10975 := by decide +kernel

private theorem ok_root_3_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_10.l T3_3.r T4_2.l T5_5.l suffix10975 = some suffix10976 := by decide +kernel

private theorem ok_root_3_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_10.l T3_3.r T4_2.l T5_5.r suffix10976 = some suffix10977 := by decide +kernel

private theorem ok_root_3_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_10.l T3_3.r T4_2.r T5_5.l suffix10977 = some suffix10982 := by decide +kernel

private theorem ok_root_3_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_10.l T3_3.r T4_2.r T5_5.r suffix10982 = some suffix10999 := by decide +kernel

private theorem ok_root_3_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_10.r T3_3.l T4_2.l T5_5.l suffix10999 = some suffix10999 := by decide +kernel

private theorem ok_root_3_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_10.r T3_3.l T4_2.l T5_5.r suffix10999 = some suffix10999 := by decide +kernel

private theorem ok_root_3_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_10.r T3_3.l T4_2.r T5_5.l suffix10999 = some suffix10999 := by decide +kernel

private theorem ok_root_3_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_10.r T3_3.l T4_2.r T5_5.r suffix10999 = some suffix11000 := by decide +kernel

private theorem ok_root_3_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_10.r T3_3.r T4_2.l T5_5.l suffix11000 = some suffix11000 := by decide +kernel

private theorem ok_root_3_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_10.r T3_3.r T4_2.l T5_5.r suffix11000 = some suffix11000 := by decide +kernel

private theorem ok_root_3_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_10.r T3_3.r T4_2.r T5_5.l suffix11000 = some suffix11001 := by decide +kernel

private theorem ok_root_3_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_10.r T3_3.r T4_2.r T5_5.r suffix11001 = some suffix11004 := by decide +kernel

private theorem ok_root_3_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_3.v).add T4_2.v).add T5_5.v) T1_1 T2_10 T3_3 T4_2 T5_5 suffix9652 = some suffix11004 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_3 T4_2 T5_5 suffix9653 = some suffix11004
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10965)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10941)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9734)
            · exact ok_root_3_2_5_b0
            · exact ok_root_3_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10015)
            · exact ok_root_3_2_5_b2
            · exact ok_root_3_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_3_2_5_b4
            · exact ok_root_3_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
            · exact ok_root_3_2_5_b6
            · exact ok_root_3_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10942)
            · exact ok_root_3_2_5_b8
            · exact ok_root_3_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10944)
            · exact ok_root_3_2_5_b10
            · exact ok_root_3_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10946)
            · exact ok_root_3_2_5_b12
            · exact ok_root_3_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10948)
            · exact ok_root_3_2_5_b14
            · exact ok_root_3_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10966)
            · exact ok_root_3_2_5_b16
            · exact ok_root_3_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10968)
            · exact ok_root_3_2_5_b18
            · exact ok_root_3_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10976)
            · exact ok_root_3_2_5_b20
            · exact ok_root_3_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10982)
            · exact ok_root_3_2_5_b22
            · exact ok_root_3_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
            · exact ok_root_3_2_5_b24
            · exact ok_root_3_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
            · exact ok_root_3_2_5_b26
            · exact ok_root_3_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11000)
            · exact ok_root_3_2_5_b28
            · exact ok_root_3_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11001)
            · exact ok_root_3_2_5_b30
            · exact ok_root_3_2_5_b31

private theorem ok_root_3_2_6 : run_root_3_2 T5_6 suffix11004 = some suffix11075 := by decide +kernel

private theorem ok_root_3_2_7 : run_root_3_2 T5_7 suffix11075 = some suffix11076 := by decide +kernel

private theorem ok_root_3_2_8 : run_root_3_2 T5_8 suffix11076 = some suffix11077 := by decide +kernel

private theorem ok_root_3_2_9 : run_root_3_2 T5_9 suffix11077 = some suffix11077 := by decide +kernel

private theorem ok_root_3_2_10 : run_root_3_2 T5_10 suffix11077 = some suffix11077 := by decide +kernel

private theorem ok_root_3_2_11 : run_root_3_2 T5_11 suffix11077 = some suffix11077 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix9648 = some suffix11077 := by
  have h12 : allH [] run_root_3_2 suffix11077 = some suffix11077 := rfl
  have h11 := prepend (f := run_root_3_2) ok_root_3_2_11 h12
  have h10 := prepend (f := run_root_3_2) ok_root_3_2_10 h11
  have h9 := prepend (f := run_root_3_2) ok_root_3_2_9 h10
  have h8 := prepend (f := run_root_3_2) ok_root_3_2_8 h9
  have h7 := prepend (f := run_root_3_2) ok_root_3_2_7 h8
  have h6 := prepend (f := run_root_3_2) ok_root_3_2_6 h7
  have h5 := prepend (f := run_root_3_2) ok_root_3_2_5 h6
  have h4 := prepend (f := run_root_3_2) ok_root_3_2_4 h5
  have h3 := prepend (f := run_root_3_2) ok_root_3_2_3 h4
  have h2 := prepend (f := run_root_3_2) ok_root_3_2_2 h3
  have h1 := prepend (f := run_root_3_2) ok_root_3_2_1 h2
  have h0 := prepend (f := run_root_3_2) ok_root_3_2_0 h1
  exact h0

private theorem ok_root_3_3 : run_root_3 T4_3 suffix11077 = some suffix11141 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix11141 = some suffix11161 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix11161 = some suffix11188 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix11188 = some suffix11191 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix11191 = some suffix11191 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix11191 = some suffix11193 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix11193 = some suffix11195 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix11195 = some suffix11195 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix11195 = some suffix11195 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix9643 = some suffix11195 := by
  have h12 : allH [] run_root_3 suffix11195 = some suffix11195 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix11195 = some suffix11338 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix11338 = some suffix11357 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix11357 = some suffix11373 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix11373 = some suffix11405 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix11405 = some suffix11431 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix11431 = some suffix11438 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix11438 = some suffix11445 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11445 = some suffix11447 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_10.v) T1_1 T2_10 L3 L4 L5 suffix0 = some suffix11447 := by
  have h12 : allH [] run_root suffix11447 = some suffix11447 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_10 L3 L4 L5 hs_1_10 = true := by
  rw [Replay01_10.original]
  exact Replay01_10.checked
#print axioms sub2_1_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
