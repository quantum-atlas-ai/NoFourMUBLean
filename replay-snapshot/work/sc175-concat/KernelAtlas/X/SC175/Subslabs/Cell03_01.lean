import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_1.v).add v.v) T1_3 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_1.v).add v.v) T1_3 T2_1 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix19 = some suffix20 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix20 = some suffix45 := by decide +kernel

private noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_1.v).add T4_6.v).add v.v) T1_3 T2_1 T3_1 T4_6 v

private theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix45 = some suffix45 := by decide +kernel

private theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix45 = some suffix45 := by decide +kernel

private theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix45 = some suffix45 := by decide +kernel

private theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix45 = some suffix45 := by decide +kernel

private theorem ok_root_1_6_4 : run_root_1_6 T5_4 suffix45 = some suffix89 := by decide +kernel

private theorem ok_root_1_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.l T4_6.l T5_5.l suffix90 = some suffix203 := by decide +kernel

private theorem ok_root_1_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.l T4_6.l T5_5.r suffix203 = some suffix215 := by decide +kernel

private theorem ok_root_1_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.l T4_6.r T5_5.l suffix215 = some suffix300 := by decide +kernel

private theorem ok_root_1_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.l T4_6.r T5_5.r suffix300 = some suffix307 := by decide +kernel

private theorem ok_root_1_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.r T4_6.l T5_5.l suffix307 = some suffix552 := by decide +kernel

private theorem ok_root_1_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.r T4_6.l T5_5.r suffix552 = some suffix597 := by decide +kernel

private theorem ok_root_1_6_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.l suffix598 = some suffix627 := by decide +kernel

private theorem ok_root_1_6_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.r suffix627 = some suffix656 := by decide +kernel

private theorem ok_root_1_6_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.l suffix656 = some suffix657 := by decide +kernel

private theorem ok_root_1_6_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.r suffix657 = some suffix676 := by decide +kernel

private theorem ok_root_1_6_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.l suffix676 = some suffix677 := by decide +kernel

private theorem ok_root_1_6_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.r suffix677 = some suffix692 := by decide +kernel

private theorem ok_root_1_6_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_1_6_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.r suffix693 = some suffix703 := by decide +kernel

private theorem ok_root_1_6_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.l suffix703 = some suffix704 := by decide +kernel

private theorem ok_root_1_6_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.r suffix704 = some suffix705 := by decide +kernel

private theorem ok_root_1_6_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.l suffix705 = some suffix706 := by decide +kernel

private theorem ok_root_1_6_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.r suffix706 = some suffix707 := by decide +kernel

private theorem ok_root_1_6_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.l suffix707 = some suffix708 := by decide +kernel

private theorem ok_root_1_6_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.r suffix708 = some suffix709 := by decide +kernel

private theorem ok_root_1_6_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.l suffix709 = some suffix709 := by decide +kernel

private theorem ok_root_1_6_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.r suffix709 = some suffix710 := by decide +kernel

private theorem ok_root_1_6_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.l suffix710 = some suffix743 := by decide +kernel

private theorem ok_root_1_6_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.r suffix743 = some suffix776 := by decide +kernel

private theorem ok_root_1_6_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.l suffix776 = some suffix777 := by decide +kernel

private theorem ok_root_1_6_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.r suffix777 = some suffix810 := by decide +kernel

private theorem ok_root_1_6_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.l suffix810 = some suffix811 := by decide +kernel

private theorem ok_root_1_6_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.r suffix811 = some suffix844 := by decide +kernel

private theorem ok_root_1_6_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.l suffix844 = some suffix845 := by decide +kernel

private theorem ok_root_1_6_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.r suffix845 = some suffix878 := by decide +kernel

private theorem ok_root_1_6_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.l suffix878 = some suffix879 := by decide +kernel

private theorem ok_root_1_6_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.r suffix879 = some suffix880 := by decide +kernel

private theorem ok_root_1_6_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.l suffix880 = some suffix881 := by decide +kernel

private theorem ok_root_1_6_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.r suffix881 = some suffix882 := by decide +kernel

private theorem ok_root_1_6_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.l suffix882 = some suffix883 := by decide +kernel

private theorem ok_root_1_6_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.r suffix883 = some suffix898 := by decide +kernel

private theorem ok_root_1_6_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.l suffix898 = some suffix899 := by decide +kernel

private theorem ok_root_1_6_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.r suffix899 = some suffix900 := by decide +kernel

private theorem ok_root_1_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.l suffix597 = some suffix900 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.l suffix598 = some suffix900
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix703)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_1_6_5_b6_b0
            · exact ok_root_1_6_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix657)
            · exact ok_root_1_6_5_b6_b2
            · exact ok_root_1_6_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_1_6_5_b6_b4
            · exact ok_root_1_6_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_1_6_5_b6_b6
            · exact ok_root_1_6_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix704)
            · exact ok_root_1_6_5_b6_b8
            · exact ok_root_1_6_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_1_6_5_b6_b10
            · exact ok_root_1_6_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
            · exact ok_root_1_6_5_b6_b12
            · exact ok_root_1_6_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_1_6_5_b6_b14
            · exact ok_root_1_6_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
            · exact ok_root_1_6_5_b6_b16
            · exact ok_root_1_6_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_1_6_5_b6_b18
            · exact ok_root_1_6_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
            · exact ok_root_1_6_5_b6_b20
            · exact ok_root_1_6_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_1_6_5_b6_b22
            · exact ok_root_1_6_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
            · exact ok_root_1_6_5_b6_b24
            · exact ok_root_1_6_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_1_6_5_b6_b26
            · exact ok_root_1_6_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix883)
            · exact ok_root_1_6_5_b6_b28
            · exact ok_root_1_6_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
            · exact ok_root_1_6_5_b6_b30
            · exact ok_root_1_6_5_b6_b31

private theorem ok_root_1_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.r suffix900 = some suffix1045 := by decide +kernel

private theorem ok_root_1_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.l T4_6.l T5_5.l suffix1045 = some suffix1046 := by decide +kernel

private theorem ok_root_1_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.l T4_6.l T5_5.r suffix1046 = some suffix1046 := by decide +kernel

private theorem ok_root_1_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.l T4_6.r T5_5.l suffix1046 = some suffix1047 := by decide +kernel

private theorem ok_root_1_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.l T4_6.r T5_5.r suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_1_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.r T4_6.l T5_5.l suffix1048 = some suffix1049 := by decide +kernel

private theorem ok_root_1_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.r T4_6.l T5_5.r suffix1049 = some suffix1050 := by decide +kernel

private theorem ok_root_1_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.r T4_6.r T5_5.l suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_1_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.r T4_6.r T5_5.r suffix1051 = some suffix1056 := by decide +kernel

private theorem ok_root_1_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.l T4_6.l T5_5.l suffix1056 = some suffix1121 := by decide +kernel

private theorem ok_root_1_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.l T4_6.l T5_5.r suffix1121 = some suffix1128 := by decide +kernel

private theorem ok_root_1_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.l T4_6.r T5_5.l suffix1128 = some suffix1162 := by decide +kernel

private theorem ok_root_1_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.l T4_6.r T5_5.r suffix1162 = some suffix1171 := by decide +kernel

private theorem ok_root_1_6_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix1172 = some suffix1192 := by decide +kernel

private theorem ok_root_1_6_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix1192 = some suffix1217 := by decide +kernel

private theorem ok_root_1_6_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix1217 = some suffix1248 := by decide +kernel

private theorem ok_root_1_6_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix1248 = some suffix1281 := by decide +kernel

private theorem ok_root_1_6_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix1281 = some suffix1282 := by decide +kernel

private theorem ok_root_1_6_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix1282 = some suffix1306 := by decide +kernel

private theorem ok_root_1_6_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix1306 = some suffix1307 := by decide +kernel

private theorem ok_root_1_6_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix1307 = some suffix1340 := by decide +kernel

private theorem ok_root_1_6_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix1340 = some suffix1340 := by decide +kernel

private theorem ok_root_1_6_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix1340 = some suffix1341 := by decide +kernel

private theorem ok_root_1_6_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix1341 = some suffix1342 := by decide +kernel

private theorem ok_root_1_6_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix1342 = some suffix1358 := by decide +kernel

private theorem ok_root_1_6_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.l.l T5_5.l.l suffix1358 = some suffix1358 := by decide +kernel

private theorem ok_root_1_6_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.l.l T5_5.l.r suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_1_6_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.l.r T5_5.l.l suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_1_6_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.l.r T5_5.l.r suffix1360 = some suffix1361 := by decide +kernel

private theorem ok_root_1_6_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix1361 = some suffix1366 := by decide +kernel

private theorem ok_root_1_6_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix1366 = some suffix1382 := by decide +kernel

private theorem ok_root_1_6_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix1382 = some suffix1393 := by decide +kernel

private theorem ok_root_1_6_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix1393 = some suffix1423 := by decide +kernel

private theorem ok_root_1_6_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix1423 = some suffix1424 := by decide +kernel

private theorem ok_root_1_6_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix1424 = some suffix1425 := by decide +kernel

private theorem ok_root_1_6_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix1425 = some suffix1426 := by decide +kernel

private theorem ok_root_1_6_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix1426 = some suffix1458 := by decide +kernel

private theorem ok_root_1_6_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix1458 = some suffix1458 := by decide +kernel

private theorem ok_root_1_6_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix1458 = some suffix1459 := by decide +kernel

private theorem ok_root_1_6_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix1459 = some suffix1459 := by decide +kernel

private theorem ok_root_1_6_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix1459 = some suffix1465 := by decide +kernel

private theorem ok_root_1_6_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.l.l T5_5.l.l suffix1465 = some suffix1465 := by decide +kernel

private theorem ok_root_1_6_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.l.l T5_5.l.r suffix1465 = some suffix1466 := by decide +kernel

private theorem ok_root_1_6_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.l.r T5_5.l.l suffix1466 = some suffix1467 := by decide +kernel

private theorem ok_root_1_6_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.l.r T5_5.l.r suffix1467 = some suffix1468 := by decide +kernel

private theorem ok_root_1_6_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.r T4_6.l T5_5.l suffix1171 = some suffix1468 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_1.l T3_1.r T4_6.l T5_5.l suffix1172 = some suffix1468
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
            · exact ok_root_1_6_5_b20_b0
            · exact ok_root_1_6_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
            · exact ok_root_1_6_5_b20_b2
            · exact ok_root_1_6_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1282)
            · exact ok_root_1_6_5_b20_b4
            · exact ok_root_1_6_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
            · exact ok_root_1_6_5_b20_b6
            · exact ok_root_1_6_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
            · exact ok_root_1_6_5_b20_b8
            · exact ok_root_1_6_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_1_6_5_b20_b10
            · exact ok_root_1_6_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
            · exact ok_root_1_6_5_b20_b12
            · exact ok_root_1_6_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_1_6_5_b20_b14
            · exact ok_root_1_6_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_1_6_5_b20_b16
            · exact ok_root_1_6_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_1_6_5_b20_b18
            · exact ok_root_1_6_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_1_6_5_b20_b20
            · exact ok_root_1_6_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_1_6_5_b20_b22
            · exact ok_root_1_6_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_1_6_5_b20_b24
            · exact ok_root_1_6_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
            · exact ok_root_1_6_5_b20_b26
            · exact ok_root_1_6_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
            · exact ok_root_1_6_5_b20_b28
            · exact ok_root_1_6_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
            · exact ok_root_1_6_5_b20_b30
            · exact ok_root_1_6_5_b20_b31

private theorem ok_root_1_6_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.r T4_6.l T5_5.r suffix1468 = some suffix1626 := by decide +kernel

private theorem ok_root_1_6_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.r T4_6.r T5_5.l suffix1626 = some suffix1868 := by decide +kernel

private theorem ok_root_1_6_5_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.r.l suffix1869 = some suffix1902 := by decide +kernel

private theorem ok_root_1_6_5_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.r.r suffix1902 = some suffix1903 := by decide +kernel

private theorem ok_root_1_6_5_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.r.l suffix1903 = some suffix1928 := by decide +kernel

private theorem ok_root_1_6_5_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.r.r suffix1928 = some suffix1929 := by decide +kernel

private theorem ok_root_1_6_5_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.r.l suffix1929 = some suffix1962 := by decide +kernel

private theorem ok_root_1_6_5_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.r.r suffix1962 = some suffix1963 := by decide +kernel

private theorem ok_root_1_6_5_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.r.l suffix1963 = some suffix1996 := by decide +kernel

private theorem ok_root_1_6_5_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.r.r suffix1996 = some suffix1997 := by decide +kernel

private theorem ok_root_1_6_5_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.r.l suffix1997 = some suffix2021 := by decide +kernel

private theorem ok_root_1_6_5_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.r.r suffix2021 = some suffix2022 := by decide +kernel

private theorem ok_root_1_6_5_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.r.l suffix2022 = some suffix2023 := by decide +kernel

private theorem ok_root_1_6_5_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.r.r suffix2023 = some suffix2024 := by decide +kernel

private theorem ok_root_1_6_5_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.r.l suffix2024 = some suffix2053 := by decide +kernel

private theorem ok_root_1_6_5_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.r.r suffix2053 = some suffix2058 := by decide +kernel

private theorem ok_root_1_6_5_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.r.l suffix2058 = some suffix2059 := by decide +kernel

private theorem ok_root_1_6_5_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.r.r suffix2059 = some suffix2060 := by decide +kernel

private theorem ok_root_1_6_5_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.r.l suffix2060 = some suffix2088 := by decide +kernel

private theorem ok_root_1_6_5_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.r.r suffix2088 = some suffix2089 := by decide +kernel

private theorem ok_root_1_6_5_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.r.l suffix2089 = some suffix2090 := by decide +kernel

private theorem ok_root_1_6_5_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.r.r suffix2090 = some suffix2091 := by decide +kernel

private theorem ok_root_1_6_5_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.r.l suffix2091 = some suffix2124 := by decide +kernel

private theorem ok_root_1_6_5_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.r.r suffix2124 = some suffix2125 := by decide +kernel

private theorem ok_root_1_6_5_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.r.l suffix2125 = some suffix2126 := by decide +kernel

private theorem ok_root_1_6_5_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.r.r suffix2126 = some suffix2127 := by decide +kernel

private theorem ok_root_1_6_5_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.r.l suffix2127 = some suffix2128 := by decide +kernel

private theorem ok_root_1_6_5_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.r.r suffix2128 = some suffix2129 := by decide +kernel

private theorem ok_root_1_6_5_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.r.l suffix2129 = some suffix2130 := by decide +kernel

private theorem ok_root_1_6_5_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.r.r suffix2130 = some suffix2131 := by decide +kernel

private theorem ok_root_1_6_5_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.r.l suffix2131 = some suffix2132 := by decide +kernel

private theorem ok_root_1_6_5_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.r.r suffix2132 = some suffix2133 := by decide +kernel

private theorem ok_root_1_6_5_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.l.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.r.l suffix2133 = some suffix2134 := by decide +kernel

private theorem ok_root_1_6_5_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.r.r.v) T1_3.r.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.r.r suffix2134 = some suffix2135 := by decide +kernel

private theorem ok_root_1_6_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.r T4_6.r T5_5.r suffix1868 = some suffix2135 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_1.l T3_1.r T4_6.r T5_5.r suffix1869 = some suffix2135
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_1_6_5_b23_b0
            · exact ok_root_1_6_5_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_1_6_5_b23_b2
            · exact ok_root_1_6_5_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
            · exact ok_root_1_6_5_b23_b4
            · exact ok_root_1_6_5_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
            · exact ok_root_1_6_5_b23_b6
            · exact ok_root_1_6_5_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_1_6_5_b23_b8
            · exact ok_root_1_6_5_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
            · exact ok_root_1_6_5_b23_b10
            · exact ok_root_1_6_5_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2053)
            · exact ok_root_1_6_5_b23_b12
            · exact ok_root_1_6_5_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
            · exact ok_root_1_6_5_b23_b14
            · exact ok_root_1_6_5_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
            · exact ok_root_1_6_5_b23_b16
            · exact ok_root_1_6_5_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_1_6_5_b23_b18
            · exact ok_root_1_6_5_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2124)
            · exact ok_root_1_6_5_b23_b20
            · exact ok_root_1_6_5_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_1_6_5_b23_b22
            · exact ok_root_1_6_5_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
            · exact ok_root_1_6_5_b23_b24
            · exact ok_root_1_6_5_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2130)
            · exact ok_root_1_6_5_b23_b26
            · exact ok_root_1_6_5_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_1_6_5_b23_b28
            · exact ok_root_1_6_5_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2134)
            · exact ok_root_1_6_5_b23_b30
            · exact ok_root_1_6_5_b23_b31

private theorem ok_root_1_6_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_1.l T4_6.l T5_5.l suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_1_6_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_1.l T4_6.l T5_5.r suffix2135 = some suffix2136 := by decide +kernel

private theorem ok_root_1_6_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_1.l T4_6.r T5_5.l suffix2136 = some suffix2137 := by decide +kernel

private theorem ok_root_1_6_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_1.l T4_6.r T5_5.r suffix2137 = some suffix2138 := by decide +kernel

private theorem ok_root_1_6_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_1.r T4_6.l T5_5.l suffix2138 = some suffix2139 := by decide +kernel

private theorem ok_root_1_6_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_1.r T4_6.l T5_5.r suffix2139 = some suffix2140 := by decide +kernel

private theorem ok_root_1_6_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_1.r T4_6.r T5_5.l suffix2140 = some suffix2147 := by decide +kernel

private theorem ok_root_1_6_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_1.r T4_6.r T5_5.r suffix2147 = some suffix2163 := by decide +kernel

private theorem ok_root_1_6_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_3 T2_1 T3_1 T4_6 T5_5 suffix89 = some suffix2163 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_1 T3_1 T4_6 T5_5 suffix90 = some suffix2163
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1045)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix203)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix300)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1121)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1162)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2147)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

private theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix2163 = some suffix2171 := by decide +kernel

private theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix2171 = some suffix2171 := by decide +kernel

private theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix2171 = some suffix2171 := by decide +kernel

private theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix2171 = some suffix2171 := by decide +kernel

private theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix2171 = some suffix2171 := by decide +kernel

private theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix2171 = some suffix2171 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix45 = some suffix2171 := by
  have h12 : allH [] run_root_1_6 suffix2171 = some suffix2171 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

private theorem ok_root_1_7 : run_root_1 T4_7 suffix2171 = some suffix2245 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix2245 = some suffix2262 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix2262 = some suffix2267 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix2267 = some suffix2269 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix2269 = some suffix2269 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix2269 := by
  have h12 : allH [] run_root_1 suffix2269 = some suffix2269 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix2269 = some suffix2424 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2424 = some suffix2451 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2451 = some suffix2473 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix2473 = some suffix2478 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix2478 = some suffix2496 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_7.v).add v.v) T1_3 T2_1 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix2496 = some suffix2496 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix2496 = some suffix2504 := by decide +kernel

private noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_7.v).add T4_4.v).add v.v) T1_3 T2_1 T3_7 T4_4 v

private theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix2504 = some suffix2504 := by decide +kernel

private theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix2504 = some suffix2504 := by decide +kernel

private theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix2504 = some suffix2504 := by decide +kernel

private theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix2504 = some suffix2504 := by decide +kernel

private theorem ok_root_7_4_4 : run_root_7_4 T5_4 suffix2504 = some suffix2578 := by decide +kernel

private theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.l T4_4.l T5_5.l suffix2579 = some suffix2580 := by decide +kernel

private theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.l T4_4.l T5_5.r suffix2580 = some suffix2581 := by decide +kernel

private theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.l T4_4.r T5_5.l suffix2581 = some suffix2582 := by decide +kernel

private theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.l T4_4.r T5_5.r suffix2582 = some suffix2583 := by decide +kernel

private theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.r T4_4.l T5_5.l suffix2583 = some suffix2584 := by decide +kernel

private theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.r T4_4.l T5_5.r suffix2584 = some suffix2585 := by decide +kernel

private theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.r T4_4.r T5_5.l suffix2585 = some suffix2586 := by decide +kernel

private theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.r T4_4.r T5_5.r suffix2586 = some suffix2587 := by decide +kernel

private theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.l T4_4.l T5_5.l suffix2587 = some suffix2672 := by decide +kernel

private theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.l T4_4.l T5_5.r suffix2672 = some suffix2709 := by decide +kernel

private theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.l T4_4.r T5_5.l suffix2709 = some suffix2850 := by decide +kernel

private theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.l T4_4.r T5_5.r suffix2850 = some suffix2921 := by decide +kernel

private theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.r T4_4.l T5_5.l suffix2921 = some suffix3021 := by decide +kernel

private theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.r T4_4.l T5_5.r suffix3021 = some suffix3068 := by decide +kernel

private theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.r T4_4.r T5_5.l suffix3068 = some suffix3273 := by decide +kernel

private theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.r T4_4.r T5_5.r suffix3273 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.l T4_4.l T5_5.l suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.l T4_4.l T5_5.r suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.l T4_4.r T5_5.l suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.l T4_4.r T5_5.r suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.r T4_4.l T5_5.l suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.r T4_4.l T5_5.r suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.r T4_4.r T5_5.l suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.r T4_4.r T5_5.r suffix3400 = some suffix3400 := by decide +kernel

private theorem ok_root_7_4_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.l T4_4.l T5_5.l suffix3400 = some suffix3401 := by decide +kernel

private theorem ok_root_7_4_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.l T4_4.l T5_5.r suffix3401 = some suffix3402 := by decide +kernel

private theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.l T4_4.r T5_5.l suffix3402 = some suffix3403 := by decide +kernel

private theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.l T4_4.r T5_5.r suffix3403 = some suffix3407 := by decide +kernel

private theorem ok_root_7_4_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.r T4_4.l T5_5.l suffix3407 = some suffix3407 := by decide +kernel

private theorem ok_root_7_4_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.r T4_4.l T5_5.r suffix3407 = some suffix3408 := by decide +kernel

private theorem ok_root_7_4_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.r T4_4.r T5_5.l suffix3408 = some suffix3411 := by decide +kernel

private theorem ok_root_7_4_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.r T4_4.r T5_5.r suffix3411 = some suffix3418 := by decide +kernel

private theorem ok_root_7_4_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_7.v).add T4_4.v).add T5_5.v) T1_3 T2_1 T3_7 T4_4 T5_5 suffix2578 = some suffix3418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_1 T3_7 T4_4 T5_5 suffix2579 = some suffix3418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
            · exact ok_root_7_4_5_b0
            · exact ok_root_7_4_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_7_4_5_b2
            · exact ok_root_7_4_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_7_4_5_b4
            · exact ok_root_7_4_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
            · exact ok_root_7_4_5_b6
            · exact ok_root_7_4_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
            · exact ok_root_7_4_5_b8
            · exact ok_root_7_4_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
            · exact ok_root_7_4_5_b10
            · exact ok_root_7_4_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
            · exact ok_root_7_4_5_b12
            · exact ok_root_7_4_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_7_4_5_b14
            · exact ok_root_7_4_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b16
            · exact ok_root_7_4_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b18
            · exact ok_root_7_4_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b20
            · exact ok_root_7_4_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b22
            · exact ok_root_7_4_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
            · exact ok_root_7_4_5_b24
            · exact ok_root_7_4_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
            · exact ok_root_7_4_5_b26
            · exact ok_root_7_4_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_7_4_5_b28
            · exact ok_root_7_4_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3411)
            · exact ok_root_7_4_5_b30
            · exact ok_root_7_4_5_b31

private theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix3418 = some suffix3427 := by decide +kernel

private theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix3427 = some suffix3428 := by decide +kernel

private theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix3428 = some suffix3428 := by decide +kernel

private theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix3428 = some suffix3428 := by decide +kernel

private theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix3428 = some suffix3428 := by decide +kernel

private theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix3428 = some suffix3428 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix2504 = some suffix3428 := by
  have h12 : allH [] run_root_7_4 suffix3428 = some suffix3428 := rfl
  have h11 := prepend (f := run_root_7_4) ok_root_7_4_11 h12
  have h10 := prepend (f := run_root_7_4) ok_root_7_4_10 h11
  have h9 := prepend (f := run_root_7_4) ok_root_7_4_9 h10
  have h8 := prepend (f := run_root_7_4) ok_root_7_4_8 h9
  have h7 := prepend (f := run_root_7_4) ok_root_7_4_7 h8
  have h6 := prepend (f := run_root_7_4) ok_root_7_4_6 h7
  have h5 := prepend (f := run_root_7_4) ok_root_7_4_5 h6
  have h4 := prepend (f := run_root_7_4) ok_root_7_4_4 h5
  have h3 := prepend (f := run_root_7_4) ok_root_7_4_3 h4
  have h2 := prepend (f := run_root_7_4) ok_root_7_4_2 h3
  have h1 := prepend (f := run_root_7_4) ok_root_7_4_1 h2
  have h0 := prepend (f := run_root_7_4) ok_root_7_4_0 h1
  exact h0

private theorem ok_root_7_5 : run_root_7 T4_5 suffix3428 = some suffix3456 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix3456 = some suffix3456 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix3456 = some suffix3456 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix3456 = some suffix3456 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3456 = some suffix3458 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3458 = some suffix3460 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix3460 = some suffix3460 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix2496 = some suffix3460 := by
  have h12 : allH [] run_root_7 suffix3460 = some suffix3460 := rfl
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

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add v.v) T1_3 T2_1 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix3460 = some suffix3462 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix3462 = some suffix3463 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix3463 = some suffix3463 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix3463 = some suffix3464 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix3464 = some suffix3481 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3481 = some suffix3486 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix3486 = some suffix3486 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix3486 = some suffix3486 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix3486 = some suffix3486 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3486 = some suffix3495 := by decide +kernel

private noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add T4_10.v).add v.v) T1_3 T2_1 T3_8 T4_10 v

private theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_8_10_2 : run_root_8_10 T5_2 suffix3495 = some suffix3526 := by decide +kernel

private theorem ok_root_8_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_10.l T5_3.l suffix3527 = some suffix3528 := by decide +kernel

private theorem ok_root_8_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_10.l T5_3.r suffix3528 = some suffix3528 := by decide +kernel

private theorem ok_root_8_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.l T4_10.r T5_3.l suffix3528 = some suffix3528 := by decide +kernel

private theorem ok_root_8_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.l T4_10.r T5_3.r suffix3528 = some suffix3528 := by decide +kernel

private theorem ok_root_8_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_10.l T5_3.l suffix3528 = some suffix3538 := by decide +kernel

private theorem ok_root_8_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_10.l T5_3.r suffix3538 = some suffix3539 := by decide +kernel

private theorem ok_root_8_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_8.r T4_10.r T5_3.l suffix3539 = some suffix3552 := by decide +kernel

private theorem ok_root_8_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_8.r T4_10.r T5_3.r suffix3552 = some suffix3553 := by decide +kernel

private theorem ok_root_8_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_10.l T5_3.l suffix3553 = some suffix3554 := by decide +kernel

private theorem ok_root_8_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_10.l T5_3.r suffix3554 = some suffix3554 := by decide +kernel

private theorem ok_root_8_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.l T4_10.r T5_3.l suffix3554 = some suffix3555 := by decide +kernel

private theorem ok_root_8_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.l T4_10.r T5_3.r suffix3555 = some suffix3555 := by decide +kernel

private theorem ok_root_8_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_10.l T5_3.l suffix3555 = some suffix3703 := by decide +kernel

private theorem ok_root_8_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_10.l T5_3.r suffix3703 = some suffix3742 := by decide +kernel

private theorem ok_root_8_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_8.r T4_10.r T5_3.l suffix3742 = some suffix3884 := by decide +kernel

private theorem ok_root_8_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_8.r T4_10.r T5_3.r suffix3884 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_10.l T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_10.l T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.l T4_10.r T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.l T4_10.r T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_10.l T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_10.l T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_8.r T4_10.r T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_8.r T4_10.r T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_10.l T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_10.l T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.l T4_10.r T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.l T4_10.r T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_10.l T5_3.l suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_10.l T5_3.r suffix3922 = some suffix3922 := by decide +kernel

private theorem ok_root_8_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_8.r T4_10.r T5_3.l suffix3922 = some suffix3923 := by decide +kernel

private theorem ok_root_8_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_8.r T4_10.r T5_3.r suffix3923 = some suffix3923 := by decide +kernel

private theorem ok_root_8_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add T4_10.v).add T5_3.v) T1_3 T2_1 T3_8 T4_10 T5_3 suffix3526 = some suffix3923 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_1 T3_8 T4_10 T5_3 suffix3527 = some suffix3923
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_8_10_3_b0
            · exact ok_root_8_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_8_10_3_b2
            · exact ok_root_8_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
            · exact ok_root_8_10_3_b4
            · exact ok_root_8_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
            · exact ok_root_8_10_3_b6
            · exact ok_root_8_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
            · exact ok_root_8_10_3_b8
            · exact ok_root_8_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
            · exact ok_root_8_10_3_b10
            · exact ok_root_8_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_8_10_3_b12
            · exact ok_root_8_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
            · exact ok_root_8_10_3_b14
            · exact ok_root_8_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b16
            · exact ok_root_8_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b18
            · exact ok_root_8_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b20
            · exact ok_root_8_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b22
            · exact ok_root_8_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b24
            · exact ok_root_8_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b26
            · exact ok_root_8_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_8_10_3_b28
            · exact ok_root_8_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3923)
            · exact ok_root_8_10_3_b30
            · exact ok_root_8_10_3_b31

private theorem ok_root_8_10_4 : run_root_8_10 T5_4 suffix3923 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_5 : run_root_8_10 T5_5 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_6 : run_root_8_10 T5_6 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_7 : run_root_8_10 T5_7 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_8 : run_root_8_10 T5_8 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_9 : run_root_8_10 T5_9 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_10 : run_root_8_10 T5_10 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10_11 : run_root_8_10 T5_11 suffix3924 = some suffix3924 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3495 = some suffix3924 := by
  have h12 : allH [] run_root_8_10 suffix3924 = some suffix3924 := rfl
  have h11 := prepend (f := run_root_8_10) ok_root_8_10_11 h12
  have h10 := prepend (f := run_root_8_10) ok_root_8_10_10 h11
  have h9 := prepend (f := run_root_8_10) ok_root_8_10_9 h10
  have h8 := prepend (f := run_root_8_10) ok_root_8_10_8 h9
  have h7 := prepend (f := run_root_8_10) ok_root_8_10_7 h8
  have h6 := prepend (f := run_root_8_10) ok_root_8_10_6 h7
  have h5 := prepend (f := run_root_8_10) ok_root_8_10_5 h6
  have h4 := prepend (f := run_root_8_10) ok_root_8_10_4 h5
  have h3 := prepend (f := run_root_8_10) ok_root_8_10_3 h4
  have h2 := prepend (f := run_root_8_10) ok_root_8_10_2 h3
  have h1 := prepend (f := run_root_8_10) ok_root_8_10_1 h2
  have h0 := prepend (f := run_root_8_10) ok_root_8_10_0 h1
  exact h0

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3924 = some suffix3931 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3460 = some suffix3931 := by
  have h12 : allH [] run_root_8 suffix3931 = some suffix3931 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_9.v).add v.v) T1_3 T2_1 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3931 = some suffix3942 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3942 = some suffix3948 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3948 = some suffix3949 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3949 = some suffix3949 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix3949 = some suffix3951 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix3951 = some suffix3951 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix3951 = some suffix3951 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix3951 = some suffix3951 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix3951 = some suffix3951 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix3951 = some suffix3959 := by decide +kernel

private noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_9.v).add T4_10.v).add v.v) T1_3 T2_1 T3_9 T4_10 v

private theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix3959 = some suffix3959 := by decide +kernel

private theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix3959 = some suffix3959 := by decide +kernel

private theorem ok_root_9_10_2 : run_root_9_10 T5_2 suffix3959 = some suffix3990 := by decide +kernel

private theorem ok_root_9_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.l T4_10.l T5_3.l suffix3991 = some suffix4008 := by decide +kernel

private theorem ok_root_9_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.l T4_10.l T5_3.r suffix4008 = some suffix4011 := by decide +kernel

private theorem ok_root_9_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.l T4_10.r T5_3.l suffix4011 = some suffix4057 := by decide +kernel

private theorem ok_root_9_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.l T4_10.r T5_3.r suffix4057 = some suffix4064 := by decide +kernel

private theorem ok_root_9_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.r T4_10.l T5_3.l suffix4064 = some suffix4067 := by decide +kernel

private theorem ok_root_9_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.r T4_10.l T5_3.r suffix4067 = some suffix4068 := by decide +kernel

private theorem ok_root_9_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.l T3_9.r T4_10.r T5_3.l suffix4068 = some suffix4069 := by decide +kernel

private theorem ok_root_9_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.l T3_9.r T4_10.r T5_3.r suffix4069 = some suffix4070 := by decide +kernel

private theorem ok_root_9_10_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix4071 = some suffix4072 := by decide +kernel

private theorem ok_root_9_10_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix4072 = some suffix4073 := by decide +kernel

private theorem ok_root_9_10_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix4073 = some suffix4106 := by decide +kernel

private theorem ok_root_9_10_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix4106 = some suffix4139 := by decide +kernel

private theorem ok_root_9_10_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_9_10_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix4140 = some suffix4141 := by decide +kernel

private theorem ok_root_9_10_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix4141 = some suffix4172 := by decide +kernel

private theorem ok_root_9_10_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix4172 = some suffix4205 := by decide +kernel

private theorem ok_root_9_10_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix4205 = some suffix4206 := by decide +kernel

private theorem ok_root_9_10_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix4206 = some suffix4207 := by decide +kernel

private theorem ok_root_9_10_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix4207 = some suffix4240 := by decide +kernel

private theorem ok_root_9_10_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix4240 = some suffix4273 := by decide +kernel

private theorem ok_root_9_10_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix4273 = some suffix4274 := by decide +kernel

private theorem ok_root_9_10_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix4274 = some suffix4275 := by decide +kernel

private theorem ok_root_9_10_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix4275 = some suffix4306 := by decide +kernel

private theorem ok_root_9_10_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix4306 = some suffix4339 := by decide +kernel

private theorem ok_root_9_10_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.l suffix4339 = some suffix4339 := by decide +kernel

private theorem ok_root_9_10_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.l T5_3.l.r suffix4339 = some suffix4340 := by decide +kernel

private theorem ok_root_9_10_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.l suffix4340 = some suffix4341 := by decide +kernel

private theorem ok_root_9_10_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.l.r T5_3.l.r suffix4341 = some suffix4342 := by decide +kernel

private theorem ok_root_9_10_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.l suffix4342 = some suffix4342 := by decide +kernel

private theorem ok_root_9_10_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.l T5_3.l.r suffix4342 = some suffix4342 := by decide +kernel

private theorem ok_root_9_10_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.l suffix4342 = some suffix4343 := by decide +kernel

private theorem ok_root_9_10_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.l.r T5_3.l.r suffix4343 = some suffix4344 := by decide +kernel

private theorem ok_root_9_10_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.l suffix4344 = some suffix4344 := by decide +kernel

private theorem ok_root_9_10_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.l.l T5_3.l.r suffix4344 = some suffix4345 := by decide +kernel

private theorem ok_root_9_10_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.l suffix4345 = some suffix4346 := by decide +kernel

private theorem ok_root_9_10_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.l.r T5_3.l.r suffix4346 = some suffix4347 := by decide +kernel

private theorem ok_root_9_10_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.l suffix4347 = some suffix4347 := by decide +kernel

private theorem ok_root_9_10_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.l.r suffix4347 = some suffix4348 := by decide +kernel

private theorem ok_root_9_10_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.l suffix4348 = some suffix4349 := by decide +kernel

private theorem ok_root_9_10_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.l.r suffix4349 = some suffix4350 := by decide +kernel

private theorem ok_root_9_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_9.l T4_10.l T5_3.l suffix4070 = some suffix4350 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_1.r T3_9.l T4_10.l T5_3.l suffix4071 = some suffix4350
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4339)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_9_10_3_b8_b0
            · exact ok_root_9_10_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4106)
            · exact ok_root_9_10_3_b8_b2
            · exact ok_root_9_10_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_9_10_3_b8_b4
            · exact ok_root_9_10_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4172)
            · exact ok_root_9_10_3_b8_b6
            · exact ok_root_9_10_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4206)
            · exact ok_root_9_10_3_b8_b8
            · exact ok_root_9_10_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
            · exact ok_root_9_10_3_b8_b10
            · exact ok_root_9_10_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4274)
            · exact ok_root_9_10_3_b8_b12
            · exact ok_root_9_10_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
            · exact ok_root_9_10_3_b8_b14
            · exact ok_root_9_10_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4339)
            · exact ok_root_9_10_3_b8_b16
            · exact ok_root_9_10_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
            · exact ok_root_9_10_3_b8_b18
            · exact ok_root_9_10_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
            · exact ok_root_9_10_3_b8_b20
            · exact ok_root_9_10_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
            · exact ok_root_9_10_3_b8_b22
            · exact ok_root_9_10_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
            · exact ok_root_9_10_3_b8_b24
            · exact ok_root_9_10_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_9_10_3_b8_b26
            · exact ok_root_9_10_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
            · exact ok_root_9_10_3_b8_b28
            · exact ok_root_9_10_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
            · exact ok_root_9_10_3_b8_b30
            · exact ok_root_9_10_3_b8_b31

private theorem ok_root_9_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_9.l T4_10.l T5_3.r suffix4350 = some suffix4511 := by decide +kernel

private theorem ok_root_9_10_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l suffix4512 = some suffix4545 := by decide +kernel

private theorem ok_root_9_10_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r suffix4545 = some suffix4578 := by decide +kernel

private theorem ok_root_9_10_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l suffix4578 = some suffix4579 := by decide +kernel

private theorem ok_root_9_10_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r suffix4579 = some suffix4610 := by decide +kernel

private theorem ok_root_9_10_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l suffix4610 = some suffix4643 := by decide +kernel

private theorem ok_root_9_10_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r suffix4643 = some suffix4676 := by decide +kernel

private theorem ok_root_9_10_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l suffix4676 = some suffix4677 := by decide +kernel

private theorem ok_root_9_10_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r suffix4677 = some suffix4710 := by decide +kernel

private theorem ok_root_9_10_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l suffix4710 = some suffix4739 := by decide +kernel

private theorem ok_root_9_10_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r suffix4739 = some suffix4772 := by decide +kernel

private theorem ok_root_9_10_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l suffix4772 = some suffix4773 := by decide +kernel

private theorem ok_root_9_10_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r suffix4773 = some suffix4802 := by decide +kernel

private theorem ok_root_9_10_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l suffix4802 = some suffix4835 := by decide +kernel

private theorem ok_root_9_10_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r suffix4835 = some suffix4868 := by decide +kernel

private theorem ok_root_9_10_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l suffix4868 = some suffix4869 := by decide +kernel

private theorem ok_root_9_10_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r suffix4869 = some suffix4902 := by decide +kernel

private theorem ok_root_9_10_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l suffix4902 = some suffix4903 := by decide +kernel

private theorem ok_root_9_10_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r suffix4903 = some suffix4904 := by decide +kernel

private theorem ok_root_9_10_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_9_10_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r suffix4905 = some suffix4906 := by decide +kernel

private theorem ok_root_9_10_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l suffix4906 = some suffix4907 := by decide +kernel

private theorem ok_root_9_10_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r suffix4907 = some suffix4908 := by decide +kernel

private theorem ok_root_9_10_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l suffix4908 = some suffix4909 := by decide +kernel

private theorem ok_root_9_10_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r suffix4909 = some suffix4910 := by decide +kernel

private theorem ok_root_9_10_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l suffix4910 = some suffix4911 := by decide +kernel

private theorem ok_root_9_10_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_9_10_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l suffix4912 = some suffix4913 := by decide +kernel

private theorem ok_root_9_10_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r suffix4913 = some suffix4925 := by decide +kernel

private theorem ok_root_9_10_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l suffix4925 = some suffix4926 := by decide +kernel

private theorem ok_root_9_10_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r suffix4926 = some suffix4959 := by decide +kernel

private theorem ok_root_9_10_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l suffix4959 = some suffix4960 := by decide +kernel

private theorem ok_root_9_10_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r suffix4960 = some suffix4988 := by decide +kernel

private theorem ok_root_9_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_9.l T4_10.r T5_3.l suffix4511 = some suffix4988 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_1.r T3_9.l T4_10.r T5_3.l suffix4512 = some suffix4988
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4902)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_9_10_3_b10_b0
            · exact ok_root_9_10_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
            · exact ok_root_9_10_3_b10_b2
            · exact ok_root_9_10_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4643)
            · exact ok_root_9_10_3_b10_b4
            · exact ok_root_9_10_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4677)
            · exact ok_root_9_10_3_b10_b6
            · exact ok_root_9_10_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
            · exact ok_root_9_10_3_b10_b8
            · exact ok_root_9_10_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4773)
            · exact ok_root_9_10_3_b10_b10
            · exact ok_root_9_10_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4835)
            · exact ok_root_9_10_3_b10_b12
            · exact ok_root_9_10_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
            · exact ok_root_9_10_3_b10_b14
            · exact ok_root_9_10_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4903)
            · exact ok_root_9_10_3_b10_b16
            · exact ok_root_9_10_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
            · exact ok_root_9_10_3_b10_b18
            · exact ok_root_9_10_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
            · exact ok_root_9_10_3_b10_b20
            · exact ok_root_9_10_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_9_10_3_b10_b22
            · exact ok_root_9_10_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
            · exact ok_root_9_10_3_b10_b24
            · exact ok_root_9_10_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_9_10_3_b10_b26
            · exact ok_root_9_10_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4926)
            · exact ok_root_9_10_3_b10_b28
            · exact ok_root_9_10_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_9_10_3_b10_b30
            · exact ok_root_9_10_3_b10_b31

private theorem ok_root_9_10_3_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l suffix4989 = some suffix5016 := by decide +kernel

private theorem ok_root_9_10_3_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r suffix5016 = some suffix5017 := by decide +kernel

private theorem ok_root_9_10_3_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l suffix5017 = some suffix5033 := by decide +kernel

private theorem ok_root_9_10_3_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r suffix5033 = some suffix5034 := by decide +kernel

private theorem ok_root_9_10_3_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l suffix5034 = some suffix5067 := by decide +kernel

private theorem ok_root_9_10_3_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r suffix5067 = some suffix5068 := by decide +kernel

private theorem ok_root_9_10_3_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l suffix5068 = some suffix5097 := by decide +kernel

private theorem ok_root_9_10_3_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r suffix5097 = some suffix5098 := by decide +kernel

private theorem ok_root_9_10_3_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l suffix5098 = some suffix5131 := by decide +kernel

private theorem ok_root_9_10_3_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r suffix5131 = some suffix5153 := by decide +kernel

private theorem ok_root_9_10_3_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l suffix5153 = some suffix5182 := by decide +kernel

private theorem ok_root_9_10_3_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r suffix5182 = some suffix5188 := by decide +kernel

private theorem ok_root_9_10_3_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l suffix5188 = some suffix5221 := by decide +kernel

private theorem ok_root_9_10_3_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r suffix5221 = some suffix5254 := by decide +kernel

private theorem ok_root_9_10_3_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l suffix5254 = some suffix5287 := by decide +kernel

private theorem ok_root_9_10_3_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r suffix5287 = some suffix5309 := by decide +kernel

private theorem ok_root_9_10_3_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l suffix5309 = some suffix5310 := by decide +kernel

private theorem ok_root_9_10_3_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r suffix5310 = some suffix5310 := by decide +kernel

private theorem ok_root_9_10_3_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l suffix5310 = some suffix5311 := by decide +kernel

private theorem ok_root_9_10_3_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r suffix5311 = some suffix5311 := by decide +kernel

private theorem ok_root_9_10_3_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l suffix5311 = some suffix5312 := by decide +kernel

private theorem ok_root_9_10_3_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r suffix5312 = some suffix5313 := by decide +kernel

private theorem ok_root_9_10_3_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l suffix5313 = some suffix5314 := by decide +kernel

private theorem ok_root_9_10_3_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r suffix5314 = some suffix5315 := by decide +kernel

private theorem ok_root_9_10_3_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l suffix5315 = some suffix5333 := by decide +kernel

private theorem ok_root_9_10_3_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r suffix5333 = some suffix5334 := by decide +kernel

private theorem ok_root_9_10_3_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l suffix5334 = some suffix5345 := by decide +kernel

private theorem ok_root_9_10_3_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r suffix5345 = some suffix5346 := by decide +kernel

private theorem ok_root_9_10_3_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l suffix5346 = some suffix5378 := by decide +kernel

private theorem ok_root_9_10_3_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r suffix5378 = some suffix5379 := by decide +kernel

private theorem ok_root_9_10_3_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l suffix5379 = some suffix5411 := by decide +kernel

private theorem ok_root_9_10_3_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_3.l.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r suffix5411 = some suffix5412 := by decide +kernel

private theorem ok_root_9_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_9.l T4_10.r T5_3.r suffix4988 = some suffix5412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_1.r T3_9.l T4_10.r T5_3.r suffix4989 = some suffix5412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5309)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5098)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
            · exact ok_root_9_10_3_b11_b0
            · exact ok_root_9_10_3_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5033)
            · exact ok_root_9_10_3_b11_b2
            · exact ok_root_9_10_3_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_9_10_3_b11_b4
            · exact ok_root_9_10_3_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
            · exact ok_root_9_10_3_b11_b6
            · exact ok_root_9_10_3_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5131)
            · exact ok_root_9_10_3_b11_b8
            · exact ok_root_9_10_3_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
            · exact ok_root_9_10_3_b11_b10
            · exact ok_root_9_10_3_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5221)
            · exact ok_root_9_10_3_b11_b12
            · exact ok_root_9_10_3_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5287)
            · exact ok_root_9_10_3_b11_b14
            · exact ok_root_9_10_3_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
            · exact ok_root_9_10_3_b11_b16
            · exact ok_root_9_10_3_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
            · exact ok_root_9_10_3_b11_b18
            · exact ok_root_9_10_3_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5312)
            · exact ok_root_9_10_3_b11_b20
            · exact ok_root_9_10_3_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_9_10_3_b11_b22
            · exact ok_root_9_10_3_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5333)
            · exact ok_root_9_10_3_b11_b24
            · exact ok_root_9_10_3_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
            · exact ok_root_9_10_3_b11_b26
            · exact ok_root_9_10_3_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5378)
            · exact ok_root_9_10_3_b11_b28
            · exact ok_root_9_10_3_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
            · exact ok_root_9_10_3_b11_b30
            · exact ok_root_9_10_3_b11_b31

private theorem ok_root_9_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.l T2_1.r T3_9.r T4_10.l T5_3.l suffix5412 = some suffix5491 := by decide +kernel

private theorem ok_root_9_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.l T2_1.r T3_9.r T4_10.l T5_3.r suffix5491 = some suffix5540 := by decide +kernel

private theorem ok_root_9_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.l T2_1.r T3_9.r T4_10.r T5_3.l suffix5540 = some suffix5705 := by decide +kernel

private theorem ok_root_9_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.l T2_1.r T3_9.r T4_10.r T5_3.r suffix5705 = some suffix5906 := by decide +kernel

private theorem ok_root_9_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_9.l T4_10.l T5_3.l suffix5906 = some suffix5906 := by decide +kernel

private theorem ok_root_9_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_9.l T4_10.l T5_3.r suffix5906 = some suffix5906 := by decide +kernel

private theorem ok_root_9_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_9.l T4_10.r T5_3.l suffix5906 = some suffix5907 := by decide +kernel

private theorem ok_root_9_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_9.l T4_10.r T5_3.r suffix5907 = some suffix5907 := by decide +kernel

private theorem ok_root_9_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.l T3_9.r T4_10.l T5_3.l suffix5907 = some suffix5907 := by decide +kernel

private theorem ok_root_9_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.l T3_9.r T4_10.l T5_3.r suffix5907 = some suffix5907 := by decide +kernel

private theorem ok_root_9_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.l T3_9.r T4_10.r T5_3.l suffix5907 = some suffix5908 := by decide +kernel

private theorem ok_root_9_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.l T3_9.r T4_10.r T5_3.r suffix5908 = some suffix5909 := by decide +kernel

private theorem ok_root_9_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_9.l T4_10.l T5_3.l suffix5909 = some suffix5910 := by decide +kernel

private theorem ok_root_9_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_9.l T4_10.l T5_3.r suffix5910 = some suffix5911 := by decide +kernel

private theorem ok_root_9_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_9.l T4_10.r T5_3.l suffix5911 = some suffix5912 := by decide +kernel

private theorem ok_root_9_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_9.l T4_10.r T5_3.r suffix5912 = some suffix5917 := by decide +kernel

private theorem ok_root_9_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_3.r T2_1.r T3_9.r T4_10.l T5_3.l suffix5917 = some suffix5918 := by decide +kernel

private theorem ok_root_9_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_3.r T2_1.r T3_9.r T4_10.l T5_3.r suffix5918 = some suffix5919 := by decide +kernel

private theorem ok_root_9_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_3.r T2_1.r T3_9.r T4_10.r T5_3.l suffix5919 = some suffix5920 := by decide +kernel

private theorem ok_root_9_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_3.r T2_1.r T3_9.r T4_10.r T5_3.r suffix5920 = some suffix5929 := by decide +kernel

private theorem ok_root_9_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_9.v).add T4_10.v).add T5_3.v) T1_3 T2_1 T3_9 T4_10 T5_3 suffix3990 = some suffix5929 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_1 T3_9 T4_10 T5_3 suffix3991 = some suffix5929
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_9_10_3_b0
            · exact ok_root_9_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_9_10_3_b2
            · exact ok_root_9_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
            · exact ok_root_9_10_3_b4
            · exact ok_root_9_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_9_10_3_b6
            · exact ok_root_9_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_9_10_3_b8
            · exact ok_root_9_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4988)
            · exact ok_root_9_10_3_b10
            · exact ok_root_9_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
            · exact ok_root_9_10_3_b12
            · exact ok_root_9_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
            · exact ok_root_9_10_3_b14
            · exact ok_root_9_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5906)
            · exact ok_root_9_10_3_b16
            · exact ok_root_9_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5907)
            · exact ok_root_9_10_3_b18
            · exact ok_root_9_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5907)
            · exact ok_root_9_10_3_b20
            · exact ok_root_9_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5908)
            · exact ok_root_9_10_3_b22
            · exact ok_root_9_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5910)
            · exact ok_root_9_10_3_b24
            · exact ok_root_9_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5912)
            · exact ok_root_9_10_3_b26
            · exact ok_root_9_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5918)
            · exact ok_root_9_10_3_b28
            · exact ok_root_9_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5920)
            · exact ok_root_9_10_3_b30
            · exact ok_root_9_10_3_b31

private theorem ok_root_9_10_4 : run_root_9_10 T5_4 suffix5929 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_5 : run_root_9_10 T5_5 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_6 : run_root_9_10 T5_6 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_7 : run_root_9_10 T5_7 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_8 : run_root_9_10 T5_8 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_9 : run_root_9_10 T5_9 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_10 : run_root_9_10 T5_10 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10_11 : run_root_9_10 T5_11 suffix5944 = some suffix5944 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix3959 = some suffix5944 := by
  have h12 : allH [] run_root_9_10 suffix5944 = some suffix5944 := rfl
  have h11 := prepend (f := run_root_9_10) ok_root_9_10_11 h12
  have h10 := prepend (f := run_root_9_10) ok_root_9_10_10 h11
  have h9 := prepend (f := run_root_9_10) ok_root_9_10_9 h10
  have h8 := prepend (f := run_root_9_10) ok_root_9_10_8 h9
  have h7 := prepend (f := run_root_9_10) ok_root_9_10_7 h8
  have h6 := prepend (f := run_root_9_10) ok_root_9_10_6 h7
  have h5 := prepend (f := run_root_9_10) ok_root_9_10_5 h6
  have h4 := prepend (f := run_root_9_10) ok_root_9_10_4 h5
  have h3 := prepend (f := run_root_9_10) ok_root_9_10_3 h4
  have h2 := prepend (f := run_root_9_10) ok_root_9_10_2 h3
  have h1 := prepend (f := run_root_9_10) ok_root_9_10_1 h2
  have h0 := prepend (f := run_root_9_10) ok_root_9_10_0 h1
  exact h0

private theorem ok_root_9_11 : run_root_9 T4_11 suffix5944 = some suffix6007 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3931 = some suffix6007 := by
  have h12 : allH [] run_root_9 suffix6007 = some suffix6007 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix6007 = some suffix6049 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix6049 = some suffix6059 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_1.v) T1_3 T2_1 L3 L4 L5 suffix0 = some suffix6059 := by
  have h12 : allH [] run_root suffix6059 = some suffix6059 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_1 L3 L4 L5 hs_3_1 = true := by
  rw [Replay03_01.original]
  exact Replay03_01.checked
#print axioms sub2_3_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
