import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_6.v).add v.v) T1_1 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix16 = some suffix67 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add v.v) T1_1 T2_6 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix67 = some suffix75 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix75 = some suffix77 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix77 = some suffix79 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix79 = some suffix81 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix81 = some suffix92 := by decide +kernel

private noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_5.v).add v.v) T1_1 T2_6 T3_2 T4_5 v

private theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix92 = some suffix92 := by decide +kernel

private theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix92 = some suffix92 := by decide +kernel

private theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix92 = some suffix93 := by decide +kernel

private theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix93 = some suffix106 := by decide +kernel

private theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_4.l suffix107 = some suffix218 := by decide +kernel

private theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_4.r suffix218 = some suffix323 := by decide +kernel

private theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_4.l suffix323 = some suffix513 := by decide +kernel

private theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_4.r suffix513 = some suffix735 := by decide +kernel

private theorem ok_root_2_5_4_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_2_5_4_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix737 = some suffix764 := by decide +kernel

private theorem ok_root_2_5_4_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix764 = some suffix796 := by decide +kernel

private theorem ok_root_2_5_4_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix796 = some suffix829 := by decide +kernel

private theorem ok_root_2_5_4_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix829 = some suffix830 := by decide +kernel

private theorem ok_root_2_5_4_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix830 = some suffix855 := by decide +kernel

private theorem ok_root_2_5_4_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix855 = some suffix881 := by decide +kernel

private theorem ok_root_2_5_4_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix881 = some suffix914 := by decide +kernel

private theorem ok_root_2_5_4_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix914 = some suffix915 := by decide +kernel

private theorem ok_root_2_5_4_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix915 = some suffix916 := by decide +kernel

private theorem ok_root_2_5_4_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix916 = some suffix917 := by decide +kernel

private theorem ok_root_2_5_4_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix917 = some suffix949 := by decide +kernel

private theorem ok_root_2_5_4_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix949 = some suffix950 := by decide +kernel

private theorem ok_root_2_5_4_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix950 = some suffix951 := by decide +kernel

private theorem ok_root_2_5_4_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix951 = some suffix952 := by decide +kernel

private theorem ok_root_2_5_4_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix952 = some suffix985 := by decide +kernel

private theorem ok_root_2_5_4_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix985 = some suffix986 := by decide +kernel

private theorem ok_root_2_5_4_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix986 = some suffix987 := by decide +kernel

private theorem ok_root_2_5_4_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix987 = some suffix988 := by decide +kernel

private theorem ok_root_2_5_4_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix988 = some suffix1019 := by decide +kernel

private theorem ok_root_2_5_4_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix1019 = some suffix1020 := by decide +kernel

private theorem ok_root_2_5_4_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix1020 = some suffix1021 := by decide +kernel

private theorem ok_root_2_5_4_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix1021 = some suffix1022 := by decide +kernel

private theorem ok_root_2_5_4_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix1022 = some suffix1055 := by decide +kernel

private theorem ok_root_2_5_4_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix1055 = some suffix1055 := by decide +kernel

private theorem ok_root_2_5_4_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix1055 = some suffix1056 := by decide +kernel

private theorem ok_root_2_5_4_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix1056 = some suffix1057 := by decide +kernel

private theorem ok_root_2_5_4_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix1057 = some suffix1058 := by decide +kernel

private theorem ok_root_2_5_4_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix1058 = some suffix1058 := by decide +kernel

private theorem ok_root_2_5_4_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_2_5_4_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix1059 = some suffix1060 := by decide +kernel

private theorem ok_root_2_5_4_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_4.l suffix735 = some suffix1061 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_2.r T4_5.l T5_4.l suffix736 = some suffix1061
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_2_5_4_b4_b0
            · exact ok_root_2_5_4_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_5_4_b4_b2
            · exact ok_root_2_5_4_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix830)
            · exact ok_root_2_5_4_b4_b4
            · exact ok_root_2_5_4_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_2_5_4_b4_b6
            · exact ok_root_2_5_4_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix915)
            · exact ok_root_2_5_4_b4_b8
            · exact ok_root_2_5_4_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
            · exact ok_root_2_5_4_b4_b10
            · exact ok_root_2_5_4_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_2_5_4_b4_b12
            · exact ok_root_2_5_4_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
            · exact ok_root_2_5_4_b4_b14
            · exact ok_root_2_5_4_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_2_5_4_b4_b16
            · exact ok_root_2_5_4_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_2_5_4_b4_b18
            · exact ok_root_2_5_4_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_2_5_4_b4_b20
            · exact ok_root_2_5_4_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_2_5_4_b4_b22
            · exact ok_root_2_5_4_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
            · exact ok_root_2_5_4_b4_b24
            · exact ok_root_2_5_4_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_2_5_4_b4_b26
            · exact ok_root_2_5_4_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_2_5_4_b4_b28
            · exact ok_root_2_5_4_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_5_4_b4_b30
            · exact ok_root_2_5_4_b4_b31

private theorem ok_root_2_5_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1062 = some suffix1090 := by decide +kernel

private theorem ok_root_2_5_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1090 = some suffix1091 := by decide +kernel

private theorem ok_root_2_5_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1091 = some suffix1124 := by decide +kernel

private theorem ok_root_2_5_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1124 = some suffix1156 := by decide +kernel

private theorem ok_root_2_5_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1156 = some suffix1186 := by decide +kernel

private theorem ok_root_2_5_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1186 = some suffix1187 := by decide +kernel

private theorem ok_root_2_5_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1187 = some suffix1220 := by decide +kernel

private theorem ok_root_2_5_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1220 = some suffix1253 := by decide +kernel

private theorem ok_root_2_5_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1253 = some suffix1277 := by decide +kernel

private theorem ok_root_2_5_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1277 = some suffix1278 := by decide +kernel

private theorem ok_root_2_5_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1278 = some suffix1311 := by decide +kernel

private theorem ok_root_2_5_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r suffix1311 = some suffix1342 := by decide +kernel

private theorem ok_root_2_5_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l suffix1342 = some suffix1343 := by decide +kernel

private theorem ok_root_2_5_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r suffix1343 = some suffix1344 := by decide +kernel

private theorem ok_root_2_5_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.l suffix1344 = some suffix1377 := by decide +kernel

private theorem ok_root_2_5_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.r suffix1377 = some suffix1410 := by decide +kernel

private theorem ok_root_2_5_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1410 = some suffix1411 := by decide +kernel

private theorem ok_root_2_5_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1411 = some suffix1412 := by decide +kernel

private theorem ok_root_2_5_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1412 = some suffix1443 := by decide +kernel

private theorem ok_root_2_5_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1443 = some suffix1459 := by decide +kernel

private theorem ok_root_2_5_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1459 = some suffix1460 := by decide +kernel

private theorem ok_root_2_5_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_2_5_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1461 = some suffix1494 := by decide +kernel

private theorem ok_root_2_5_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1494 = some suffix1524 := by decide +kernel

private theorem ok_root_2_5_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1524 = some suffix1525 := by decide +kernel

private theorem ok_root_2_5_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1525 = some suffix1526 := by decide +kernel

private theorem ok_root_2_5_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1526 = some suffix1555 := by decide +kernel

private theorem ok_root_2_5_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r suffix1555 = some suffix1566 := by decide +kernel

private theorem ok_root_2_5_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l suffix1566 = some suffix1567 := by decide +kernel

private theorem ok_root_2_5_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r suffix1567 = some suffix1568 := by decide +kernel

private theorem ok_root_2_5_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.l suffix1568 = some suffix1601 := by decide +kernel

private theorem ok_root_2_5_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.r suffix1601 = some suffix1633 := by decide +kernel

private theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_4.r suffix1061 = some suffix1633 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_2.r T4_5.l T5_4.r suffix1062 = some suffix1633
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_2_5_4_b5_b0
            · exact ok_root_2_5_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
            · exact ok_root_2_5_4_b5_b2
            · exact ok_root_2_5_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1186)
            · exact ok_root_2_5_4_b5_b4
            · exact ok_root_2_5_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_2_5_4_b5_b6
            · exact ok_root_2_5_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_2_5_4_b5_b8
            · exact ok_root_2_5_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_2_5_4_b5_b10
            · exact ok_root_2_5_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_2_5_4_b5_b12
            · exact ok_root_2_5_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_2_5_4_b5_b14
            · exact ok_root_2_5_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1411)
            · exact ok_root_2_5_4_b5_b16
            · exact ok_root_2_5_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_2_5_4_b5_b18
            · exact ok_root_2_5_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_2_5_4_b5_b20
            · exact ok_root_2_5_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1494)
            · exact ok_root_2_5_4_b5_b22
            · exact ok_root_2_5_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_2_5_4_b5_b24
            · exact ok_root_2_5_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1555)
            · exact ok_root_2_5_4_b5_b26
            · exact ok_root_2_5_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_5_4_b5_b28
            · exact ok_root_2_5_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
            · exact ok_root_2_5_4_b5_b30
            · exact ok_root_2_5_4_b5_b31

private theorem ok_root_2_5_4_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.l.l suffix1634 = some suffix1667 := by decide +kernel

private theorem ok_root_2_5_4_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.l.r suffix1667 = some suffix1700 := by decide +kernel

private theorem ok_root_2_5_4_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.l.l suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.l.r suffix1701 = some suffix1734 := by decide +kernel

private theorem ok_root_2_5_4_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.l.l suffix1734 = some suffix1766 := by decide +kernel

private theorem ok_root_2_5_4_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.l.r suffix1766 = some suffix1799 := by decide +kernel

private theorem ok_root_2_5_4_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.l.l suffix1799 = some suffix1800 := by decide +kernel

private theorem ok_root_2_5_4_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.l.r suffix1800 = some suffix1833 := by decide +kernel

private theorem ok_root_2_5_4_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.l.l suffix1833 = some suffix1834 := by decide +kernel

private theorem ok_root_2_5_4_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.l.r suffix1834 = some suffix1867 := by decide +kernel

private theorem ok_root_2_5_4_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.l.l suffix1867 = some suffix1868 := by decide +kernel

private theorem ok_root_2_5_4_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.l.r suffix1868 = some suffix1894 := by decide +kernel

private theorem ok_root_2_5_4_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.l.l suffix1894 = some suffix1895 := by decide +kernel

private theorem ok_root_2_5_4_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.l.r suffix1895 = some suffix1928 := by decide +kernel

private theorem ok_root_2_5_4_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.l.l suffix1928 = some suffix1929 := by decide +kernel

private theorem ok_root_2_5_4_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.l.r suffix1929 = some suffix1960 := by decide +kernel

private theorem ok_root_2_5_4_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.l.l suffix1960 = some suffix1990 := by decide +kernel

private theorem ok_root_2_5_4_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.l.r suffix1990 = some suffix2023 := by decide +kernel

private theorem ok_root_2_5_4_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.l.l suffix2023 = some suffix2024 := by decide +kernel

private theorem ok_root_2_5_4_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.l.r suffix2024 = some suffix2057 := by decide +kernel

private theorem ok_root_2_5_4_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.l.l suffix2057 = some suffix2089 := by decide +kernel

private theorem ok_root_2_5_4_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.l.r suffix2089 = some suffix2122 := by decide +kernel

private theorem ok_root_2_5_4_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.l.l suffix2122 = some suffix2123 := by decide +kernel

private theorem ok_root_2_5_4_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.l.r suffix2123 = some suffix2156 := by decide +kernel

private theorem ok_root_2_5_4_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.l.l suffix2156 = some suffix2157 := by decide +kernel

private theorem ok_root_2_5_4_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.l.r suffix2157 = some suffix2188 := by decide +kernel

private theorem ok_root_2_5_4_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.l.l suffix2188 = some suffix2189 := by decide +kernel

private theorem ok_root_2_5_4_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.l.r suffix2189 = some suffix2218 := by decide +kernel

private theorem ok_root_2_5_4_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.l.l suffix2218 = some suffix2219 := by decide +kernel

private theorem ok_root_2_5_4_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.l.r suffix2219 = some suffix2252 := by decide +kernel

private theorem ok_root_2_5_4_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.l.l suffix2252 = some suffix2253 := by decide +kernel

private theorem ok_root_2_5_4_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.l.r suffix2253 = some suffix2286 := by decide +kernel

private theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_4.l suffix1633 = some suffix2286 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_2.r T4_5.r T5_4.l suffix1634 = some suffix2286
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_2_5_4_b6_b0
            · exact ok_root_2_5_4_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_5_4_b6_b2
            · exact ok_root_2_5_4_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
            · exact ok_root_2_5_4_b6_b4
            · exact ok_root_2_5_4_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
            · exact ok_root_2_5_4_b6_b6
            · exact ok_root_2_5_4_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
            · exact ok_root_2_5_4_b6_b8
            · exact ok_root_2_5_4_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
            · exact ok_root_2_5_4_b6_b10
            · exact ok_root_2_5_4_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
            · exact ok_root_2_5_4_b6_b12
            · exact ok_root_2_5_4_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
            · exact ok_root_2_5_4_b6_b14
            · exact ok_root_2_5_4_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2156)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2057)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
            · exact ok_root_2_5_4_b6_b16
            · exact ok_root_2_5_4_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_2_5_4_b6_b18
            · exact ok_root_2_5_4_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
            · exact ok_root_2_5_4_b6_b20
            · exact ok_root_2_5_4_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_2_5_4_b6_b22
            · exact ok_root_2_5_4_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
            · exact ok_root_2_5_4_b6_b24
            · exact ok_root_2_5_4_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_2_5_4_b6_b26
            · exact ok_root_2_5_4_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_2_5_4_b6_b28
            · exact ok_root_2_5_4_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_2_5_4_b6_b30
            · exact ok_root_2_5_4_b6_b31

private theorem ok_root_2_5_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix2287 = some suffix2320 := by decide +kernel

private theorem ok_root_2_5_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix2320 = some suffix2353 := by decide +kernel

private theorem ok_root_2_5_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix2353 = some suffix2386 := by decide +kernel

private theorem ok_root_2_5_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix2386 = some suffix2416 := by decide +kernel

private theorem ok_root_2_5_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix2416 = some suffix2449 := by decide +kernel

private theorem ok_root_2_5_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix2449 = some suffix2482 := by decide +kernel

private theorem ok_root_2_5_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix2482 = some suffix2515 := by decide +kernel

private theorem ok_root_2_5_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix2515 = some suffix2548 := by decide +kernel

private theorem ok_root_2_5_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix2548 = some suffix2581 := by decide +kernel

private theorem ok_root_2_5_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix2581 = some suffix2614 := by decide +kernel

private theorem ok_root_2_5_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix2614 = some suffix2647 := by decide +kernel

private theorem ok_root_2_5_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix2647 = some suffix2678 := by decide +kernel

private theorem ok_root_2_5_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix2678 = some suffix2711 := by decide +kernel

private theorem ok_root_2_5_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix2711 = some suffix2744 := by decide +kernel

private theorem ok_root_2_5_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix2744 = some suffix2777 := by decide +kernel

private theorem ok_root_2_5_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix2777 = some suffix2810 := by decide +kernel

private theorem ok_root_2_5_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix2810 = some suffix2843 := by decide +kernel

private theorem ok_root_2_5_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix2843 = some suffix2873 := by decide +kernel

private theorem ok_root_2_5_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix2873 = some suffix2906 := by decide +kernel

private theorem ok_root_2_5_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix2906 = some suffix2933 := by decide +kernel

private theorem ok_root_2_5_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix2933 = some suffix2966 := by decide +kernel

private theorem ok_root_2_5_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix2966 = some suffix2999 := by decide +kernel

private theorem ok_root_2_5_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix2999 = some suffix3032 := by decide +kernel

private theorem ok_root_2_5_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix3032 = some suffix3065 := by decide +kernel

private theorem ok_root_2_5_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix3065 = some suffix3098 := by decide +kernel

private theorem ok_root_2_5_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix3098 = some suffix3129 := by decide +kernel

private theorem ok_root_2_5_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix3129 = some suffix3162 := by decide +kernel

private theorem ok_root_2_5_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix3162 = some suffix3194 := by decide +kernel

private theorem ok_root_2_5_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix3194 = some suffix3227 := by decide +kernel

private theorem ok_root_2_5_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix3227 = some suffix3260 := by decide +kernel

private theorem ok_root_2_5_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix3260 = some suffix3293 := by decide +kernel

private theorem ok_root_2_5_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix3293 = some suffix3326 := by decide +kernel

private theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_4.r suffix2286 = some suffix3326 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_2.r T4_5.r T5_4.r suffix2287 = some suffix3326
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_2_5_4_b7_b0
            · exact ok_root_2_5_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_2_5_4_b7_b2
            · exact ok_root_2_5_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_2_5_4_b7_b4
            · exact ok_root_2_5_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_2_5_4_b7_b6
            · exact ok_root_2_5_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_2_5_4_b7_b8
            · exact ok_root_2_5_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
            · exact ok_root_2_5_4_b7_b10
            · exact ok_root_2_5_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
            · exact ok_root_2_5_4_b7_b12
            · exact ok_root_2_5_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_2_5_4_b7_b14
            · exact ok_root_2_5_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_2_5_4_b7_b16
            · exact ok_root_2_5_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2906)
            · exact ok_root_2_5_4_b7_b18
            · exact ok_root_2_5_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
            · exact ok_root_2_5_4_b7_b20
            · exact ok_root_2_5_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_2_5_4_b7_b22
            · exact ok_root_2_5_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_2_5_4_b7_b24
            · exact ok_root_2_5_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
            · exact ok_root_2_5_4_b7_b26
            · exact ok_root_2_5_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_2_5_4_b7_b28
            · exact ok_root_2_5_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_2_5_4_b7_b30
            · exact ok_root_2_5_4_b7_b31

private theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_4.l suffix3326 = some suffix3328 := by decide +kernel

private theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_4.r suffix3328 = some suffix3332 := by decide +kernel

private theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_4.l suffix3332 = some suffix3334 := by decide +kernel

private theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_4.r suffix3334 = some suffix3342 := by decide +kernel

private theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_4.l suffix3342 = some suffix3349 := by decide +kernel

private theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_4.r suffix3349 = some suffix3506 := by decide +kernel

private theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.l suffix3506 = some suffix3515 := by decide +kernel

private theorem ok_root_2_5_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.l suffix3516 = some suffix3544 := by decide +kernel

private theorem ok_root_2_5_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.r suffix3544 = some suffix3572 := by decide +kernel

private theorem ok_root_2_5_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.l suffix3572 = some suffix3573 := by decide +kernel

private theorem ok_root_2_5_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.r suffix3573 = some suffix3587 := by decide +kernel

private theorem ok_root_2_5_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.l suffix3587 = some suffix3620 := by decide +kernel

private theorem ok_root_2_5_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.r suffix3620 = some suffix3653 := by decide +kernel

private theorem ok_root_2_5_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.l suffix3653 = some suffix3682 := by decide +kernel

private theorem ok_root_2_5_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.r suffix3682 = some suffix3712 := by decide +kernel

private theorem ok_root_2_5_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.l suffix3712 = some suffix3713 := by decide +kernel

private theorem ok_root_2_5_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.r suffix3713 = some suffix3714 := by decide +kernel

private theorem ok_root_2_5_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.l suffix3714 = some suffix3714 := by decide +kernel

private theorem ok_root_2_5_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.r suffix3714 = some suffix3715 := by decide +kernel

private theorem ok_root_2_5_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.l suffix3715 = some suffix3716 := by decide +kernel

private theorem ok_root_2_5_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.r suffix3716 = some suffix3717 := by decide +kernel

private theorem ok_root_2_5_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.l suffix3717 = some suffix3718 := by decide +kernel

private theorem ok_root_2_5_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.r suffix3718 = some suffix3719 := by decide +kernel

private theorem ok_root_2_5_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.l suffix3719 = some suffix3741 := by decide +kernel

private theorem ok_root_2_5_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.l T5_4.r.r suffix3741 = some suffix3760 := by decide +kernel

private theorem ok_root_2_5_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.l suffix3760 = some suffix3777 := by decide +kernel

private theorem ok_root_2_5_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.l T4_5.r.r T5_4.r.r suffix3777 = some suffix3796 := by decide +kernel

private theorem ok_root_2_5_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.l suffix3796 = some suffix3829 := by decide +kernel

private theorem ok_root_2_5_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.l T5_4.r.r suffix3829 = some suffix3862 := by decide +kernel

private theorem ok_root_2_5_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.l suffix3862 = some suffix3895 := by decide +kernel

private theorem ok_root_2_5_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_2.r.r T4_5.r.r T5_4.r.r suffix3895 = some suffix3928 := by decide +kernel

private theorem ok_root_2_5_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.l suffix3928 = some suffix3929 := by decide +kernel

private theorem ok_root_2_5_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.l T5_4.r.r suffix3929 = some suffix3930 := by decide +kernel

private theorem ok_root_2_5_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.l suffix3930 = some suffix3931 := by decide +kernel

private theorem ok_root_2_5_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.l T4_5.r.r T5_4.r.r suffix3931 = some suffix3932 := by decide +kernel

private theorem ok_root_2_5_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.l suffix3932 = some suffix3933 := by decide +kernel

private theorem ok_root_2_5_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.l T5_4.r.r suffix3933 = some suffix3934 := by decide +kernel

private theorem ok_root_2_5_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.l suffix3934 = some suffix3935 := by decide +kernel

private theorem ok_root_2_5_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_2.r.r T4_5.r.r T5_4.r.r suffix3935 = some suffix3936 := by decide +kernel

private theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.r suffix3515 = some suffix3936 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.r T3_2.r T4_5.r T5_4.r suffix3516 = some suffix3936
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3719)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
            · exact ok_root_2_5_4_b15_b0
            · exact ok_root_2_5_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3573)
            · exact ok_root_2_5_4_b15_b2
            · exact ok_root_2_5_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_2_5_4_b15_b4
            · exact ok_root_2_5_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_2_5_4_b15_b6
            · exact ok_root_2_5_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3713)
            · exact ok_root_2_5_4_b15_b8
            · exact ok_root_2_5_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_2_5_4_b15_b10
            · exact ok_root_2_5_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
            · exact ok_root_2_5_4_b15_b12
            · exact ok_root_2_5_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3718)
            · exact ok_root_2_5_4_b15_b14
            · exact ok_root_2_5_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
            · exact ok_root_2_5_4_b15_b16
            · exact ok_root_2_5_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_2_5_4_b15_b18
            · exact ok_root_2_5_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
            · exact ok_root_2_5_4_b15_b20
            · exact ok_root_2_5_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
            · exact ok_root_2_5_4_b15_b22
            · exact ok_root_2_5_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_2_5_4_b15_b24
            · exact ok_root_2_5_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_2_5_4_b15_b26
            · exact ok_root_2_5_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3933)
            · exact ok_root_2_5_4_b15_b28
            · exact ok_root_2_5_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
            · exact ok_root_2_5_4_b15_b30
            · exact ok_root_2_5_4_b15_b31

private theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_4.l suffix3936 = some suffix3937 := by decide +kernel

private theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_4.r suffix3937 = some suffix3938 := by decide +kernel

private theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_4.l suffix3938 = some suffix3944 := by decide +kernel

private theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_4.r suffix3944 = some suffix3949 := by decide +kernel

private theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_4.l suffix3949 = some suffix3956 := by decide +kernel

private theorem ok_root_2_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_4.r suffix3956 = some suffix3964 := by decide +kernel

private theorem ok_root_2_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.l suffix3964 = some suffix4106 := by decide +kernel

private theorem ok_root_2_5_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix4107 = some suffix4129 := by decide +kernel

private theorem ok_root_2_5_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix4129 = some suffix4136 := by decide +kernel

private theorem ok_root_2_5_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix4136 = some suffix4158 := by decide +kernel

private theorem ok_root_2_5_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix4158 = some suffix4165 := by decide +kernel

private theorem ok_root_2_5_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix4165 = some suffix4198 := by decide +kernel

private theorem ok_root_2_5_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix4198 = some suffix4225 := by decide +kernel

private theorem ok_root_2_5_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix4225 = some suffix4258 := by decide +kernel

private theorem ok_root_2_5_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix4258 = some suffix4283 := by decide +kernel

private theorem ok_root_2_5_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix4283 = some suffix4301 := by decide +kernel

private theorem ok_root_2_5_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix4301 = some suffix4311 := by decide +kernel

private theorem ok_root_2_5_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix4311 = some suffix4334 := by decide +kernel

private theorem ok_root_2_5_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix4334 = some suffix4350 := by decide +kernel

private theorem ok_root_2_5_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix4350 = some suffix4383 := by decide +kernel

private theorem ok_root_2_5_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix4383 = some suffix4414 := by decide +kernel

private theorem ok_root_2_5_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix4414 = some suffix4447 := by decide +kernel

private theorem ok_root_2_5_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix4447 = some suffix4480 := by decide +kernel

private theorem ok_root_2_5_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix4480 = some suffix4480 := by decide +kernel

private theorem ok_root_2_5_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix4480 = some suffix4480 := by decide +kernel

private theorem ok_root_2_5_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix4480 = some suffix4481 := by decide +kernel

private theorem ok_root_2_5_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix4481 = some suffix4481 := by decide +kernel

private theorem ok_root_2_5_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix4481 = some suffix4482 := by decide +kernel

private theorem ok_root_2_5_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix4482 = some suffix4483 := by decide +kernel

private theorem ok_root_2_5_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix4483 = some suffix4484 := by decide +kernel

private theorem ok_root_2_5_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix4484 = some suffix4485 := by decide +kernel

private theorem ok_root_2_5_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix4485 = some suffix4485 := by decide +kernel

private theorem ok_root_2_5_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix4485 = some suffix4485 := by decide +kernel

private theorem ok_root_2_5_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix4485 = some suffix4486 := by decide +kernel

private theorem ok_root_2_5_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix4486 = some suffix4487 := by decide +kernel

private theorem ok_root_2_5_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix4487 = some suffix4488 := by decide +kernel

private theorem ok_root_2_5_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix4488 = some suffix4489 := by decide +kernel

private theorem ok_root_2_5_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix4489 = some suffix4490 := by decide +kernel

private theorem ok_root_2_5_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix4490 = some suffix4491 := by decide +kernel

private theorem ok_root_2_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.r suffix4106 = some suffix4491 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.l T3_2.r T4_5.r T5_4.r suffix4107 = some suffix4491
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_2_5_4_b23_b0
            · exact ok_root_2_5_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_2_5_4_b23_b2
            · exact ok_root_2_5_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
            · exact ok_root_2_5_4_b23_b4
            · exact ok_root_2_5_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_2_5_4_b23_b6
            · exact ok_root_2_5_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
            · exact ok_root_2_5_4_b23_b8
            · exact ok_root_2_5_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_2_5_4_b23_b10
            · exact ok_root_2_5_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
            · exact ok_root_2_5_4_b23_b12
            · exact ok_root_2_5_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4447)
            · exact ok_root_2_5_4_b23_b14
            · exact ok_root_2_5_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
            · exact ok_root_2_5_4_b23_b16
            · exact ok_root_2_5_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
            · exact ok_root_2_5_4_b23_b18
            · exact ok_root_2_5_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4482)
            · exact ok_root_2_5_4_b23_b20
            · exact ok_root_2_5_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4484)
            · exact ok_root_2_5_4_b23_b22
            · exact ok_root_2_5_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
            · exact ok_root_2_5_4_b23_b24
            · exact ok_root_2_5_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
            · exact ok_root_2_5_4_b23_b26
            · exact ok_root_2_5_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4488)
            · exact ok_root_2_5_4_b23_b28
            · exact ok_root_2_5_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_2_5_4_b23_b30
            · exact ok_root_2_5_4_b23_b31

private theorem ok_root_2_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_4.l suffix4491 = some suffix4491 := by decide +kernel

private theorem ok_root_2_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_4.r suffix4491 = some suffix4491 := by decide +kernel

private theorem ok_root_2_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_4.l suffix4491 = some suffix4491 := by decide +kernel

private theorem ok_root_2_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_4.r suffix4491 = some suffix4492 := by decide +kernel

private theorem ok_root_2_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_4.l suffix4492 = some suffix4493 := by decide +kernel

private theorem ok_root_2_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_4.r suffix4493 = some suffix4496 := by decide +kernel

private theorem ok_root_2_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_4.l suffix4496 = some suffix4500 := by decide +kernel

private theorem ok_root_2_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_4.r suffix4500 = some suffix4607 := by decide +kernel

private theorem ok_root_2_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_5.v).add T5_4.v) T1_1 T2_6 T3_2 T4_5 T5_4 suffix106 = some suffix4607 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_2 T4_5 T5_4 suffix107 = some suffix4607
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix218)
            · exact ok_root_2_5_4_b0
            · exact ok_root_2_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix513)
            · exact ok_root_2_5_4_b2
            · exact ok_root_2_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
            · exact ok_root_2_5_4_b4
            · exact ok_root_2_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
            · exact ok_root_2_5_4_b6
            · exact ok_root_2_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
            · exact ok_root_2_5_4_b8
            · exact ok_root_2_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
            · exact ok_root_2_5_4_b10
            · exact ok_root_2_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_2_5_4_b12
            · exact ok_root_2_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3515)
            · exact ok_root_2_5_4_b14
            · exact ok_root_2_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
            · exact ok_root_2_5_4_b16
            · exact ok_root_2_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3944)
            · exact ok_root_2_5_4_b18
            · exact ok_root_2_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3956)
            · exact ok_root_2_5_4_b20
            · exact ok_root_2_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4106)
            · exact ok_root_2_5_4_b22
            · exact ok_root_2_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_2_5_4_b24
            · exact ok_root_2_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_2_5_4_b26
            · exact ok_root_2_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
            · exact ok_root_2_5_4_b28
            · exact ok_root_2_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
            · exact ok_root_2_5_4_b30
            · exact ok_root_2_5_4_b31

private theorem ok_root_2_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_5.l suffix4608 = some suffix4609 := by decide +kernel

private theorem ok_root_2_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_5.r suffix4609 = some suffix4609 := by decide +kernel

private theorem ok_root_2_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_5.l suffix4609 = some suffix4611 := by decide +kernel

private theorem ok_root_2_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_5.r suffix4611 = some suffix4611 := by decide +kernel

private theorem ok_root_2_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_5.l suffix4611 = some suffix4621 := by decide +kernel

private theorem ok_root_2_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_5.r suffix4621 = some suffix4621 := by decide +kernel

private theorem ok_root_2_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_5.l suffix4621 = some suffix4777 := by decide +kernel

private theorem ok_root_2_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_2.r T4_5.r T5_5.r suffix4777 = some suffix4777 := by decide +kernel

private theorem ok_root_2_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_5.l suffix4777 = some suffix4777 := by decide +kernel

private theorem ok_root_2_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.l T4_5.l T5_5.r suffix4777 = some suffix4777 := by decide +kernel

private theorem ok_root_2_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_5.l suffix4777 = some suffix4778 := by decide +kernel

private theorem ok_root_2_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.l T4_5.r T5_5.r suffix4778 = some suffix4778 := by decide +kernel

private theorem ok_root_2_5_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_5.l suffix4778 = some suffix4791 := by decide +kernel

private theorem ok_root_2_5_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.r T4_5.l T5_5.r suffix4791 = some suffix4791 := by decide +kernel

private theorem ok_root_2_5_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_5.l suffix4791 = some suffix4943 := by decide +kernel

private theorem ok_root_2_5_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_2.r T4_5.r T5_5.r suffix4943 = some suffix4944 := by decide +kernel

private theorem ok_root_2_5_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_5.l suffix4944 = some suffix4944 := by decide +kernel

private theorem ok_root_2_5_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.l T4_5.l T5_5.r suffix4944 = some suffix4944 := by decide +kernel

private theorem ok_root_2_5_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_5.l suffix4944 = some suffix4944 := by decide +kernel

private theorem ok_root_2_5_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.l T4_5.r T5_5.r suffix4944 = some suffix4944 := by decide +kernel

private theorem ok_root_2_5_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_5.l suffix4944 = some suffix4945 := by decide +kernel

private theorem ok_root_2_5_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.r T4_5.l T5_5.r suffix4945 = some suffix4945 := by decide +kernel

private theorem ok_root_2_5_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_5.l suffix4945 = some suffix4974 := by decide +kernel

private theorem ok_root_2_5_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_2.r T4_5.r T5_5.r suffix4974 = some suffix4974 := by decide +kernel

private theorem ok_root_2_5_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_5.l suffix4974 = some suffix4974 := by decide +kernel

private theorem ok_root_2_5_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.l T4_5.l T5_5.r suffix4974 = some suffix4974 := by decide +kernel

private theorem ok_root_2_5_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_5.l suffix4974 = some suffix4974 := by decide +kernel

private theorem ok_root_2_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.l T4_5.r T5_5.r suffix4974 = some suffix4974 := by decide +kernel

private theorem ok_root_2_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_5.l suffix4974 = some suffix4975 := by decide +kernel

private theorem ok_root_2_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.r T4_5.l T5_5.r suffix4975 = some suffix4975 := by decide +kernel

private theorem ok_root_2_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_5.l suffix4975 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_2.r T4_5.r T5_5.r suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_5.v).add T5_5.v) T1_1 T2_6 T3_2 T4_5 T5_5 suffix4607 = some suffix5013 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_2 T4_5 T5_5 suffix4608 = some suffix5013
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
            · exact ok_root_2_5_5_b0
            · exact ok_root_2_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_2_5_5_b2
            · exact ok_root_2_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
            · exact ok_root_2_5_5_b4
            · exact ok_root_2_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_2_5_5_b6
            · exact ok_root_2_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_2_5_5_b8
            · exact ok_root_2_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
            · exact ok_root_2_5_5_b10
            · exact ok_root_2_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
            · exact ok_root_2_5_5_b12
            · exact ok_root_2_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4943)
            · exact ok_root_2_5_5_b14
            · exact ok_root_2_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
            · exact ok_root_2_5_5_b16
            · exact ok_root_2_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4944)
            · exact ok_root_2_5_5_b18
            · exact ok_root_2_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
            · exact ok_root_2_5_5_b20
            · exact ok_root_2_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_2_5_5_b22
            · exact ok_root_2_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_2_5_5_b24
            · exact ok_root_2_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_2_5_5_b26
            · exact ok_root_2_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_2_5_5_b28
            · exact ok_root_2_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_2_5_5_b30
            · exact ok_root_2_5_5_b31

private theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix92 = some suffix5013 := by
  have h12 : allH [] run_root_2_5 suffix5013 = some suffix5013 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_6.v).add v.v) T1_1 T2_6 T3_2 T4_6 v

private theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_6_1 : run_root_2_6 T5_1 suffix5013 = some suffix5013 := by decide +kernel

private theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix5013 = some suffix5014 := by decide +kernel

private theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix5014 = some suffix5017 := by decide +kernel

private theorem ok_root_2_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_6.l T5_4.l suffix5018 = some suffix5021 := by decide +kernel

private theorem ok_root_2_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_6.l T5_4.r suffix5021 = some suffix5025 := by decide +kernel

private theorem ok_root_2_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_6.r T5_4.l suffix5025 = some suffix5025 := by decide +kernel

private theorem ok_root_2_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_6.r T5_4.r suffix5025 = some suffix5025 := by decide +kernel

private theorem ok_root_2_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_6.l T5_4.l suffix5025 = some suffix5040 := by decide +kernel

private theorem ok_root_2_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_6.l T5_4.r suffix5040 = some suffix5206 := by decide +kernel

private theorem ok_root_2_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_6.r T5_4.l suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_2_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_6.r T5_4.r suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_2_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_6.l T5_4.l suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_2_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_6.l T5_4.r suffix5206 = some suffix5207 := by decide +kernel

private theorem ok_root_2_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_6.r T5_4.l suffix5207 = some suffix5207 := by decide +kernel

private theorem ok_root_2_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_6.r T5_4.r suffix5207 = some suffix5207 := by decide +kernel

private theorem ok_root_2_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_6.l T5_4.l suffix5207 = some suffix5208 := by decide +kernel

private theorem ok_root_2_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_6.l T5_4.r suffix5208 = some suffix5244 := by decide +kernel

private theorem ok_root_2_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_6.r T5_4.l suffix5244 = some suffix5244 := by decide +kernel

private theorem ok_root_2_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_6.r T5_4.r suffix5244 = some suffix5244 := by decide +kernel

private theorem ok_root_2_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_6.l T5_4.l suffix5244 = some suffix5245 := by decide +kernel

private theorem ok_root_2_6_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_6.l T5_4.r suffix5245 = some suffix5246 := by decide +kernel

private theorem ok_root_2_6_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_6.r T5_4.l suffix5246 = some suffix5246 := by decide +kernel

private theorem ok_root_2_6_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_6.r T5_4.r suffix5246 = some suffix5246 := by decide +kernel

private theorem ok_root_2_6_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_6.l T5_4.l suffix5246 = some suffix5260 := by decide +kernel

private theorem ok_root_2_6_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_6.l T5_4.r suffix5260 = some suffix5411 := by decide +kernel

private theorem ok_root_2_6_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_6.r T5_4.l suffix5411 = some suffix5411 := by decide +kernel

private theorem ok_root_2_6_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_6.r T5_4.r suffix5411 = some suffix5412 := by decide +kernel

private theorem ok_root_2_6_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_6.l T5_4.l suffix5412 = some suffix5412 := by decide +kernel

private theorem ok_root_2_6_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_6.l T5_4.r suffix5412 = some suffix5412 := by decide +kernel

private theorem ok_root_2_6_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_6.r T5_4.l suffix5412 = some suffix5412 := by decide +kernel

private theorem ok_root_2_6_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_6.r T5_4.r suffix5412 = some suffix5412 := by decide +kernel

private theorem ok_root_2_6_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_6.l T5_4.l suffix5412 = some suffix5414 := by decide +kernel

private theorem ok_root_2_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_6.l T5_4.r suffix5414 = some suffix5459 := by decide +kernel

private theorem ok_root_2_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_6.r T5_4.l suffix5459 = some suffix5459 := by decide +kernel

private theorem ok_root_2_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_6.r T5_4.r suffix5459 = some suffix5459 := by decide +kernel

private theorem ok_root_2_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_6.v).add T5_4.v) T1_1 T2_6 T3_2 T4_6 T5_4 suffix5017 = some suffix5459 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_2 T4_6 T5_4 suffix5018 = some suffix5459
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5021)
            · exact ok_root_2_6_4_b0
            · exact ok_root_2_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
            · exact ok_root_2_6_4_b2
            · exact ok_root_2_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5040)
            · exact ok_root_2_6_4_b4
            · exact ok_root_2_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
            · exact ok_root_2_6_4_b6
            · exact ok_root_2_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
            · exact ok_root_2_6_4_b8
            · exact ok_root_2_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
            · exact ok_root_2_6_4_b10
            · exact ok_root_2_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
            · exact ok_root_2_6_4_b12
            · exact ok_root_2_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_2_6_4_b14
            · exact ok_root_2_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_2_6_4_b16
            · exact ok_root_2_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_2_6_4_b18
            · exact ok_root_2_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
            · exact ok_root_2_6_4_b20
            · exact ok_root_2_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
            · exact ok_root_2_6_4_b22
            · exact ok_root_2_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_2_6_4_b24
            · exact ok_root_2_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_2_6_4_b26
            · exact ok_root_2_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
            · exact ok_root_2_6_4_b28
            · exact ok_root_2_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5459)
            · exact ok_root_2_6_4_b30
            · exact ok_root_2_6_4_b31

private theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix5459 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix5013 = some suffix5538 := by
  have h12 : allH [] run_root_2_6 suffix5538 = some suffix5538 := rfl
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

private theorem ok_root_2_7 : run_root_2 T4_7 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix5538 = some suffix5538 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix5538 = some suffix5543 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix5543 = some suffix5557 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix67 = some suffix5557 := by
  have h12 : allH [] run_root_2 suffix5557 = some suffix5557 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add v.v) T1_1 T2_6 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix5557 = some suffix5568 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix5568 = some suffix5569 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix5569 = some suffix5572 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix5572 = some suffix5576 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix5576 = some suffix5586 := by decide +kernel

private noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_5.v).add v.v) T1_1 T2_6 T3_3 T4_5 v

private theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix5586 = some suffix5586 := by decide +kernel

private theorem ok_root_3_5_1 : run_root_3_5 T5_1 suffix5586 = some suffix5586 := by decide +kernel

private theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix5586 = some suffix5586 := by decide +kernel

private theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix5586 = some suffix5590 := by decide +kernel

private theorem ok_root_3_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_4.l suffix5591 = some suffix5698 := by decide +kernel

private theorem ok_root_3_5_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.l suffix5699 = some suffix5700 := by decide +kernel

private theorem ok_root_3_5_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.r suffix5700 = some suffix5701 := by decide +kernel

private theorem ok_root_3_5_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.l suffix5701 = some suffix5734 := by decide +kernel

private theorem ok_root_3_5_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.r suffix5734 = some suffix5764 := by decide +kernel

private theorem ok_root_3_5_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.l suffix5764 = some suffix5765 := by decide +kernel

private theorem ok_root_3_5_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.r suffix5765 = some suffix5766 := by decide +kernel

private theorem ok_root_3_5_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.l suffix5766 = some suffix5785 := by decide +kernel

private theorem ok_root_3_5_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.r suffix5785 = some suffix5799 := by decide +kernel

private theorem ok_root_3_5_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.l suffix5799 = some suffix5800 := by decide +kernel

private theorem ok_root_3_5_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.r suffix5800 = some suffix5801 := by decide +kernel

private theorem ok_root_3_5_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.l suffix5801 = some suffix5834 := by decide +kernel

private theorem ok_root_3_5_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.r suffix5834 = some suffix5867 := by decide +kernel

private theorem ok_root_3_5_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.l suffix5867 = some suffix5868 := by decide +kernel

private theorem ok_root_3_5_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.r suffix5868 = some suffix5869 := by decide +kernel

private theorem ok_root_3_5_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.l suffix5869 = some suffix5888 := by decide +kernel

private theorem ok_root_3_5_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.r suffix5888 = some suffix5916 := by decide +kernel

private theorem ok_root_3_5_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.l suffix5916 = some suffix5917 := by decide +kernel

private theorem ok_root_3_5_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.r suffix5917 = some suffix5918 := by decide +kernel

private theorem ok_root_3_5_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.l suffix5918 = some suffix5951 := by decide +kernel

private theorem ok_root_3_5_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.r suffix5951 = some suffix5980 := by decide +kernel

private theorem ok_root_3_5_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.l suffix5980 = some suffix5981 := by decide +kernel

private theorem ok_root_3_5_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.r suffix5981 = some suffix5981 := by decide +kernel

private theorem ok_root_3_5_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.l suffix5981 = some suffix5998 := by decide +kernel

private theorem ok_root_3_5_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.r suffix5998 = some suffix5999 := by decide +kernel

private theorem ok_root_3_5_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.l suffix5999 = some suffix6000 := by decide +kernel

private theorem ok_root_3_5_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.r suffix6000 = some suffix6001 := by decide +kernel

private theorem ok_root_3_5_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.l suffix6001 = some suffix6034 := by decide +kernel

private theorem ok_root_3_5_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.r suffix6034 = some suffix6067 := by decide +kernel

private theorem ok_root_3_5_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.l suffix6067 = some suffix6068 := by decide +kernel

private theorem ok_root_3_5_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.r suffix6068 = some suffix6069 := by decide +kernel

private theorem ok_root_3_5_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.l suffix6069 = some suffix6091 := by decide +kernel

private theorem ok_root_3_5_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.r suffix6091 = some suffix6119 := by decide +kernel

private theorem ok_root_3_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_4.r suffix5698 = some suffix6119 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_5.l T5_4.r suffix5699 = some suffix6119
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5916)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5700)
            · exact ok_root_3_5_4_b1_b0
            · exact ok_root_3_5_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5734)
            · exact ok_root_3_5_4_b1_b2
            · exact ok_root_3_5_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5765)
            · exact ok_root_3_5_4_b1_b4
            · exact ok_root_3_5_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5785)
            · exact ok_root_3_5_4_b1_b6
            · exact ok_root_3_5_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5800)
            · exact ok_root_3_5_4_b1_b8
            · exact ok_root_3_5_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
            · exact ok_root_3_5_4_b1_b10
            · exact ok_root_3_5_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5868)
            · exact ok_root_3_5_4_b1_b12
            · exact ok_root_3_5_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5888)
            · exact ok_root_3_5_4_b1_b14
            · exact ok_root_3_5_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5917)
            · exact ok_root_3_5_4_b1_b16
            · exact ok_root_3_5_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5951)
            · exact ok_root_3_5_4_b1_b18
            · exact ok_root_3_5_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5981)
            · exact ok_root_3_5_4_b1_b20
            · exact ok_root_3_5_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5998)
            · exact ok_root_3_5_4_b1_b22
            · exact ok_root_3_5_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6000)
            · exact ok_root_3_5_4_b1_b24
            · exact ok_root_3_5_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6034)
            · exact ok_root_3_5_4_b1_b26
            · exact ok_root_3_5_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6068)
            · exact ok_root_3_5_4_b1_b28
            · exact ok_root_3_5_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6091)
            · exact ok_root_3_5_4_b1_b30
            · exact ok_root_3_5_4_b1_b31

private theorem ok_root_3_5_4_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.l.l suffix6120 = some suffix6121 := by decide +kernel

private theorem ok_root_3_5_4_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.l.r suffix6121 = some suffix6154 := by decide +kernel

private theorem ok_root_3_5_4_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.l.l suffix6154 = some suffix6155 := by decide +kernel

private theorem ok_root_3_5_4_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.l.r suffix6155 = some suffix6180 := by decide +kernel

private theorem ok_root_3_5_4_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.l.l suffix6180 = some suffix6181 := by decide +kernel

private theorem ok_root_3_5_4_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.l.r suffix6181 = some suffix6197 := by decide +kernel

private theorem ok_root_3_5_4_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.l.l suffix6197 = some suffix6197 := by decide +kernel

private theorem ok_root_3_5_4_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.l.r suffix6197 = some suffix6204 := by decide +kernel

private theorem ok_root_3_5_4_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.l.l suffix6204 = some suffix6205 := by decide +kernel

private theorem ok_root_3_5_4_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.l.r suffix6205 = some suffix6236 := by decide +kernel

private theorem ok_root_3_5_4_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.l.l suffix6236 = some suffix6237 := by decide +kernel

private theorem ok_root_3_5_4_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.l.r suffix6237 = some suffix6264 := by decide +kernel

private theorem ok_root_3_5_4_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.l.l suffix6264 = some suffix6264 := by decide +kernel

private theorem ok_root_3_5_4_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.l.r suffix6264 = some suffix6274 := by decide +kernel

private theorem ok_root_3_5_4_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.l.l suffix6274 = some suffix6274 := by decide +kernel

private theorem ok_root_3_5_4_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.l.r suffix6274 = some suffix6281 := by decide +kernel

private theorem ok_root_3_5_4_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.l.l suffix6281 = some suffix6282 := by decide +kernel

private theorem ok_root_3_5_4_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.l.r suffix6282 = some suffix6315 := by decide +kernel

private theorem ok_root_3_5_4_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.l.l suffix6315 = some suffix6316 := by decide +kernel

private theorem ok_root_3_5_4_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.l.r suffix6316 = some suffix6349 := by decide +kernel

private theorem ok_root_3_5_4_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.l.l suffix6349 = some suffix6350 := by decide +kernel

private theorem ok_root_3_5_4_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.l.r suffix6350 = some suffix6373 := by decide +kernel

private theorem ok_root_3_5_4_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.l.l suffix6373 = some suffix6374 := by decide +kernel

private theorem ok_root_3_5_4_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.l.r suffix6374 = some suffix6396 := by decide +kernel

private theorem ok_root_3_5_4_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.l.l suffix6396 = some suffix6397 := by decide +kernel

private theorem ok_root_3_5_4_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.l.r suffix6397 = some suffix6430 := by decide +kernel

private theorem ok_root_3_5_4_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.l.l suffix6430 = some suffix6431 := by decide +kernel

private theorem ok_root_3_5_4_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.l.r suffix6431 = some suffix6464 := by decide +kernel

private theorem ok_root_3_5_4_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.l.l suffix6464 = some suffix6464 := by decide +kernel

private theorem ok_root_3_5_4_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.l.r suffix6464 = some suffix6482 := by decide +kernel

private theorem ok_root_3_5_4_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.l.l suffix6482 = some suffix6482 := by decide +kernel

private theorem ok_root_3_5_4_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.l.r suffix6482 = some suffix6504 := by decide +kernel

private theorem ok_root_3_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_4.l suffix6119 = some suffix6504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_5.r T5_4.l suffix6120 = some suffix6504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6281)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6121)
            · exact ok_root_3_5_4_b2_b0
            · exact ok_root_3_5_4_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6155)
            · exact ok_root_3_5_4_b2_b2
            · exact ok_root_3_5_4_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
            · exact ok_root_3_5_4_b2_b4
            · exact ok_root_3_5_4_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
            · exact ok_root_3_5_4_b2_b6
            · exact ok_root_3_5_4_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
            · exact ok_root_3_5_4_b2_b8
            · exact ok_root_3_5_4_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6237)
            · exact ok_root_3_5_4_b2_b10
            · exact ok_root_3_5_4_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
            · exact ok_root_3_5_4_b2_b12
            · exact ok_root_3_5_4_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6274)
            · exact ok_root_3_5_4_b2_b14
            · exact ok_root_3_5_4_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6282)
            · exact ok_root_3_5_4_b2_b16
            · exact ok_root_3_5_4_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6316)
            · exact ok_root_3_5_4_b2_b18
            · exact ok_root_3_5_4_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
            · exact ok_root_3_5_4_b2_b20
            · exact ok_root_3_5_4_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6374)
            · exact ok_root_3_5_4_b2_b22
            · exact ok_root_3_5_4_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6397)
            · exact ok_root_3_5_4_b2_b24
            · exact ok_root_3_5_4_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
            · exact ok_root_3_5_4_b2_b26
            · exact ok_root_3_5_4_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6464)
            · exact ok_root_3_5_4_b2_b28
            · exact ok_root_3_5_4_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6482)
            · exact ok_root_3_5_4_b2_b30
            · exact ok_root_3_5_4_b2_b31

private theorem ok_root_3_5_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l suffix6505 = some suffix6538 := by decide +kernel

private theorem ok_root_3_5_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r suffix6538 = some suffix6571 := by decide +kernel

private theorem ok_root_3_5_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l suffix6571 = some suffix6604 := by decide +kernel

private theorem ok_root_3_5_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r suffix6604 = some suffix6637 := by decide +kernel

private theorem ok_root_3_5_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l suffix6637 = some suffix6669 := by decide +kernel

private theorem ok_root_3_5_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r suffix6669 = some suffix6700 := by decide +kernel

private theorem ok_root_3_5_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l suffix6700 = some suffix6727 := by decide +kernel

private theorem ok_root_3_5_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r suffix6727 = some suffix6757 := by decide +kernel

private theorem ok_root_3_5_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l suffix6757 = some suffix6790 := by decide +kernel

private theorem ok_root_3_5_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r suffix6790 = some suffix6823 := by decide +kernel

private theorem ok_root_3_5_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l suffix6823 = some suffix6856 := by decide +kernel

private theorem ok_root_3_5_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r suffix6856 = some suffix6889 := by decide +kernel

private theorem ok_root_3_5_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l suffix6889 = some suffix6920 := by decide +kernel

private theorem ok_root_3_5_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r suffix6920 = some suffix6953 := by decide +kernel

private theorem ok_root_3_5_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l suffix6953 = some suffix6983 := by decide +kernel

private theorem ok_root_3_5_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r suffix6983 = some suffix7016 := by decide +kernel

private theorem ok_root_3_5_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l suffix7016 = some suffix7049 := by decide +kernel

private theorem ok_root_3_5_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r suffix7049 = some suffix7082 := by decide +kernel

private theorem ok_root_3_5_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l suffix7082 = some suffix7115 := by decide +kernel

private theorem ok_root_3_5_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r suffix7115 = some suffix7148 := by decide +kernel

private theorem ok_root_3_5_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l suffix7148 = some suffix7181 := by decide +kernel

private theorem ok_root_3_5_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r suffix7181 = some suffix7214 := by decide +kernel

private theorem ok_root_3_5_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l suffix7214 = some suffix7247 := by decide +kernel

private theorem ok_root_3_5_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r suffix7247 = some suffix7280 := by decide +kernel

private theorem ok_root_3_5_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l suffix7280 = some suffix7313 := by decide +kernel

private theorem ok_root_3_5_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r suffix7313 = some suffix7346 := by decide +kernel

private theorem ok_root_3_5_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l suffix7346 = some suffix7379 := by decide +kernel

private theorem ok_root_3_5_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r suffix7379 = some suffix7412 := by decide +kernel

private theorem ok_root_3_5_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l suffix7412 = some suffix7445 := by decide +kernel

private theorem ok_root_3_5_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r suffix7445 = some suffix7478 := by decide +kernel

private theorem ok_root_3_5_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l suffix7478 = some suffix7511 := by decide +kernel

private theorem ok_root_3_5_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r suffix7511 = some suffix7544 := by decide +kernel

private theorem ok_root_3_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_4.r suffix6504 = some suffix7544 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_5.r T5_4.r suffix6505 = some suffix7544
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7016)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6538)
            · exact ok_root_3_5_4_b3_b0
            · exact ok_root_3_5_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
            · exact ok_root_3_5_4_b3_b2
            · exact ok_root_3_5_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6669)
            · exact ok_root_3_5_4_b3_b4
            · exact ok_root_3_5_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
            · exact ok_root_3_5_4_b3_b6
            · exact ok_root_3_5_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6790)
            · exact ok_root_3_5_4_b3_b8
            · exact ok_root_3_5_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
            · exact ok_root_3_5_4_b3_b10
            · exact ok_root_3_5_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_3_5_4_b3_b12
            · exact ok_root_3_5_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
            · exact ok_root_3_5_4_b3_b14
            · exact ok_root_3_5_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7049)
            · exact ok_root_3_5_4_b3_b16
            · exact ok_root_3_5_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7115)
            · exact ok_root_3_5_4_b3_b18
            · exact ok_root_3_5_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7181)
            · exact ok_root_3_5_4_b3_b20
            · exact ok_root_3_5_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7247)
            · exact ok_root_3_5_4_b3_b22
            · exact ok_root_3_5_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7313)
            · exact ok_root_3_5_4_b3_b24
            · exact ok_root_3_5_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7379)
            · exact ok_root_3_5_4_b3_b26
            · exact ok_root_3_5_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7445)
            · exact ok_root_3_5_4_b3_b28
            · exact ok_root_3_5_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_3_5_4_b3_b30
            · exact ok_root_3_5_4_b3_b31

private theorem ok_root_3_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_4.l suffix7544 = some suffix7545 := by decide +kernel

private theorem ok_root_3_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_4.r suffix7545 = some suffix7553 := by decide +kernel

private theorem ok_root_3_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_4.l suffix7553 = some suffix7558 := by decide +kernel

private theorem ok_root_3_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_4.r suffix7558 = some suffix7780 := by decide +kernel

private theorem ok_root_3_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_4.l suffix7780 = some suffix7783 := by decide +kernel

private theorem ok_root_3_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_4.r suffix7783 = some suffix7940 := by decide +kernel

private theorem ok_root_3_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_5.r T5_4.l suffix7940 = some suffix7948 := by decide +kernel

private theorem ok_root_3_5_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l suffix7949 = some suffix7981 := by decide +kernel

private theorem ok_root_3_5_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r suffix7981 = some suffix8014 := by decide +kernel

private theorem ok_root_3_5_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l suffix8014 = some suffix8044 := by decide +kernel

private theorem ok_root_3_5_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r suffix8044 = some suffix8077 := by decide +kernel

private theorem ok_root_3_5_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l suffix8077 = some suffix8088 := by decide +kernel

private theorem ok_root_3_5_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r suffix8088 = some suffix8119 := by decide +kernel

private theorem ok_root_3_5_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l suffix8119 = some suffix8135 := by decide +kernel

private theorem ok_root_3_5_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r suffix8135 = some suffix8167 := by decide +kernel

private theorem ok_root_3_5_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_3_5_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r suffix8168 = some suffix8169 := by decide +kernel

private theorem ok_root_3_5_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l suffix8169 = some suffix8170 := by decide +kernel

private theorem ok_root_3_5_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r suffix8170 = some suffix8171 := by decide +kernel

private theorem ok_root_3_5_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l suffix8171 = some suffix8172 := by decide +kernel

private theorem ok_root_3_5_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r suffix8172 = some suffix8173 := by decide +kernel

private theorem ok_root_3_5_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l suffix8173 = some suffix8174 := by decide +kernel

private theorem ok_root_3_5_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r suffix8174 = some suffix8175 := by decide +kernel

private theorem ok_root_3_5_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l suffix8175 = some suffix8208 := by decide +kernel

private theorem ok_root_3_5_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r suffix8208 = some suffix8241 := by decide +kernel

private theorem ok_root_3_5_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l suffix8241 = some suffix8274 := by decide +kernel

private theorem ok_root_3_5_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r suffix8274 = some suffix8307 := by decide +kernel

private theorem ok_root_3_5_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l suffix8307 = some suffix8336 := by decide +kernel

private theorem ok_root_3_5_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r suffix8336 = some suffix8369 := by decide +kernel

private theorem ok_root_3_5_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l suffix8369 = some suffix8400 := by decide +kernel

private theorem ok_root_3_5_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r suffix8400 = some suffix8433 := by decide +kernel

private theorem ok_root_3_5_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l suffix8433 = some suffix8434 := by decide +kernel

private theorem ok_root_3_5_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r suffix8434 = some suffix8435 := by decide +kernel

private theorem ok_root_3_5_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l suffix8435 = some suffix8436 := by decide +kernel

private theorem ok_root_3_5_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r suffix8436 = some suffix8466 := by decide +kernel

private theorem ok_root_3_5_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l suffix8466 = some suffix8467 := by decide +kernel

private theorem ok_root_3_5_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r suffix8467 = some suffix8491 := by decide +kernel

private theorem ok_root_3_5_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l suffix8491 = some suffix8492 := by decide +kernel

private theorem ok_root_3_5_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r suffix8492 = some suffix8520 := by decide +kernel

private theorem ok_root_3_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_5.r T5_4.r suffix7948 = some suffix8520 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.r T3_3.l T4_5.r T5_4.r suffix7949 = some suffix8520
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8175)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7981)
            · exact ok_root_3_5_4_b11_b0
            · exact ok_root_3_5_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
            · exact ok_root_3_5_4_b11_b2
            · exact ok_root_3_5_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
            · exact ok_root_3_5_4_b11_b4
            · exact ok_root_3_5_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
            · exact ok_root_3_5_4_b11_b6
            · exact ok_root_3_5_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
            · exact ok_root_3_5_4_b11_b8
            · exact ok_root_3_5_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
            · exact ok_root_3_5_4_b11_b10
            · exact ok_root_3_5_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
            · exact ok_root_3_5_4_b11_b12
            · exact ok_root_3_5_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
            · exact ok_root_3_5_4_b11_b14
            · exact ok_root_3_5_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
            · exact ok_root_3_5_4_b11_b16
            · exact ok_root_3_5_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8274)
            · exact ok_root_3_5_4_b11_b18
            · exact ok_root_3_5_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8336)
            · exact ok_root_3_5_4_b11_b20
            · exact ok_root_3_5_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8400)
            · exact ok_root_3_5_4_b11_b22
            · exact ok_root_3_5_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8434)
            · exact ok_root_3_5_4_b11_b24
            · exact ok_root_3_5_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
            · exact ok_root_3_5_4_b11_b26
            · exact ok_root_3_5_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8467)
            · exact ok_root_3_5_4_b11_b28
            · exact ok_root_3_5_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8492)
            · exact ok_root_3_5_4_b11_b30
            · exact ok_root_3_5_4_b11_b31

private theorem ok_root_3_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_5.l T5_4.l suffix8520 = some suffix8520 := by decide +kernel

private theorem ok_root_3_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_5.l T5_4.r suffix8520 = some suffix8524 := by decide +kernel

private theorem ok_root_3_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_5.r T5_4.l suffix8524 = some suffix8525 := by decide +kernel

private theorem ok_root_3_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_5.r T5_4.r suffix8525 = some suffix8630 := by decide +kernel

private theorem ok_root_3_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_5.l T5_4.l suffix8630 = some suffix8634 := by decide +kernel

private theorem ok_root_3_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.l T4_5.l T5_4.r suffix8634 = some suffix8643 := by decide +kernel

private theorem ok_root_3_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.l suffix8643 = some suffix8785 := by decide +kernel

private theorem ok_root_3_5_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l suffix8786 = some suffix8819 := by decide +kernel

private theorem ok_root_3_5_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r suffix8819 = some suffix8850 := by decide +kernel

private theorem ok_root_3_5_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l suffix8850 = some suffix8883 := by decide +kernel

private theorem ok_root_3_5_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r suffix8883 = some suffix8916 := by decide +kernel

private theorem ok_root_3_5_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l suffix8916 = some suffix8945 := by decide +kernel

private theorem ok_root_3_5_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r suffix8945 = some suffix8971 := by decide +kernel

private theorem ok_root_3_5_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l suffix8971 = some suffix9004 := by decide +kernel

private theorem ok_root_3_5_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9004 = some suffix9037 := by decide +kernel

private theorem ok_root_3_5_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9037 = some suffix9070 := by decide +kernel

private theorem ok_root_3_5_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9070 = some suffix9103 := by decide +kernel

private theorem ok_root_3_5_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9103 = some suffix9136 := by decide +kernel

private theorem ok_root_3_5_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9136 = some suffix9169 := by decide +kernel

private theorem ok_root_3_5_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9169 = some suffix9200 := by decide +kernel

private theorem ok_root_3_5_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9200 = some suffix9233 := by decide +kernel

private theorem ok_root_3_5_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9233 = some suffix9266 := by decide +kernel

private theorem ok_root_3_5_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9266 = some suffix9299 := by decide +kernel

private theorem ok_root_3_5_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.l suffix9299 = some suffix9300 := by decide +kernel

private theorem ok_root_3_5_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.l T5_4.r.r suffix9300 = some suffix9301 := by decide +kernel

private theorem ok_root_3_5_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.l suffix9301 = some suffix9302 := by decide +kernel

private theorem ok_root_3_5_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_5.r.r T5_4.r.r suffix9302 = some suffix9303 := by decide +kernel

private theorem ok_root_3_5_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.l suffix9303 = some suffix9304 := by decide +kernel

private theorem ok_root_3_5_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.l T5_4.r.r suffix9304 = some suffix9305 := by decide +kernel

private theorem ok_root_3_5_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.l suffix9305 = some suffix9306 := by decide +kernel

private theorem ok_root_3_5_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9306 = some suffix9307 := by decide +kernel

private theorem ok_root_3_5_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9307 = some suffix9308 := by decide +kernel

private theorem ok_root_3_5_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9308 = some suffix9309 := by decide +kernel

private theorem ok_root_3_5_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9309 = some suffix9341 := by decide +kernel

private theorem ok_root_3_5_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9341 = some suffix9373 := by decide +kernel

private theorem ok_root_3_5_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9373 = some suffix9374 := by decide +kernel

private theorem ok_root_3_5_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9374 = some suffix9375 := by decide +kernel

private theorem ok_root_3_5_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9375 = some suffix9405 := by decide +kernel

private theorem ok_root_3_5_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9405 = some suffix9438 := by decide +kernel

private theorem ok_root_3_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.r suffix8785 = some suffix9438 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.l T3_3.l T4_5.r T5_4.r suffix8786 = some suffix9438
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9299)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_3_5_4_b19_b0
            · exact ok_root_3_5_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
            · exact ok_root_3_5_4_b19_b2
            · exact ok_root_3_5_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8945)
            · exact ok_root_3_5_4_b19_b4
            · exact ok_root_3_5_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
            · exact ok_root_3_5_4_b19_b6
            · exact ok_root_3_5_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
            · exact ok_root_3_5_4_b19_b8
            · exact ok_root_3_5_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_3_5_4_b19_b10
            · exact ok_root_3_5_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9200)
            · exact ok_root_3_5_4_b19_b12
            · exact ok_root_3_5_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_3_5_4_b19_b14
            · exact ok_root_3_5_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9307)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9300)
            · exact ok_root_3_5_4_b19_b16
            · exact ok_root_3_5_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9302)
            · exact ok_root_3_5_4_b19_b18
            · exact ok_root_3_5_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9304)
            · exact ok_root_3_5_4_b19_b20
            · exact ok_root_3_5_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9306)
            · exact ok_root_3_5_4_b19_b22
            · exact ok_root_3_5_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9308)
            · exact ok_root_3_5_4_b19_b24
            · exact ok_root_3_5_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9341)
            · exact ok_root_3_5_4_b19_b26
            · exact ok_root_3_5_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9374)
            · exact ok_root_3_5_4_b19_b28
            · exact ok_root_3_5_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9405)
            · exact ok_root_3_5_4_b19_b30
            · exact ok_root_3_5_4_b19_b31

private theorem ok_root_3_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_4.l suffix9438 = some suffix9438 := by decide +kernel

private theorem ok_root_3_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_4.r suffix9438 = some suffix9440 := by decide +kernel

private theorem ok_root_3_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_4.l suffix9440 = some suffix9446 := by decide +kernel

private theorem ok_root_3_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_4.r suffix9446 = some suffix9636 := by decide +kernel

private theorem ok_root_3_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_4.l suffix9636 = some suffix9637 := by decide +kernel

private theorem ok_root_3_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_4.r suffix9637 = some suffix9644 := by decide +kernel

private theorem ok_root_3_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.l suffix9644 = some suffix9651 := by decide +kernel

private theorem ok_root_3_5_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l suffix9652 = some suffix9653 := by decide +kernel

private theorem ok_root_3_5_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r suffix9653 = some suffix9686 := by decide +kernel

private theorem ok_root_3_5_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l suffix9686 = some suffix9719 := by decide +kernel

private theorem ok_root_3_5_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r suffix9719 = some suffix9752 := by decide +kernel

private theorem ok_root_3_5_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l suffix9752 = some suffix9753 := by decide +kernel

private theorem ok_root_3_5_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r suffix9753 = some suffix9785 := by decide +kernel

private theorem ok_root_3_5_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l suffix9785 = some suffix9816 := by decide +kernel

private theorem ok_root_3_5_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9816 = some suffix9849 := by decide +kernel

private theorem ok_root_3_5_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9849 = some suffix9850 := by decide +kernel

private theorem ok_root_3_5_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9850 = some suffix9851 := by decide +kernel

private theorem ok_root_3_5_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9851 = some suffix9852 := by decide +kernel

private theorem ok_root_3_5_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9852 = some suffix9877 := by decide +kernel

private theorem ok_root_3_5_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9877 = some suffix9878 := by decide +kernel

private theorem ok_root_3_5_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9878 = some suffix9879 := by decide +kernel

private theorem ok_root_3_5_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9879 = some suffix9880 := by decide +kernel

private theorem ok_root_3_5_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9880 = some suffix9907 := by decide +kernel

private theorem ok_root_3_5_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.l suffix9907 = some suffix9908 := by decide +kernel

private theorem ok_root_3_5_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_4.r.r suffix9908 = some suffix9909 := by decide +kernel

private theorem ok_root_3_5_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.l suffix9909 = some suffix9910 := by decide +kernel

private theorem ok_root_3_5_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_4.r.r suffix9910 = some suffix9936 := by decide +kernel

private theorem ok_root_3_5_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.l suffix9936 = some suffix9937 := by decide +kernel

private theorem ok_root_3_5_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_4.r.r suffix9937 = some suffix9938 := by decide +kernel

private theorem ok_root_3_5_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.l suffix9938 = some suffix9939 := by decide +kernel

private theorem ok_root_3_5_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_4.r.r suffix9939 = some suffix9971 := by decide +kernel

private theorem ok_root_3_5_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.l suffix9971 = some suffix9971 := by decide +kernel

private theorem ok_root_3_5_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_4.r.r suffix9971 = some suffix9972 := by decide +kernel

private theorem ok_root_3_5_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.l suffix9972 = some suffix9973 := by decide +kernel

private theorem ok_root_3_5_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_4.r.r suffix9973 = some suffix9974 := by decide +kernel

private theorem ok_root_3_5_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.l suffix9974 = some suffix9974 := by decide +kernel

private theorem ok_root_3_5_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_4.r.r suffix9974 = some suffix9975 := by decide +kernel

private theorem ok_root_3_5_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.l suffix9975 = some suffix9976 := by decide +kernel

private theorem ok_root_3_5_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_4.r.r suffix9976 = some suffix9977 := by decide +kernel

private theorem ok_root_3_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.r suffix9651 = some suffix9977 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.l T4_5.r T5_4.r suffix9652 = some suffix9977
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9907)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9849)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
            · exact ok_root_3_5_4_b27_b0
            · exact ok_root_3_5_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9719)
            · exact ok_root_3_5_4_b27_b2
            · exact ok_root_3_5_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9753)
            · exact ok_root_3_5_4_b27_b4
            · exact ok_root_3_5_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_3_5_4_b27_b6
            · exact ok_root_3_5_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9850)
            · exact ok_root_3_5_4_b27_b8
            · exact ok_root_3_5_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9852)
            · exact ok_root_3_5_4_b27_b10
            · exact ok_root_3_5_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
            · exact ok_root_3_5_4_b27_b12
            · exact ok_root_3_5_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
            · exact ok_root_3_5_4_b27_b14
            · exact ok_root_3_5_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9908)
            · exact ok_root_3_5_4_b27_b16
            · exact ok_root_3_5_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
            · exact ok_root_3_5_4_b27_b18
            · exact ok_root_3_5_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
            · exact ok_root_3_5_4_b27_b20
            · exact ok_root_3_5_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
            · exact ok_root_3_5_4_b27_b22
            · exact ok_root_3_5_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
            · exact ok_root_3_5_4_b27_b24
            · exact ok_root_3_5_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9973)
            · exact ok_root_3_5_4_b27_b26
            · exact ok_root_3_5_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
            · exact ok_root_3_5_4_b27_b28
            · exact ok_root_3_5_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_3_5_4_b27_b30
            · exact ok_root_3_5_4_b27_b31

private theorem ok_root_3_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_4.l suffix9977 = some suffix9977 := by decide +kernel

private theorem ok_root_3_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_4.r suffix9977 = some suffix9979 := by decide +kernel

private theorem ok_root_3_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_4.l suffix9979 = some suffix9980 := by decide +kernel

private theorem ok_root_3_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_4.r suffix9980 = some suffix10091 := by decide +kernel

private theorem ok_root_3_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_5.v).add T5_4.v) T1_1 T2_6 T3_3 T4_5 T5_4 suffix5590 = some suffix10091 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_5 T5_4 suffix5591 = some suffix10091
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5698)
            · exact ok_root_3_5_4_b0
            · exact ok_root_3_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
            · exact ok_root_3_5_4_b2
            · exact ok_root_3_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_3_5_4_b4
            · exact ok_root_3_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
            · exact ok_root_3_5_4_b6
            · exact ok_root_3_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7783)
            · exact ok_root_3_5_4_b8
            · exact ok_root_3_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
            · exact ok_root_3_5_4_b10
            · exact ok_root_3_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8520)
            · exact ok_root_3_5_4_b12
            · exact ok_root_3_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
            · exact ok_root_3_5_4_b14
            · exact ok_root_3_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
            · exact ok_root_3_5_4_b16
            · exact ok_root_3_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
            · exact ok_root_3_5_4_b18
            · exact ok_root_3_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
            · exact ok_root_3_5_4_b20
            · exact ok_root_3_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9446)
            · exact ok_root_3_5_4_b22
            · exact ok_root_3_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9637)
            · exact ok_root_3_5_4_b24
            · exact ok_root_3_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
            · exact ok_root_3_5_4_b26
            · exact ok_root_3_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9977)
            · exact ok_root_3_5_4_b28
            · exact ok_root_3_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9980)
            · exact ok_root_3_5_4_b30
            · exact ok_root_3_5_4_b31

private theorem ok_root_3_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_5.l suffix10092 = some suffix10109 := by decide +kernel

private theorem ok_root_3_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_5.r suffix10109 = some suffix10109 := by decide +kernel

private theorem ok_root_3_5_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10110 = some suffix10111 := by decide +kernel

private theorem ok_root_3_5_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10111 = some suffix10111 := by decide +kernel

private theorem ok_root_3_5_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10111 = some suffix10112 := by decide +kernel

private theorem ok_root_3_5_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10112 = some suffix10112 := by decide +kernel

private theorem ok_root_3_5_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10112 = some suffix10113 := by decide +kernel

private theorem ok_root_3_5_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10113 = some suffix10113 := by decide +kernel

private theorem ok_root_3_5_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10113 = some suffix10114 := by decide +kernel

private theorem ok_root_3_5_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10114 = some suffix10114 := by decide +kernel

private theorem ok_root_3_5_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10114 = some suffix10147 := by decide +kernel

private theorem ok_root_3_5_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10147 = some suffix10148 := by decide +kernel

private theorem ok_root_3_5_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10148 = some suffix10181 := by decide +kernel

private theorem ok_root_3_5_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.r suffix10181 = some suffix10182 := by decide +kernel

private theorem ok_root_3_5_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.l suffix10182 = some suffix10213 := by decide +kernel

private theorem ok_root_3_5_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.r suffix10213 = some suffix10214 := by decide +kernel

private theorem ok_root_3_5_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.l suffix10214 = some suffix10245 := by decide +kernel

private theorem ok_root_3_5_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.r suffix10245 = some suffix10246 := by decide +kernel

private theorem ok_root_3_5_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10246 = some suffix10247 := by decide +kernel

private theorem ok_root_3_5_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10247 = some suffix10248 := by decide +kernel

private theorem ok_root_3_5_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10248 = some suffix10249 := by decide +kernel

private theorem ok_root_3_5_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10249 = some suffix10250 := by decide +kernel

private theorem ok_root_3_5_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10250 = some suffix10251 := by decide +kernel

private theorem ok_root_3_5_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10251 = some suffix10251 := by decide +kernel

private theorem ok_root_3_5_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10251 = some suffix10252 := by decide +kernel

private theorem ok_root_3_5_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10252 = some suffix10253 := by decide +kernel

private theorem ok_root_3_5_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10253 = some suffix10286 := by decide +kernel

private theorem ok_root_3_5_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10286 = some suffix10287 := by decide +kernel

private theorem ok_root_3_5_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10287 = some suffix10320 := by decide +kernel

private theorem ok_root_3_5_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_5.r.r T5_5.l.r suffix10320 = some suffix10321 := by decide +kernel

private theorem ok_root_3_5_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.l suffix10321 = some suffix10354 := by decide +kernel

private theorem ok_root_3_5_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.l T5_5.l.r suffix10354 = some suffix10355 := by decide +kernel

private theorem ok_root_3_5_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.l suffix10355 = some suffix10388 := by decide +kernel

private theorem ok_root_3_5_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_5.r.r T5_5.l.r suffix10388 = some suffix10389 := by decide +kernel

private theorem ok_root_3_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.l suffix10109 = some suffix10389 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.l suffix10110 = some suffix10389
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10111)
            · exact ok_root_3_5_5_b2_b0
            · exact ok_root_3_5_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10112)
            · exact ok_root_3_5_5_b2_b2
            · exact ok_root_3_5_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
            · exact ok_root_3_5_5_b2_b4
            · exact ok_root_3_5_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
            · exact ok_root_3_5_5_b2_b6
            · exact ok_root_3_5_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10147)
            · exact ok_root_3_5_5_b2_b8
            · exact ok_root_3_5_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
            · exact ok_root_3_5_5_b2_b10
            · exact ok_root_3_5_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_3_5_5_b2_b12
            · exact ok_root_3_5_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10245)
            · exact ok_root_3_5_5_b2_b14
            · exact ok_root_3_5_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10247)
            · exact ok_root_3_5_5_b2_b16
            · exact ok_root_3_5_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
            · exact ok_root_3_5_5_b2_b18
            · exact ok_root_3_5_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
            · exact ok_root_3_5_5_b2_b20
            · exact ok_root_3_5_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_3_5_5_b2_b22
            · exact ok_root_3_5_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10286)
            · exact ok_root_3_5_5_b2_b24
            · exact ok_root_3_5_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10320)
            · exact ok_root_3_5_5_b2_b26
            · exact ok_root_3_5_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
            · exact ok_root_3_5_5_b2_b28
            · exact ok_root_3_5_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
            · exact ok_root_3_5_5_b2_b30
            · exact ok_root_3_5_5_b2_b31

private theorem ok_root_3_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_5.r T5_5.r suffix10389 = some suffix10390 := by decide +kernel

private theorem ok_root_3_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_5.l suffix10390 = some suffix10393 := by decide +kernel

private theorem ok_root_3_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_5.l T5_5.r suffix10393 = some suffix10393 := by decide +kernel

private theorem ok_root_3_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_5.l suffix10393 = some suffix10485 := by decide +kernel

private theorem ok_root_3_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_5.r T5_5.r suffix10485 = some suffix10486 := by decide +kernel

private theorem ok_root_3_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_5.l suffix10486 = some suffix10509 := by decide +kernel

private theorem ok_root_3_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_5.l T5_5.r suffix10509 = some suffix10510 := by decide +kernel

private theorem ok_root_3_5_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10511 = some suffix10544 := by decide +kernel

private theorem ok_root_3_5_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10544 = some suffix10545 := by decide +kernel

private theorem ok_root_3_5_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10545 = some suffix10574 := by decide +kernel

private theorem ok_root_3_5_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10574 = some suffix10575 := by decide +kernel

private theorem ok_root_3_5_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10575 = some suffix10608 := by decide +kernel

private theorem ok_root_3_5_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10608 = some suffix10609 := by decide +kernel

private theorem ok_root_3_5_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10609 = some suffix10642 := by decide +kernel

private theorem ok_root_3_5_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10642 = some suffix10643 := by decide +kernel

private theorem ok_root_3_5_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10643 = some suffix10644 := by decide +kernel

private theorem ok_root_3_5_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10644 = some suffix10645 := by decide +kernel

private theorem ok_root_3_5_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10645 = some suffix10646 := by decide +kernel

private theorem ok_root_3_5_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.r suffix10646 = some suffix10647 := by decide +kernel

private theorem ok_root_3_5_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.l suffix10647 = some suffix10648 := by decide +kernel

private theorem ok_root_3_5_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.r suffix10648 = some suffix10649 := by decide +kernel

private theorem ok_root_3_5_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.l suffix10649 = some suffix10650 := by decide +kernel

private theorem ok_root_3_5_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.r suffix10650 = some suffix10651 := by decide +kernel

private theorem ok_root_3_5_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.l suffix10651 = some suffix10684 := by decide +kernel

private theorem ok_root_3_5_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.r suffix10684 = some suffix10685 := by decide +kernel

private theorem ok_root_3_5_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.l suffix10685 = some suffix10718 := by decide +kernel

private theorem ok_root_3_5_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.r suffix10718 = some suffix10719 := by decide +kernel

private theorem ok_root_3_5_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.l suffix10719 = some suffix10752 := by decide +kernel

private theorem ok_root_3_5_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.r suffix10752 = some suffix10753 := by decide +kernel

private theorem ok_root_3_5_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.l suffix10753 = some suffix10786 := by decide +kernel

private theorem ok_root_3_5_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.r suffix10786 = some suffix10787 := by decide +kernel

private theorem ok_root_3_5_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.l suffix10787 = some suffix10818 := by decide +kernel

private theorem ok_root_3_5_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.r suffix10818 = some suffix10819 := by decide +kernel

private theorem ok_root_3_5_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.l suffix10819 = some suffix10848 := by decide +kernel

private theorem ok_root_3_5_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.r suffix10848 = some suffix10849 := by decide +kernel

private theorem ok_root_3_5_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.l suffix10849 = some suffix10850 := by decide +kernel

private theorem ok_root_3_5_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.r suffix10850 = some suffix10851 := by decide +kernel

private theorem ok_root_3_5_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.l suffix10851 = some suffix10884 := by decide +kernel

private theorem ok_root_3_5_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.r suffix10884 = some suffix10885 := by decide +kernel

private theorem ok_root_3_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_5.r T5_5.l suffix10510 = some suffix10885 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.r T3_3.l T4_5.r T5_5.l suffix10511 = some suffix10885
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10651)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10544)
            · exact ok_root_3_5_5_b10_b0
            · exact ok_root_3_5_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10574)
            · exact ok_root_3_5_5_b10_b2
            · exact ok_root_3_5_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10608)
            · exact ok_root_3_5_5_b10_b4
            · exact ok_root_3_5_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
            · exact ok_root_3_5_5_b10_b6
            · exact ok_root_3_5_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10644)
            · exact ok_root_3_5_5_b10_b8
            · exact ok_root_3_5_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10646)
            · exact ok_root_3_5_5_b10_b10
            · exact ok_root_3_5_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10648)
            · exact ok_root_3_5_5_b10_b12
            · exact ok_root_3_5_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10650)
            · exact ok_root_3_5_5_b10_b14
            · exact ok_root_3_5_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10684)
            · exact ok_root_3_5_5_b10_b16
            · exact ok_root_3_5_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10718)
            · exact ok_root_3_5_5_b10_b18
            · exact ok_root_3_5_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10752)
            · exact ok_root_3_5_5_b10_b20
            · exact ok_root_3_5_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10786)
            · exact ok_root_3_5_5_b10_b22
            · exact ok_root_3_5_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_3_5_5_b10_b24
            · exact ok_root_3_5_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10848)
            · exact ok_root_3_5_5_b10_b26
            · exact ok_root_3_5_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10850)
            · exact ok_root_3_5_5_b10_b28
            · exact ok_root_3_5_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10884)
            · exact ok_root_3_5_5_b10_b30
            · exact ok_root_3_5_5_b10_b31

private theorem ok_root_3_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_5.r T5_5.r suffix10885 = some suffix10886 := by decide +kernel

private theorem ok_root_3_5_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_5.l T5_5.l suffix10886 = some suffix10893 := by decide +kernel

private theorem ok_root_3_5_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_5.l T5_5.r suffix10893 = some suffix10894 := by decide +kernel

private theorem ok_root_3_5_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_5.r T5_5.l suffix10894 = some suffix11065 := by decide +kernel

private theorem ok_root_3_5_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_5.r T5_5.r suffix11065 = some suffix11066 := by decide +kernel

private theorem ok_root_3_5_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_5.l T5_5.l suffix11066 = some suffix11069 := by decide +kernel

private theorem ok_root_3_5_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_5.l T5_5.r suffix11069 = some suffix11069 := by decide +kernel

private theorem ok_root_3_5_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_5.l suffix11069 = some suffix11213 := by decide +kernel

private theorem ok_root_3_5_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_5.r T5_5.r suffix11213 = some suffix11214 := by decide +kernel

private theorem ok_root_3_5_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_5.l suffix11214 = some suffix11215 := by decide +kernel

private theorem ok_root_3_5_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_5.l T5_5.r suffix11215 = some suffix11215 := by decide +kernel

private theorem ok_root_3_5_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_5.l suffix11215 = some suffix11274 := by decide +kernel

private theorem ok_root_3_5_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_5.r T5_5.r suffix11274 = some suffix11275 := by decide +kernel

private theorem ok_root_3_5_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_5.l suffix11275 = some suffix11282 := by decide +kernel

private theorem ok_root_3_5_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_5.l T5_5.r suffix11282 = some suffix11282 := by decide +kernel

private theorem ok_root_3_5_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.l suffix11283 = some suffix11310 := by decide +kernel

private theorem ok_root_3_5_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.r suffix11310 = some suffix11311 := by decide +kernel

private theorem ok_root_3_5_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.l suffix11311 = some suffix11344 := by decide +kernel

private theorem ok_root_3_5_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.r suffix11344 = some suffix11362 := by decide +kernel

private theorem ok_root_3_5_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.l suffix11362 = some suffix11395 := by decide +kernel

private theorem ok_root_3_5_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.r suffix11395 = some suffix11396 := by decide +kernel

private theorem ok_root_3_5_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.l suffix11396 = some suffix11429 := by decide +kernel

private theorem ok_root_3_5_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.r suffix11429 = some suffix11461 := by decide +kernel

private theorem ok_root_3_5_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.l suffix11461 = some suffix11462 := by decide +kernel

private theorem ok_root_3_5_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.r suffix11462 = some suffix11463 := by decide +kernel

private theorem ok_root_3_5_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.l suffix11463 = some suffix11492 := by decide +kernel

private theorem ok_root_3_5_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.r suffix11492 = some suffix11503 := by decide +kernel

private theorem ok_root_3_5_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.l suffix11503 = some suffix11504 := by decide +kernel

private theorem ok_root_3_5_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.r suffix11504 = some suffix11505 := by decide +kernel

private theorem ok_root_3_5_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.l suffix11505 = some suffix11538 := by decide +kernel

private theorem ok_root_3_5_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.r suffix11538 = some suffix11570 := by decide +kernel

private theorem ok_root_3_5_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.l suffix11570 = some suffix11571 := by decide +kernel

private theorem ok_root_3_5_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.l T5_5.l.r suffix11571 = some suffix11571 := by decide +kernel

private theorem ok_root_3_5_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.l suffix11571 = some suffix11593 := by decide +kernel

private theorem ok_root_3_5_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_5.r.r T5_5.l.r suffix11593 = some suffix11594 := by decide +kernel

private theorem ok_root_3_5_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.l suffix11594 = some suffix11595 := by decide +kernel

private theorem ok_root_3_5_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.l T5_5.l.r suffix11595 = some suffix11596 := by decide +kernel

private theorem ok_root_3_5_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.l suffix11596 = some suffix11629 := by decide +kernel

private theorem ok_root_3_5_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_5.r.r T5_5.l.r suffix11629 = some suffix11630 := by decide +kernel

private theorem ok_root_3_5_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.l suffix11630 = some suffix11631 := by decide +kernel

private theorem ok_root_3_5_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.l T5_5.l.r suffix11631 = some suffix11631 := by decide +kernel

private theorem ok_root_3_5_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.l suffix11631 = some suffix11632 := by decide +kernel

private theorem ok_root_3_5_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_5.r.r T5_5.l.r suffix11632 = some suffix11633 := by decide +kernel

private theorem ok_root_3_5_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.l suffix11633 = some suffix11634 := by decide +kernel

private theorem ok_root_3_5_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.l T5_5.l.r suffix11634 = some suffix11635 := by decide +kernel

private theorem ok_root_3_5_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.l suffix11635 = some suffix11636 := by decide +kernel

private theorem ok_root_3_5_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_5.r.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_5.r.r T5_5.l.r suffix11636 = some suffix11637 := by decide +kernel

private theorem ok_root_3_5_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_5.l suffix11282 = some suffix11637 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.l T4_5.r T5_5.l suffix11283 = some suffix11637
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11310)
            · exact ok_root_3_5_5_b26_b0
            · exact ok_root_3_5_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11344)
            · exact ok_root_3_5_5_b26_b2
            · exact ok_root_3_5_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11395)
            · exact ok_root_3_5_5_b26_b4
            · exact ok_root_3_5_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11429)
            · exact ok_root_3_5_5_b26_b6
            · exact ok_root_3_5_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_3_5_5_b26_b8
            · exact ok_root_3_5_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11492)
            · exact ok_root_3_5_5_b26_b10
            · exact ok_root_3_5_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11504)
            · exact ok_root_3_5_5_b26_b12
            · exact ok_root_3_5_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11538)
            · exact ok_root_3_5_5_b26_b14
            · exact ok_root_3_5_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
            · exact ok_root_3_5_5_b26_b16
            · exact ok_root_3_5_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11593)
            · exact ok_root_3_5_5_b26_b18
            · exact ok_root_3_5_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11595)
            · exact ok_root_3_5_5_b26_b20
            · exact ok_root_3_5_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11629)
            · exact ok_root_3_5_5_b26_b22
            · exact ok_root_3_5_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11631)
            · exact ok_root_3_5_5_b26_b24
            · exact ok_root_3_5_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11632)
            · exact ok_root_3_5_5_b26_b26
            · exact ok_root_3_5_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11634)
            · exact ok_root_3_5_5_b26_b28
            · exact ok_root_3_5_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11636)
            · exact ok_root_3_5_5_b26_b30
            · exact ok_root_3_5_5_b26_b31

private theorem ok_root_3_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_5.r T5_5.r suffix11637 = some suffix11642 := by decide +kernel

private theorem ok_root_3_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_5.l suffix11642 = some suffix11643 := by decide +kernel

private theorem ok_root_3_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_5.l T5_5.r suffix11643 = some suffix11644 := by decide +kernel

private theorem ok_root_3_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_5.l suffix11644 = some suffix11847 := by decide +kernel

private theorem ok_root_3_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_5.r T5_5.r suffix11847 = some suffix11856 := by decide +kernel

private theorem ok_root_3_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_5.v).add T5_5.v) T1_1 T2_6 T3_3 T4_5 T5_5 suffix10091 = some suffix11856 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_5 T5_5 suffix10092 = some suffix11856
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11066)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
            · exact ok_root_3_5_5_b0
            · exact ok_root_3_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
            · exact ok_root_3_5_5_b2
            · exact ok_root_3_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10393)
            · exact ok_root_3_5_5_b4
            · exact ok_root_3_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
            · exact ok_root_3_5_5_b6
            · exact ok_root_3_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10509)
            · exact ok_root_3_5_5_b8
            · exact ok_root_3_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10885)
            · exact ok_root_3_5_5_b10
            · exact ok_root_3_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10893)
            · exact ok_root_3_5_5_b12
            · exact ok_root_3_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11065)
            · exact ok_root_3_5_5_b14
            · exact ok_root_3_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11275)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
            · exact ok_root_3_5_5_b16
            · exact ok_root_3_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11213)
            · exact ok_root_3_5_5_b18
            · exact ok_root_3_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11215)
            · exact ok_root_3_5_5_b20
            · exact ok_root_3_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
            · exact ok_root_3_5_5_b22
            · exact ok_root_3_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
            · exact ok_root_3_5_5_b24
            · exact ok_root_3_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11637)
            · exact ok_root_3_5_5_b26
            · exact ok_root_3_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11643)
            · exact ok_root_3_5_5_b28
            · exact ok_root_3_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11847)
            · exact ok_root_3_5_5_b30
            · exact ok_root_3_5_5_b31

private theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix11856 = some suffix11857 := by decide +kernel

private theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix5586 = some suffix11857 := by
  have h12 : allH [] run_root_3_5 suffix11857 = some suffix11857 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_6.v).add v.v) T1_1 T2_6 T3_3 T4_6 v

private theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_6_1 : run_root_3_6 T5_1 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix11857 = some suffix11857 := by decide +kernel

private theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix11857 = some suffix11859 := by decide +kernel

private theorem ok_root_3_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.l suffix11860 = some suffix11872 := by decide +kernel

private theorem ok_root_3_6_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix11873 = some suffix11874 := by decide +kernel

private theorem ok_root_3_6_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix11874 = some suffix11875 := by decide +kernel

private theorem ok_root_3_6_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix11875 = some suffix11875 := by decide +kernel

private theorem ok_root_3_6_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix11875 = some suffix11875 := by decide +kernel

private theorem ok_root_3_6_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix11875 = some suffix11876 := by decide +kernel

private theorem ok_root_3_6_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix11876 = some suffix11877 := by decide +kernel

private theorem ok_root_3_6_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l suffix11877 = some suffix11877 := by decide +kernel

private theorem ok_root_3_6_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r suffix11877 = some suffix11877 := by decide +kernel

private theorem ok_root_3_6_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l suffix11877 = some suffix11878 := by decide +kernel

private theorem ok_root_3_6_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r suffix11878 = some suffix11879 := by decide +kernel

private theorem ok_root_3_6_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l suffix11879 = some suffix11879 := by decide +kernel

private theorem ok_root_3_6_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r suffix11879 = some suffix11880 := by decide +kernel

private theorem ok_root_3_6_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l suffix11880 = some suffix11881 := by decide +kernel

private theorem ok_root_3_6_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r suffix11881 = some suffix11882 := by decide +kernel

private theorem ok_root_3_6_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l suffix11882 = some suffix11882 := by decide +kernel

private theorem ok_root_3_6_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r suffix11882 = some suffix11883 := by decide +kernel

private theorem ok_root_3_6_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix11883 = some suffix11916 := by decide +kernel

private theorem ok_root_3_6_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix11916 = some suffix11949 := by decide +kernel

private theorem ok_root_3_6_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix11949 = some suffix11950 := by decide +kernel

private theorem ok_root_3_6_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix11950 = some suffix11951 := by decide +kernel

private theorem ok_root_3_6_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix11951 = some suffix11976 := by decide +kernel

private theorem ok_root_3_6_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix11976 = some suffix12007 := by decide +kernel

private theorem ok_root_3_6_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l suffix12007 = some suffix12008 := by decide +kernel

private theorem ok_root_3_6_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r suffix12008 = some suffix12009 := by decide +kernel

private theorem ok_root_3_6_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l suffix12009 = some suffix12042 := by decide +kernel

private theorem ok_root_3_6_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r suffix12042 = some suffix12075 := by decide +kernel

private theorem ok_root_3_6_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l suffix12075 = some suffix12076 := by decide +kernel

private theorem ok_root_3_6_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r suffix12076 = some suffix12077 := by decide +kernel

private theorem ok_root_3_6_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l suffix12077 = some suffix12108 := by decide +kernel

private theorem ok_root_3_6_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r suffix12108 = some suffix12141 := by decide +kernel

private theorem ok_root_3_6_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l suffix12141 = some suffix12142 := by decide +kernel

private theorem ok_root_3_6_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r suffix12142 = some suffix12143 := by decide +kernel

private theorem ok_root_3_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.r suffix11872 = some suffix12143 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_3.l T4_6.l T5_4.r suffix11873 = some suffix12143
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11883)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
            · exact ok_root_3_6_4_b1_b0
            · exact ok_root_3_6_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
            · exact ok_root_3_6_4_b1_b2
            · exact ok_root_3_6_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
            · exact ok_root_3_6_4_b1_b4
            · exact ok_root_3_6_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
            · exact ok_root_3_6_4_b1_b6
            · exact ok_root_3_6_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
            · exact ok_root_3_6_4_b1_b8
            · exact ok_root_3_6_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11879)
            · exact ok_root_3_6_4_b1_b10
            · exact ok_root_3_6_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11881)
            · exact ok_root_3_6_4_b1_b12
            · exact ok_root_3_6_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11882)
            · exact ok_root_3_6_4_b1_b14
            · exact ok_root_3_6_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12009)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11916)
            · exact ok_root_3_6_4_b1_b16
            · exact ok_root_3_6_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11950)
            · exact ok_root_3_6_4_b1_b18
            · exact ok_root_3_6_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11976)
            · exact ok_root_3_6_4_b1_b20
            · exact ok_root_3_6_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12008)
            · exact ok_root_3_6_4_b1_b22
            · exact ok_root_3_6_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
            · exact ok_root_3_6_4_b1_b24
            · exact ok_root_3_6_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
            · exact ok_root_3_6_4_b1_b26
            · exact ok_root_3_6_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12108)
            · exact ok_root_3_6_4_b1_b28
            · exact ok_root_3_6_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
            · exact ok_root_3_6_4_b1_b30
            · exact ok_root_3_6_4_b1_b31

private theorem ok_root_3_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_4.l suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_3_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_4.r suffix12143 = some suffix12144 := by decide +kernel

private theorem ok_root_3_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_4.l suffix12144 = some suffix12146 := by decide +kernel

private theorem ok_root_3_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_4.r suffix12146 = some suffix12223 := by decide +kernel

private theorem ok_root_3_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_4.l suffix12223 = some suffix12223 := by decide +kernel

private theorem ok_root_3_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_4.r suffix12223 = some suffix12224 := by decide +kernel

private theorem ok_root_3_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_4.l suffix12224 = some suffix12225 := by decide +kernel

private theorem ok_root_3_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_4.r suffix12225 = some suffix12351 := by decide +kernel

private theorem ok_root_3_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_4.l suffix12351 = some suffix12351 := by decide +kernel

private theorem ok_root_3_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_4.r suffix12351 = some suffix12351 := by decide +kernel

private theorem ok_root_3_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_4.l suffix12351 = some suffix12351 := by decide +kernel

private theorem ok_root_3_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_4.r suffix12351 = some suffix12388 := by decide +kernel

private theorem ok_root_3_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_4.l suffix12388 = some suffix12388 := by decide +kernel

private theorem ok_root_3_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_4.r suffix12388 = some suffix12388 := by decide +kernel

private theorem ok_root_3_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_4.l suffix12388 = some suffix12426 := by decide +kernel

private theorem ok_root_3_6_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix12427 = some suffix12460 := by decide +kernel

private theorem ok_root_3_6_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix12460 = some suffix12491 := by decide +kernel

private theorem ok_root_3_6_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix12491 = some suffix12492 := by decide +kernel

private theorem ok_root_3_6_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix12492 = some suffix12493 := by decide +kernel

private theorem ok_root_3_6_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix12493 = some suffix12526 := by decide +kernel

private theorem ok_root_3_6_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix12526 = some suffix12559 := by decide +kernel

private theorem ok_root_3_6_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l suffix12559 = some suffix12560 := by decide +kernel

private theorem ok_root_3_6_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r suffix12560 = some suffix12561 := by decide +kernel

private theorem ok_root_3_6_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l suffix12561 = some suffix12594 := by decide +kernel

private theorem ok_root_3_6_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r suffix12594 = some suffix12627 := by decide +kernel

private theorem ok_root_3_6_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l suffix12627 = some suffix12628 := by decide +kernel

private theorem ok_root_3_6_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r suffix12628 = some suffix12629 := by decide +kernel

private theorem ok_root_3_6_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l suffix12629 = some suffix12662 := by decide +kernel

private theorem ok_root_3_6_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r suffix12662 = some suffix12695 := by decide +kernel

private theorem ok_root_3_6_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l suffix12695 = some suffix12696 := by decide +kernel

private theorem ok_root_3_6_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r suffix12696 = some suffix12697 := by decide +kernel

private theorem ok_root_3_6_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.l suffix12697 = some suffix12698 := by decide +kernel

private theorem ok_root_3_6_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_4.r.r suffix12698 = some suffix12699 := by decide +kernel

private theorem ok_root_3_6_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.l suffix12699 = some suffix12700 := by decide +kernel

private theorem ok_root_3_6_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_4.r.r suffix12700 = some suffix12701 := by decide +kernel

private theorem ok_root_3_6_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.l suffix12701 = some suffix12702 := by decide +kernel

private theorem ok_root_3_6_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_4.r.r suffix12702 = some suffix12703 := by decide +kernel

private theorem ok_root_3_6_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.l suffix12703 = some suffix12704 := by decide +kernel

private theorem ok_root_3_6_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_4.r.r suffix12704 = some suffix12705 := by decide +kernel

private theorem ok_root_3_6_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.l suffix12705 = some suffix12734 := by decide +kernel

private theorem ok_root_3_6_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_4.r.r suffix12734 = some suffix12765 := by decide +kernel

private theorem ok_root_3_6_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.l suffix12765 = some suffix12766 := by decide +kernel

private theorem ok_root_3_6_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_4.r.r suffix12766 = some suffix12767 := by decide +kernel

private theorem ok_root_3_6_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.l suffix12767 = some suffix12800 := by decide +kernel

private theorem ok_root_3_6_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_4.r.r suffix12800 = some suffix12833 := by decide +kernel

private theorem ok_root_3_6_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.l suffix12833 = some suffix12834 := by decide +kernel

private theorem ok_root_3_6_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.l.r T3_3.l.r T4_6.l.r T5_4.r.r suffix12834 = some suffix12835 := by decide +kernel

private theorem ok_root_3_6_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_4.r suffix12426 = some suffix12835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.l T3_3.l T4_6.l T5_4.r suffix12427 = some suffix12835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12697)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12561)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12460)
            · exact ok_root_3_6_4_b17_b0
            · exact ok_root_3_6_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12492)
            · exact ok_root_3_6_4_b17_b2
            · exact ok_root_3_6_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12526)
            · exact ok_root_3_6_4_b17_b4
            · exact ok_root_3_6_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
            · exact ok_root_3_6_4_b17_b6
            · exact ok_root_3_6_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12594)
            · exact ok_root_3_6_4_b17_b8
            · exact ok_root_3_6_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12628)
            · exact ok_root_3_6_4_b17_b10
            · exact ok_root_3_6_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12662)
            · exact ok_root_3_6_4_b17_b12
            · exact ok_root_3_6_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
            · exact ok_root_3_6_4_b17_b14
            · exact ok_root_3_6_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12698)
            · exact ok_root_3_6_4_b17_b16
            · exact ok_root_3_6_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12700)
            · exact ok_root_3_6_4_b17_b18
            · exact ok_root_3_6_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12702)
            · exact ok_root_3_6_4_b17_b20
            · exact ok_root_3_6_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12704)
            · exact ok_root_3_6_4_b17_b22
            · exact ok_root_3_6_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
            · exact ok_root_3_6_4_b17_b24
            · exact ok_root_3_6_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12766)
            · exact ok_root_3_6_4_b17_b26
            · exact ok_root_3_6_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12800)
            · exact ok_root_3_6_4_b17_b28
            · exact ok_root_3_6_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12834)
            · exact ok_root_3_6_4_b17_b30
            · exact ok_root_3_6_4_b17_b31

private theorem ok_root_3_6_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_4.l suffix12835 = some suffix12836 := by decide +kernel

private theorem ok_root_3_6_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_4.r suffix12836 = some suffix12837 := by decide +kernel

private theorem ok_root_3_6_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_4.l suffix12837 = some suffix12842 := by decide +kernel

private theorem ok_root_3_6_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_4.r suffix12842 = some suffix13014 := by decide +kernel

private theorem ok_root_3_6_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_4.l suffix13014 = some suffix13014 := by decide +kernel

private theorem ok_root_3_6_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_4.r suffix13014 = some suffix13015 := by decide +kernel

private theorem ok_root_3_6_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_4.l suffix13015 = some suffix13020 := by decide +kernel

private theorem ok_root_3_6_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_4.r.l suffix13021 = some suffix13041 := by decide +kernel

private theorem ok_root_3_6_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_4.r.r suffix13041 = some suffix13074 := by decide +kernel

private theorem ok_root_3_6_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_4.r.l suffix13074 = some suffix13075 := by decide +kernel

private theorem ok_root_3_6_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_4.r.r suffix13075 = some suffix13089 := by decide +kernel

private theorem ok_root_3_6_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_4.r.l suffix13089 = some suffix13116 := by decide +kernel

private theorem ok_root_3_6_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_4.r.r suffix13116 = some suffix13149 := by decide +kernel

private theorem ok_root_3_6_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_4.r.l suffix13149 = some suffix13150 := by decide +kernel

private theorem ok_root_3_6_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_4.r.r suffix13150 = some suffix13175 := by decide +kernel

private theorem ok_root_3_6_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_4.r.l suffix13175 = some suffix13176 := by decide +kernel

private theorem ok_root_3_6_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_4.r.r suffix13176 = some suffix13192 := by decide +kernel

private theorem ok_root_3_6_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_4.r.l suffix13192 = some suffix13192 := by decide +kernel

private theorem ok_root_3_6_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_4.r.r suffix13192 = some suffix13193 := by decide +kernel

private theorem ok_root_3_6_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_4.r.l suffix13193 = some suffix13194 := by decide +kernel

private theorem ok_root_3_6_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_4.r.r suffix13194 = some suffix13219 := by decide +kernel

private theorem ok_root_3_6_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_4.r.l suffix13219 = some suffix13219 := by decide +kernel

private theorem ok_root_3_6_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_4.r.r suffix13219 = some suffix13220 := by decide +kernel

private theorem ok_root_3_6_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_4.r.l suffix13220 = some suffix13221 := by decide +kernel

private theorem ok_root_3_6_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_4.r.r suffix13221 = some suffix13248 := by decide +kernel

private theorem ok_root_3_6_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_4.r.l suffix13248 = some suffix13249 := by decide +kernel

private theorem ok_root_3_6_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_4.r.r suffix13249 = some suffix13255 := by decide +kernel

private theorem ok_root_3_6_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_4.r.l suffix13255 = some suffix13256 := by decide +kernel

private theorem ok_root_3_6_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_4.r.r suffix13256 = some suffix13289 := by decide +kernel

private theorem ok_root_3_6_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_4.r.l suffix13289 = some suffix13290 := by decide +kernel

private theorem ok_root_3_6_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_4.r.r suffix13290 = some suffix13307 := by decide +kernel

private theorem ok_root_3_6_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_4.r.l suffix13307 = some suffix13308 := by decide +kernel

private theorem ok_root_3_6_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_4.r.r suffix13308 = some suffix13309 := by decide +kernel

private theorem ok_root_3_6_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_4.r.l suffix13309 = some suffix13309 := by decide +kernel

private theorem ok_root_3_6_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_4.r.r suffix13309 = some suffix13310 := by decide +kernel

private theorem ok_root_3_6_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_4.r.l suffix13310 = some suffix13311 := by decide +kernel

private theorem ok_root_3_6_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_4.r.r suffix13311 = some suffix13312 := by decide +kernel

private theorem ok_root_3_6_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_4.r.l suffix13312 = some suffix13312 := by decide +kernel

private theorem ok_root_3_6_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_4.r.r suffix13312 = some suffix13313 := by decide +kernel

private theorem ok_root_3_6_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_4.r suffix13020 = some suffix13313 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.l T4_6.l T5_4.r suffix13021 = some suffix13313
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13041)
            · exact ok_root_3_6_4_b25_b0
            · exact ok_root_3_6_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13075)
            · exact ok_root_3_6_4_b25_b2
            · exact ok_root_3_6_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13116)
            · exact ok_root_3_6_4_b25_b4
            · exact ok_root_3_6_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13150)
            · exact ok_root_3_6_4_b25_b6
            · exact ok_root_3_6_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13176)
            · exact ok_root_3_6_4_b25_b8
            · exact ok_root_3_6_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13192)
            · exact ok_root_3_6_4_b25_b10
            · exact ok_root_3_6_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13194)
            · exact ok_root_3_6_4_b25_b12
            · exact ok_root_3_6_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13219)
            · exact ok_root_3_6_4_b25_b14
            · exact ok_root_3_6_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13307)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13221)
            · exact ok_root_3_6_4_b25_b16
            · exact ok_root_3_6_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13249)
            · exact ok_root_3_6_4_b25_b18
            · exact ok_root_3_6_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13256)
            · exact ok_root_3_6_4_b25_b20
            · exact ok_root_3_6_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13290)
            · exact ok_root_3_6_4_b25_b22
            · exact ok_root_3_6_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13308)
            · exact ok_root_3_6_4_b25_b24
            · exact ok_root_3_6_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13309)
            · exact ok_root_3_6_4_b25_b26
            · exact ok_root_3_6_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
            · exact ok_root_3_6_4_b25_b28
            · exact ok_root_3_6_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
            · exact ok_root_3_6_4_b25_b30
            · exact ok_root_3_6_4_b25_b31

private theorem ok_root_3_6_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_4.l suffix13313 = some suffix13313 := by decide +kernel

private theorem ok_root_3_6_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_4.r suffix13313 = some suffix13316 := by decide +kernel

private theorem ok_root_3_6_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_6.l T5_4.l suffix13316 = some suffix13317 := by decide +kernel

private theorem ok_root_3_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_6.l T5_4.r suffix13317 = some suffix13475 := by decide +kernel

private theorem ok_root_3_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_4.l suffix13475 = some suffix13475 := by decide +kernel

private theorem ok_root_3_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_4.r suffix13475 = some suffix13479 := by decide +kernel

private theorem ok_root_3_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_6.v).add T5_4.v) T1_1 T2_6 T3_3 T4_6 T5_4 suffix11859 = some suffix13479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_6 T5_4 suffix11860 = some suffix13479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11872)
            · exact ok_root_3_6_4_b0
            · exact ok_root_3_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_3_6_4_b2
            · exact ok_root_3_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12146)
            · exact ok_root_3_6_4_b4
            · exact ok_root_3_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12223)
            · exact ok_root_3_6_4_b6
            · exact ok_root_3_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12225)
            · exact ok_root_3_6_4_b8
            · exact ok_root_3_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
            · exact ok_root_3_6_4_b10
            · exact ok_root_3_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
            · exact ok_root_3_6_4_b12
            · exact ok_root_3_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
            · exact ok_root_3_6_4_b14
            · exact ok_root_3_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12837)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12426)
            · exact ok_root_3_6_4_b16
            · exact ok_root_3_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12836)
            · exact ok_root_3_6_4_b18
            · exact ok_root_3_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12842)
            · exact ok_root_3_6_4_b20
            · exact ok_root_3_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13014)
            · exact ok_root_3_6_4_b22
            · exact ok_root_3_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13020)
            · exact ok_root_3_6_4_b24
            · exact ok_root_3_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13313)
            · exact ok_root_3_6_4_b26
            · exact ok_root_3_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13317)
            · exact ok_root_3_6_4_b28
            · exact ok_root_3_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13475)
            · exact ok_root_3_6_4_b30
            · exact ok_root_3_6_4_b31

private theorem ok_root_3_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_5.l suffix13480 = some suffix13561 := by decide +kernel

private theorem ok_root_3_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_6.l T5_5.r suffix13561 = some suffix13562 := by decide +kernel

private theorem ok_root_3_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_5.l suffix13562 = some suffix13563 := by decide +kernel

private theorem ok_root_3_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.l T4_6.r T5_5.r suffix13563 = some suffix13563 := by decide +kernel

private theorem ok_root_3_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_5.l suffix13563 = some suffix13603 := by decide +kernel

private theorem ok_root_3_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_6.l T5_5.r suffix13603 = some suffix13604 := by decide +kernel

private theorem ok_root_3_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_5.l suffix13604 = some suffix13605 := by decide +kernel

private theorem ok_root_3_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.l T3_3.r T4_6.r T5_5.r suffix13605 = some suffix13605 := by decide +kernel

private theorem ok_root_3_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_5.l suffix13605 = some suffix13739 := by decide +kernel

private theorem ok_root_3_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_6.l T5_5.r suffix13739 = some suffix13742 := by decide +kernel

private theorem ok_root_3_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_5.l suffix13742 = some suffix13743 := by decide +kernel

private theorem ok_root_3_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.l T4_6.r T5_5.r suffix13743 = some suffix13743 := by decide +kernel

private theorem ok_root_3_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_5.l suffix13743 = some suffix13840 := by decide +kernel

private theorem ok_root_3_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_6.l T5_5.r suffix13840 = some suffix13845 := by decide +kernel

private theorem ok_root_3_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_5.l suffix13845 = some suffix13846 := by decide +kernel

private theorem ok_root_3_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.l T2_6.r T3_3.r T4_6.r T5_5.r suffix13846 = some suffix13847 := by decide +kernel

private theorem ok_root_3_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_5.l suffix13847 = some suffix13975 := by decide +kernel

private theorem ok_root_3_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_6.l T5_5.r suffix13975 = some suffix13976 := by decide +kernel

private theorem ok_root_3_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_5.l suffix13976 = some suffix13977 := by decide +kernel

private theorem ok_root_3_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.l T4_6.r T5_5.r suffix13977 = some suffix13977 := by decide +kernel

private theorem ok_root_3_6_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_5.l suffix13977 = some suffix14104 := by decide +kernel

private theorem ok_root_3_6_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_6.l T5_5.r suffix14104 = some suffix14105 := by decide +kernel

private theorem ok_root_3_6_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_5.l suffix14105 = some suffix14106 := by decide +kernel

private theorem ok_root_3_6_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.l T3_3.r T4_6.r T5_5.r suffix14106 = some suffix14106 := by decide +kernel

private theorem ok_root_3_6_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.l suffix14107 = some suffix14140 := by decide +kernel

private theorem ok_root_3_6_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.r suffix14140 = some suffix14141 := by decide +kernel

private theorem ok_root_3_6_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.l suffix14141 = some suffix14142 := by decide +kernel

private theorem ok_root_3_6_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.r suffix14142 = some suffix14143 := by decide +kernel

private theorem ok_root_3_6_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.l suffix14143 = some suffix14176 := by decide +kernel

private theorem ok_root_3_6_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.r suffix14176 = some suffix14209 := by decide +kernel

private theorem ok_root_3_6_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.l suffix14209 = some suffix14210 := by decide +kernel

private theorem ok_root_3_6_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.r suffix14210 = some suffix14211 := by decide +kernel

private theorem ok_root_3_6_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.l suffix14211 = some suffix14235 := by decide +kernel

private theorem ok_root_3_6_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.r suffix14235 = some suffix14236 := by decide +kernel

private theorem ok_root_3_6_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.l suffix14236 = some suffix14237 := by decide +kernel

private theorem ok_root_3_6_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.r suffix14237 = some suffix14238 := by decide +kernel

private theorem ok_root_3_6_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.l suffix14238 = some suffix14271 := by decide +kernel

private theorem ok_root_3_6_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.r suffix14271 = some suffix14302 := by decide +kernel

private theorem ok_root_3_6_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.l suffix14302 = some suffix14303 := by decide +kernel

private theorem ok_root_3_6_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.r suffix14303 = some suffix14304 := by decide +kernel

private theorem ok_root_3_6_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.l suffix14304 = some suffix14329 := by decide +kernel

private theorem ok_root_3_6_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.l T5_5.l.r suffix14329 = some suffix14330 := by decide +kernel

private theorem ok_root_3_6_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.l suffix14330 = some suffix14331 := by decide +kernel

private theorem ok_root_3_6_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.l T4_6.l.r T5_5.l.r suffix14331 = some suffix14332 := by decide +kernel

private theorem ok_root_3_6_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.l suffix14332 = some suffix14365 := by decide +kernel

private theorem ok_root_3_6_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.l T5_5.l.r suffix14365 = some suffix14366 := by decide +kernel

private theorem ok_root_3_6_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.l suffix14366 = some suffix14395 := by decide +kernel

private theorem ok_root_3_6_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.l.r T4_6.l.r T5_5.l.r suffix14395 = some suffix14396 := by decide +kernel

private theorem ok_root_3_6_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.l suffix14396 = some suffix14397 := by decide +kernel

private theorem ok_root_3_6_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.l T5_5.l.r suffix14397 = some suffix14398 := by decide +kernel

private theorem ok_root_3_6_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.l suffix14398 = some suffix14399 := by decide +kernel

private theorem ok_root_3_6_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.l T4_6.l.r T5_5.l.r suffix14399 = some suffix14400 := by decide +kernel

private theorem ok_root_3_6_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.l suffix14400 = some suffix14429 := by decide +kernel

private theorem ok_root_3_6_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.l T5_5.l.r suffix14429 = some suffix14430 := by decide +kernel

private theorem ok_root_3_6_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.l suffix14430 = some suffix14443 := by decide +kernel

private theorem ok_root_3_6_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.l.r T4_6.l.r T5_5.l.r suffix14443 = some suffix14444 := by decide +kernel

private theorem ok_root_3_6_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.l suffix14106 = some suffix14444 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.l suffix14107 = some suffix14444
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14304)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14211)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14140)
            · exact ok_root_3_6_5_b24_b0
            · exact ok_root_3_6_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14142)
            · exact ok_root_3_6_5_b24_b2
            · exact ok_root_3_6_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14176)
            · exact ok_root_3_6_5_b24_b4
            · exact ok_root_3_6_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14210)
            · exact ok_root_3_6_5_b24_b6
            · exact ok_root_3_6_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14235)
            · exact ok_root_3_6_5_b24_b8
            · exact ok_root_3_6_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14237)
            · exact ok_root_3_6_5_b24_b10
            · exact ok_root_3_6_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14271)
            · exact ok_root_3_6_5_b24_b12
            · exact ok_root_3_6_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14303)
            · exact ok_root_3_6_5_b24_b14
            · exact ok_root_3_6_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14329)
            · exact ok_root_3_6_5_b24_b16
            · exact ok_root_3_6_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14331)
            · exact ok_root_3_6_5_b24_b18
            · exact ok_root_3_6_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14365)
            · exact ok_root_3_6_5_b24_b20
            · exact ok_root_3_6_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14395)
            · exact ok_root_3_6_5_b24_b22
            · exact ok_root_3_6_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14397)
            · exact ok_root_3_6_5_b24_b24
            · exact ok_root_3_6_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14399)
            · exact ok_root_3_6_5_b24_b26
            · exact ok_root_3_6_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14429)
            · exact ok_root_3_6_5_b24_b28
            · exact ok_root_3_6_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14443)
            · exact ok_root_3_6_5_b24_b30
            · exact ok_root_3_6_5_b24_b31

private theorem ok_root_3_6_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_6.l T5_5.r suffix14444 = some suffix14451 := by decide +kernel

private theorem ok_root_3_6_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_5.l suffix14451 = some suffix14452 := by decide +kernel

private theorem ok_root_3_6_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.l T4_6.r T5_5.r suffix14452 = some suffix14453 := by decide +kernel

private theorem ok_root_3_6_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.r.l T4_6.l.l T5_5.l.l suffix14454 = some suffix14487 := by decide +kernel

private theorem ok_root_3_6_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.r.l T4_6.l.l T5_5.l.r suffix14487 = some suffix14519 := by decide +kernel

private theorem ok_root_3_6_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.r.l T4_6.l.r T5_5.l.l suffix14519 = some suffix14552 := by decide +kernel

private theorem ok_root_3_6_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.r.l T4_6.l.r T5_5.l.r suffix14552 = some suffix14573 := by decide +kernel

private theorem ok_root_3_6_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.r.r T4_6.l.l T5_5.l.l suffix14573 = some suffix14606 := by decide +kernel

private theorem ok_root_3_6_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.r.r T4_6.l.l T5_5.l.r suffix14606 = some suffix14628 := by decide +kernel

private theorem ok_root_3_6_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.l T3_3.r.r T4_6.l.r T5_5.l.l suffix14628 = some suffix14629 := by decide +kernel

private theorem ok_root_3_6_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.l T3_3.r.r T4_6.l.r T5_5.l.r suffix14629 = some suffix14637 := by decide +kernel

private theorem ok_root_3_6_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.r.l T4_6.l.l T5_5.l.l suffix14637 = some suffix14670 := by decide +kernel

private theorem ok_root_3_6_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.r.l T4_6.l.l T5_5.l.r suffix14670 = some suffix14703 := by decide +kernel

private theorem ok_root_3_6_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.r.l T4_6.l.r T5_5.l.l suffix14703 = some suffix14704 := by decide +kernel

private theorem ok_root_3_6_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.r.l T4_6.l.r T5_5.l.r suffix14704 = some suffix14705 := by decide +kernel

private theorem ok_root_3_6_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.r.r T4_6.l.l T5_5.l.l suffix14705 = some suffix14725 := by decide +kernel

private theorem ok_root_3_6_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.r.r T4_6.l.l T5_5.l.r suffix14725 = some suffix14726 := by decide +kernel

private theorem ok_root_3_6_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.l T2_6.r.r T3_3.r.r T4_6.l.r T5_5.l.l suffix14726 = some suffix14727 := by decide +kernel

private theorem ok_root_3_6_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.l T2_6.r.r T3_3.r.r T4_6.l.r T5_5.l.r suffix14727 = some suffix14728 := by decide +kernel

private theorem ok_root_3_6_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.r.l T4_6.l.l T5_5.l.l suffix14728 = some suffix14761 := by decide +kernel

private theorem ok_root_3_6_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.r.l T4_6.l.l T5_5.l.r suffix14761 = some suffix14762 := by decide +kernel

private theorem ok_root_3_6_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.r.l T4_6.l.r T5_5.l.l suffix14762 = some suffix14763 := by decide +kernel

private theorem ok_root_3_6_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.r.l T4_6.l.r T5_5.l.r suffix14763 = some suffix14764 := by decide +kernel

private theorem ok_root_3_6_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.r.r T4_6.l.l T5_5.l.l suffix14764 = some suffix14765 := by decide +kernel

private theorem ok_root_3_6_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.r.r T4_6.l.l T5_5.l.r suffix14765 = some suffix14766 := by decide +kernel

private theorem ok_root_3_6_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.l T3_3.r.r T4_6.l.r T5_5.l.l suffix14766 = some suffix14767 := by decide +kernel

private theorem ok_root_3_6_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.l.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.l T3_3.r.r T4_6.l.r T5_5.l.r suffix14767 = some suffix14768 := by decide +kernel

private theorem ok_root_3_6_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.r.l T4_6.l.l T5_5.l.l suffix14768 = some suffix14800 := by decide +kernel

private theorem ok_root_3_6_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.r.l T4_6.l.l T5_5.l.r suffix14800 = some suffix14801 := by decide +kernel

private theorem ok_root_3_6_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.r.l T4_6.l.r T5_5.l.l suffix14801 = some suffix14823 := by decide +kernel

private theorem ok_root_3_6_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.r.l T4_6.l.r T5_5.l.r suffix14823 = some suffix14824 := by decide +kernel

private theorem ok_root_3_6_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.r.r T4_6.l.l T5_5.l.l suffix14824 = some suffix14825 := by decide +kernel

private theorem ok_root_3_6_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.r.r T4_6.l.l T5_5.l.r suffix14825 = some suffix14826 := by decide +kernel

private theorem ok_root_3_6_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_1.r.r T2_6.r.r T3_3.r.r T4_6.l.r T5_5.l.l suffix14826 = some suffix14827 := by decide +kernel

private theorem ok_root_3_6_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_6.r.r.v).add T3_3.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_1.r.r T2_6.r.r T3_3.r.r T4_6.l.r T5_5.l.r suffix14827 = some suffix14828 := by decide +kernel

private theorem ok_root_3_6_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_6.l T5_5.l suffix14453 = some suffix14828 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_6.r T3_3.r T4_6.l T5_5.l suffix14454 = some suffix14828
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14728)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14637)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14487)
            · exact ok_root_3_6_5_b28_b0
            · exact ok_root_3_6_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14552)
            · exact ok_root_3_6_5_b28_b2
            · exact ok_root_3_6_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14606)
            · exact ok_root_3_6_5_b28_b4
            · exact ok_root_3_6_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14629)
            · exact ok_root_3_6_5_b28_b6
            · exact ok_root_3_6_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14670)
            · exact ok_root_3_6_5_b28_b8
            · exact ok_root_3_6_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14704)
            · exact ok_root_3_6_5_b28_b10
            · exact ok_root_3_6_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14725)
            · exact ok_root_3_6_5_b28_b12
            · exact ok_root_3_6_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14727)
            · exact ok_root_3_6_5_b28_b14
            · exact ok_root_3_6_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14768)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14761)
            · exact ok_root_3_6_5_b28_b16
            · exact ok_root_3_6_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14763)
            · exact ok_root_3_6_5_b28_b18
            · exact ok_root_3_6_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14765)
            · exact ok_root_3_6_5_b28_b20
            · exact ok_root_3_6_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14767)
            · exact ok_root_3_6_5_b28_b22
            · exact ok_root_3_6_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14800)
            · exact ok_root_3_6_5_b28_b24
            · exact ok_root_3_6_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14823)
            · exact ok_root_3_6_5_b28_b26
            · exact ok_root_3_6_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14825)
            · exact ok_root_3_6_5_b28_b28
            · exact ok_root_3_6_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
            · exact ok_root_3_6_5_b28_b30
            · exact ok_root_3_6_5_b28_b31

private theorem ok_root_3_6_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_6.l T5_5.r suffix14828 = some suffix14845 := by decide +kernel

private theorem ok_root_3_6_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.l.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_5.l suffix14845 = some suffix14846 := by decide +kernel

private theorem ok_root_3_6_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_5.r.v) T1_1.r T2_6.r T3_3.r T4_6.r T5_5.r suffix14846 = some suffix14847 := by decide +kernel

private theorem ok_root_3_6_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_6.v).add T5_5.v) T1_1 T2_6 T3_3 T4_6 T5_5 suffix13479 = some suffix14847 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_3 T4_6 T5_5 suffix13480 = some suffix14847
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13847)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13605)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13561)
            · exact ok_root_3_6_5_b0
            · exact ok_root_3_6_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13563)
            · exact ok_root_3_6_5_b2
            · exact ok_root_3_6_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13603)
            · exact ok_root_3_6_5_b4
            · exact ok_root_3_6_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13605)
            · exact ok_root_3_6_5_b6
            · exact ok_root_3_6_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13739)
            · exact ok_root_3_6_5_b8
            · exact ok_root_3_6_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13743)
            · exact ok_root_3_6_5_b10
            · exact ok_root_3_6_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13840)
            · exact ok_root_3_6_5_b12
            · exact ok_root_3_6_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13846)
            · exact ok_root_3_6_5_b14
            · exact ok_root_3_6_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13975)
            · exact ok_root_3_6_5_b16
            · exact ok_root_3_6_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13977)
            · exact ok_root_3_6_5_b18
            · exact ok_root_3_6_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
            · exact ok_root_3_6_5_b20
            · exact ok_root_3_6_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14106)
            · exact ok_root_3_6_5_b22
            · exact ok_root_3_6_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14444)
            · exact ok_root_3_6_5_b24
            · exact ok_root_3_6_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14452)
            · exact ok_root_3_6_5_b26
            · exact ok_root_3_6_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14828)
            · exact ok_root_3_6_5_b28
            · exact ok_root_3_6_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14846)
            · exact ok_root_3_6_5_b30
            · exact ok_root_3_6_5_b31

private theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix14847 = some suffix14848 := by decide +kernel

private theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix14848 = some suffix14848 := by decide +kernel

private theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix14848 = some suffix14848 := by decide +kernel

private theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix14848 = some suffix14848 := by decide +kernel

private theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix14848 = some suffix14848 := by decide +kernel

private theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix14848 = some suffix14848 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix11857 = some suffix14848 := by
  have h12 : allH [] run_root_3_6 suffix14848 = some suffix14848 := rfl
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

private theorem ok_root_3_7 : run_root_3 T4_7 suffix14848 = some suffix14850 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix14850 = some suffix14850 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix14850 = some suffix14850 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix14850 = some suffix14851 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix14851 = some suffix14881 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix5557 = some suffix14881 := by
  have h12 : allH [] run_root_3 suffix14881 = some suffix14881 := rfl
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

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_6.v).add T3_4.v).add v.v) T1_1 T2_6 T3_4 v L5

private noncomputable def run_root_4_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_4.v).add T4_0.v).add v.v) T1_1 T2_6 T3_4 T4_0 v

private theorem ok_root_4_0_0 : run_root_4_0 T5_0 suffix14881 = some suffix14882 := by decide +kernel

private theorem ok_root_4_0_1 : run_root_4_0 T5_1 suffix14882 = some suffix14883 := by decide +kernel

private theorem ok_root_4_0_2 : run_root_4_0 T5_2 suffix14883 = some suffix15075 := by decide +kernel

private theorem ok_root_4_0_3 : run_root_4_0 T5_3 suffix15075 = some suffix15184 := by decide +kernel

private theorem ok_root_4_0_4 : run_root_4_0 T5_4 suffix15184 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_5 : run_root_4_0 T5_5 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_6 : run_root_4_0 T5_6 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_7 : run_root_4_0 T5_7 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_8 : run_root_4_0 T5_8 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_9 : run_root_4_0 T5_9 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_10 : run_root_4_0 T5_10 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0_11 : run_root_4_0 T5_11 suffix15186 = some suffix15186 := by decide +kernel

private theorem ok_root_4_0 : run_root_4 T4_0 suffix14881 = some suffix15186 := by
  have h12 : allH [] run_root_4_0 suffix15186 = some suffix15186 := rfl
  have h11 := prepend (f := run_root_4_0) ok_root_4_0_11 h12
  have h10 := prepend (f := run_root_4_0) ok_root_4_0_10 h11
  have h9 := prepend (f := run_root_4_0) ok_root_4_0_9 h10
  have h8 := prepend (f := run_root_4_0) ok_root_4_0_8 h9
  have h7 := prepend (f := run_root_4_0) ok_root_4_0_7 h8
  have h6 := prepend (f := run_root_4_0) ok_root_4_0_6 h7
  have h5 := prepend (f := run_root_4_0) ok_root_4_0_5 h6
  have h4 := prepend (f := run_root_4_0) ok_root_4_0_4 h5
  have h3 := prepend (f := run_root_4_0) ok_root_4_0_3 h4
  have h2 := prepend (f := run_root_4_0) ok_root_4_0_2 h3
  have h1 := prepend (f := run_root_4_0) ok_root_4_0_1 h2
  have h0 := prepend (f := run_root_4_0) ok_root_4_0_0 h1
  exact h0

private theorem ok_root_4_1 : run_root_4 T4_1 suffix15186 = some suffix15190 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix15190 = some suffix15192 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix15192 = some suffix15193 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix15193 = some suffix15194 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix15194 = some suffix15210 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix15210 = some suffix15263 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix15263 = some suffix15265 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix15265 = some suffix15265 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix15265 = some suffix15265 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix15265 = some suffix15269 := by decide +kernel

private noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_4.v).add T4_11.v).add v.v) T1_1 T2_6 T3_4 T4_11 v

private theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix15269 = some suffix15269 := by decide +kernel

private theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix15269 = some suffix15275 := by decide +kernel

private theorem ok_root_4_11_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_6.l T3_4.l T4_11.l T5_2.l suffix15276 = some suffix15339 := by decide +kernel

private theorem ok_root_4_11_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_6.l T3_4.l T4_11.l T5_2.r suffix15339 = some suffix15536 := by decide +kernel

private theorem ok_root_4_11_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_6.l T3_4.l T4_11.r T5_2.l suffix15536 = some suffix15681 := by decide +kernel

private theorem ok_root_4_11_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.l.l T4_11.r.l T5_2.r.l suffix15682 = some suffix15715 := by decide +kernel

private theorem ok_root_4_11_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.l.l T4_11.r.l T5_2.r.r suffix15715 = some suffix15741 := by decide +kernel

private theorem ok_root_4_11_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.l.l T4_11.r.r T5_2.r.l suffix15741 = some suffix15742 := by decide +kernel

private theorem ok_root_4_11_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.l.l T4_11.r.r T5_2.r.r suffix15742 = some suffix15743 := by decide +kernel

private theorem ok_root_4_11_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.l.r T4_11.r.l T5_2.r.l suffix15743 = some suffix15776 := by decide +kernel

private theorem ok_root_4_11_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.l.r T4_11.r.l T5_2.r.r suffix15776 = some suffix15809 := by decide +kernel

private theorem ok_root_4_11_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.l.r T4_11.r.r T5_2.r.l suffix15809 = some suffix15842 := by decide +kernel

private theorem ok_root_4_11_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.l.r T4_11.r.r T5_2.r.r suffix15842 = some suffix15873 := by decide +kernel

private theorem ok_root_4_11_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.l.l T4_11.r.l T5_2.r.l suffix15873 = some suffix15874 := by decide +kernel

private theorem ok_root_4_11_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.l.l T4_11.r.l T5_2.r.r suffix15874 = some suffix15875 := by decide +kernel

private theorem ok_root_4_11_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.l.l T4_11.r.r T5_2.r.l suffix15875 = some suffix15876 := by decide +kernel

private theorem ok_root_4_11_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.l.l T4_11.r.r T5_2.r.r suffix15876 = some suffix15877 := by decide +kernel

private theorem ok_root_4_11_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.l.r T4_11.r.l T5_2.r.l suffix15877 = some suffix15878 := by decide +kernel

private theorem ok_root_4_11_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.l.r T4_11.r.l T5_2.r.r suffix15878 = some suffix15879 := by decide +kernel

private theorem ok_root_4_11_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.l.r T4_11.r.r T5_2.r.l suffix15879 = some suffix15880 := by decide +kernel

private theorem ok_root_4_11_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.l.r T4_11.r.r T5_2.r.r suffix15880 = some suffix15881 := by decide +kernel

private theorem ok_root_4_11_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.l.l T4_11.r.l T5_2.r.l suffix15881 = some suffix15907 := by decide +kernel

private theorem ok_root_4_11_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.l.l T4_11.r.l T5_2.r.r suffix15907 = some suffix15931 := by decide +kernel

private theorem ok_root_4_11_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.l.l T4_11.r.r T5_2.r.l suffix15931 = some suffix15952 := by decide +kernel

private theorem ok_root_4_11_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.l.l T4_11.r.r T5_2.r.r suffix15952 = some suffix15973 := by decide +kernel

private theorem ok_root_4_11_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.l.r T4_11.r.l T5_2.r.l suffix15973 = some suffix16006 := by decide +kernel

private theorem ok_root_4_11_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.l.r T4_11.r.l T5_2.r.r suffix16006 = some suffix16039 := by decide +kernel

private theorem ok_root_4_11_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.l.r T4_11.r.r T5_2.r.l suffix16039 = some suffix16072 := by decide +kernel

private theorem ok_root_4_11_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.l.r T4_11.r.r T5_2.r.r suffix16072 = some suffix16105 := by decide +kernel

private theorem ok_root_4_11_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.l.l T4_11.r.l T5_2.r.l suffix16105 = some suffix16106 := by decide +kernel

private theorem ok_root_4_11_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.l.l T4_11.r.l T5_2.r.r suffix16106 = some suffix16107 := by decide +kernel

private theorem ok_root_4_11_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.l.l T4_11.r.r T5_2.r.l suffix16107 = some suffix16108 := by decide +kernel

private theorem ok_root_4_11_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.l.l T4_11.r.r T5_2.r.r suffix16108 = some suffix16109 := by decide +kernel

private theorem ok_root_4_11_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.l.r T4_11.r.l T5_2.r.l suffix16109 = some suffix16125 := by decide +kernel

private theorem ok_root_4_11_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.l.r T4_11.r.l T5_2.r.r suffix16125 = some suffix16140 := by decide +kernel

private theorem ok_root_4_11_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.l.r T4_11.r.r T5_2.r.l suffix16140 = some suffix16141 := by decide +kernel

private theorem ok_root_4_11_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.l.r T4_11.r.r T5_2.r.r suffix16141 = some suffix16142 := by decide +kernel

private theorem ok_root_4_11_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_6.l T3_4.l T4_11.r T5_2.r suffix15681 = some suffix16142 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_4.l T4_11.r T5_2.r suffix15682 = some suffix16142
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15881)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15715)
            · exact ok_root_4_11_2_b3_b0
            · exact ok_root_4_11_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15742)
            · exact ok_root_4_11_2_b3_b2
            · exact ok_root_4_11_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15776)
            · exact ok_root_4_11_2_b3_b4
            · exact ok_root_4_11_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15842)
            · exact ok_root_4_11_2_b3_b6
            · exact ok_root_4_11_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15874)
            · exact ok_root_4_11_2_b3_b8
            · exact ok_root_4_11_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15876)
            · exact ok_root_4_11_2_b3_b10
            · exact ok_root_4_11_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15878)
            · exact ok_root_4_11_2_b3_b12
            · exact ok_root_4_11_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15880)
            · exact ok_root_4_11_2_b3_b14
            · exact ok_root_4_11_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15907)
            · exact ok_root_4_11_2_b3_b16
            · exact ok_root_4_11_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15952)
            · exact ok_root_4_11_2_b3_b18
            · exact ok_root_4_11_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16006)
            · exact ok_root_4_11_2_b3_b20
            · exact ok_root_4_11_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16072)
            · exact ok_root_4_11_2_b3_b22
            · exact ok_root_4_11_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16106)
            · exact ok_root_4_11_2_b3_b24
            · exact ok_root_4_11_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16108)
            · exact ok_root_4_11_2_b3_b26
            · exact ok_root_4_11_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16125)
            · exact ok_root_4_11_2_b3_b28
            · exact ok_root_4_11_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16141)
            · exact ok_root_4_11_2_b3_b30
            · exact ok_root_4_11_2_b3_b31

private theorem ok_root_4_11_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_6.l T3_4.r T4_11.l T5_2.l suffix16142 = some suffix16182 := by decide +kernel

private theorem ok_root_4_11_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_6.l T3_4.r T4_11.l T5_2.r suffix16182 = some suffix16333 := by decide +kernel

private theorem ok_root_4_11_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_6.l T3_4.r T4_11.r T5_2.l suffix16333 = some suffix16445 := by decide +kernel

private theorem ok_root_4_11_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.r.l T4_11.r.l T5_2.r.l suffix16446 = some suffix16479 := by decide +kernel

private theorem ok_root_4_11_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.r.l T4_11.r.l T5_2.r.r suffix16479 = some suffix16512 := by decide +kernel

private theorem ok_root_4_11_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.r.l T4_11.r.r T5_2.r.l suffix16512 = some suffix16544 := by decide +kernel

private theorem ok_root_4_11_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.r.l T4_11.r.r T5_2.r.r suffix16544 = some suffix16577 := by decide +kernel

private theorem ok_root_4_11_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.r.r T4_11.r.l T5_2.r.l suffix16577 = some suffix16578 := by decide +kernel

private theorem ok_root_4_11_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.r.r T4_11.r.l T5_2.r.r suffix16578 = some suffix16579 := by decide +kernel

private theorem ok_root_4_11_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.l T3_4.r.r T4_11.r.r T5_2.r.l suffix16579 = some suffix16580 := by decide +kernel

private theorem ok_root_4_11_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.l T3_4.r.r T4_11.r.r T5_2.r.r suffix16580 = some suffix16581 := by decide +kernel

private theorem ok_root_4_11_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.r.l T4_11.r.l T5_2.r.l suffix16581 = some suffix16614 := by decide +kernel

private theorem ok_root_4_11_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.r.l T4_11.r.l T5_2.r.r suffix16614 = some suffix16615 := by decide +kernel

private theorem ok_root_4_11_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.r.l T4_11.r.r T5_2.r.l suffix16615 = some suffix16638 := by decide +kernel

private theorem ok_root_4_11_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.r.l T4_11.r.r T5_2.r.r suffix16638 = some suffix16639 := by decide +kernel

private theorem ok_root_4_11_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.r.r T4_11.r.l T5_2.r.l suffix16639 = some suffix16640 := by decide +kernel

private theorem ok_root_4_11_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.r.r T4_11.r.l T5_2.r.r suffix16640 = some suffix16641 := by decide +kernel

private theorem ok_root_4_11_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_6.l.r T3_4.r.r T4_11.r.r T5_2.r.l suffix16641 = some suffix16642 := by decide +kernel

private theorem ok_root_4_11_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_6.l.r T3_4.r.r T4_11.r.r T5_2.r.r suffix16642 = some suffix16643 := by decide +kernel

private theorem ok_root_4_11_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.r.l T4_11.r.l T5_2.r.l suffix16643 = some suffix16676 := by decide +kernel

private theorem ok_root_4_11_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.r.l T4_11.r.l T5_2.r.r suffix16676 = some suffix16709 := by decide +kernel

private theorem ok_root_4_11_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.r.l T4_11.r.r T5_2.r.l suffix16709 = some suffix16742 := by decide +kernel

private theorem ok_root_4_11_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.r.l T4_11.r.r T5_2.r.r suffix16742 = some suffix16775 := by decide +kernel

private theorem ok_root_4_11_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.r.r T4_11.r.l T5_2.r.l suffix16775 = some suffix16776 := by decide +kernel

private theorem ok_root_4_11_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.r.r T4_11.r.l T5_2.r.r suffix16776 = some suffix16777 := by decide +kernel

private theorem ok_root_4_11_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.l T3_4.r.r T4_11.r.r T5_2.r.l suffix16777 = some suffix16778 := by decide +kernel

private theorem ok_root_4_11_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.l T3_4.r.r T4_11.r.r T5_2.r.r suffix16778 = some suffix16779 := by decide +kernel

private theorem ok_root_4_11_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.r.l T4_11.r.l T5_2.r.l suffix16779 = some suffix16801 := by decide +kernel

private theorem ok_root_4_11_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.r.l T4_11.r.l T5_2.r.r suffix16801 = some suffix16828 := by decide +kernel

private theorem ok_root_4_11_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.r.l T4_11.r.r T5_2.r.l suffix16828 = some suffix16857 := by decide +kernel

private theorem ok_root_4_11_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.r.l T4_11.r.r T5_2.r.r suffix16857 = some suffix16858 := by decide +kernel

private theorem ok_root_4_11_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.r.r T4_11.r.l T5_2.r.l suffix16858 = some suffix16859 := by decide +kernel

private theorem ok_root_4_11_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.r.r T4_11.r.l T5_2.r.r suffix16859 = some suffix16860 := by decide +kernel

private theorem ok_root_4_11_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_6.l.r T3_4.r.r T4_11.r.r T5_2.r.l suffix16860 = some suffix16861 := by decide +kernel

private theorem ok_root_4_11_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_6.l.r T3_4.r.r T4_11.r.r T5_2.r.r suffix16861 = some suffix16862 := by decide +kernel

private theorem ok_root_4_11_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_6.l T3_4.r T4_11.r T5_2.r suffix16445 = some suffix16862 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_4.r T4_11.r T5_2.r suffix16446 = some suffix16862
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16643)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16479)
            · exact ok_root_4_11_2_b7_b0
            · exact ok_root_4_11_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16544)
            · exact ok_root_4_11_2_b7_b2
            · exact ok_root_4_11_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16578)
            · exact ok_root_4_11_2_b7_b4
            · exact ok_root_4_11_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16580)
            · exact ok_root_4_11_2_b7_b6
            · exact ok_root_4_11_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16614)
            · exact ok_root_4_11_2_b7_b8
            · exact ok_root_4_11_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16638)
            · exact ok_root_4_11_2_b7_b10
            · exact ok_root_4_11_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16640)
            · exact ok_root_4_11_2_b7_b12
            · exact ok_root_4_11_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16642)
            · exact ok_root_4_11_2_b7_b14
            · exact ok_root_4_11_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16779)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16775)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16676)
            · exact ok_root_4_11_2_b7_b16
            · exact ok_root_4_11_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16742)
            · exact ok_root_4_11_2_b7_b18
            · exact ok_root_4_11_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16776)
            · exact ok_root_4_11_2_b7_b20
            · exact ok_root_4_11_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16778)
            · exact ok_root_4_11_2_b7_b22
            · exact ok_root_4_11_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16801)
            · exact ok_root_4_11_2_b7_b24
            · exact ok_root_4_11_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16857)
            · exact ok_root_4_11_2_b7_b26
            · exact ok_root_4_11_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16859)
            · exact ok_root_4_11_2_b7_b28
            · exact ok_root_4_11_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16861)
            · exact ok_root_4_11_2_b7_b30
            · exact ok_root_4_11_2_b7_b31

private theorem ok_root_4_11_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_6.r T3_4.l T4_11.l T5_2.l suffix16862 = some suffix16863 := by decide +kernel

private theorem ok_root_4_11_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_6.r T3_4.l T4_11.l T5_2.r suffix16863 = some suffix16864 := by decide +kernel

private theorem ok_root_4_11_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_6.r T3_4.l T4_11.r T5_2.l suffix16864 = some suffix16865 := by decide +kernel

private theorem ok_root_4_11_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_6.r T3_4.l T4_11.r T5_2.r suffix16865 = some suffix16866 := by decide +kernel

private theorem ok_root_4_11_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_6.r T3_4.r T4_11.l T5_2.l suffix16866 = some suffix16867 := by decide +kernel

private theorem ok_root_4_11_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_6.r T3_4.r T4_11.l T5_2.r suffix16867 = some suffix16868 := by decide +kernel

private theorem ok_root_4_11_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_6.r T3_4.r T4_11.r T5_2.l suffix16868 = some suffix16869 := by decide +kernel

private theorem ok_root_4_11_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_6.r T3_4.r T4_11.r T5_2.r suffix16869 = some suffix16870 := by decide +kernel

private theorem ok_root_4_11_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_6.l T3_4.l T4_11.l T5_2.l suffix16870 = some suffix16871 := by decide +kernel

private theorem ok_root_4_11_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_6.l T3_4.l T4_11.l T5_2.r suffix16871 = some suffix16874 := by decide +kernel

private theorem ok_root_4_11_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_6.l T3_4.l T4_11.r T5_2.l suffix16874 = some suffix16880 := by decide +kernel

private theorem ok_root_4_11_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_6.l T3_4.l T4_11.r T5_2.r suffix16880 = some suffix16985 := by decide +kernel

private theorem ok_root_4_11_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_6.l T3_4.r T4_11.l T5_2.l suffix16985 = some suffix16985 := by decide +kernel

private theorem ok_root_4_11_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_6.l T3_4.r T4_11.l T5_2.r suffix16985 = some suffix16989 := by decide +kernel

private theorem ok_root_4_11_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_6.l T3_4.r T4_11.r T5_2.l suffix16989 = some suffix16993 := by decide +kernel

private theorem ok_root_4_11_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_6.l T3_4.r T4_11.r T5_2.r suffix16993 = some suffix17126 := by decide +kernel

private theorem ok_root_4_11_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_6.r T3_4.l T4_11.l T5_2.l suffix17126 = some suffix17126 := by decide +kernel

private theorem ok_root_4_11_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_6.r T3_4.l T4_11.l T5_2.r suffix17126 = some suffix17126 := by decide +kernel

private theorem ok_root_4_11_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_6.r T3_4.l T4_11.r T5_2.l suffix17126 = some suffix17127 := by decide +kernel

private theorem ok_root_4_11_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_6.r T3_4.l T4_11.r T5_2.r suffix17127 = some suffix17128 := by decide +kernel

private theorem ok_root_4_11_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_6.r T3_4.r T4_11.l T5_2.l suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_4_11_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_6.r T3_4.r T4_11.l T5_2.r suffix17128 = some suffix17128 := by decide +kernel

private theorem ok_root_4_11_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_6.r T3_4.r T4_11.r T5_2.l suffix17128 = some suffix17129 := by decide +kernel

private theorem ok_root_4_11_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_6.r T3_4.r T4_11.r T5_2.r suffix17129 = some suffix17133 := by decide +kernel

private theorem ok_root_4_11_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_4.v).add T4_11.v).add T5_2.v) T1_1 T2_6 T3_4 T4_11 T5_2 suffix15275 = some suffix17133 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_4 T4_11 T5_2 suffix15276 = some suffix17133
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16870)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15339)
            · exact ok_root_4_11_2_b0
            · exact ok_root_4_11_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15681)
            · exact ok_root_4_11_2_b2
            · exact ok_root_4_11_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16182)
            · exact ok_root_4_11_2_b4
            · exact ok_root_4_11_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16445)
            · exact ok_root_4_11_2_b6
            · exact ok_root_4_11_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16863)
            · exact ok_root_4_11_2_b8
            · exact ok_root_4_11_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16865)
            · exact ok_root_4_11_2_b10
            · exact ok_root_4_11_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16867)
            · exact ok_root_4_11_2_b12
            · exact ok_root_4_11_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16869)
            · exact ok_root_4_11_2_b14
            · exact ok_root_4_11_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16985)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16871)
            · exact ok_root_4_11_2_b16
            · exact ok_root_4_11_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16880)
            · exact ok_root_4_11_2_b18
            · exact ok_root_4_11_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16985)
            · exact ok_root_4_11_2_b20
            · exact ok_root_4_11_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16993)
            · exact ok_root_4_11_2_b22
            · exact ok_root_4_11_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
            · exact ok_root_4_11_2_b24
            · exact ok_root_4_11_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17127)
            · exact ok_root_4_11_2_b26
            · exact ok_root_4_11_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17128)
            · exact ok_root_4_11_2_b28
            · exact ok_root_4_11_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17129)
            · exact ok_root_4_11_2_b30
            · exact ok_root_4_11_2_b31

private theorem ok_root_4_11_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_6.l T3_4.l T4_11.l T5_3.l suffix17134 = some suffix17171 := by decide +kernel

private theorem ok_root_4_11_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_6.l T3_4.l T4_11.l T5_3.r suffix17171 = some suffix17171 := by decide +kernel

private theorem ok_root_4_11_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_6.l T3_4.l T4_11.r T5_3.l suffix17171 = some suffix17298 := by decide +kernel

private theorem ok_root_4_11_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_6.l T3_4.l T4_11.r T5_3.r suffix17298 = some suffix17300 := by decide +kernel

private theorem ok_root_4_11_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_6.l T3_4.r T4_11.l T5_3.l suffix17300 = some suffix17360 := by decide +kernel

private theorem ok_root_4_11_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_6.l T3_4.r T4_11.l T5_3.r suffix17360 = some suffix17361 := by decide +kernel

private theorem ok_root_4_11_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_6.l T3_4.r T4_11.r T5_3.l suffix17361 = some suffix17602 := by decide +kernel

private theorem ok_root_4_11_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_6.l T3_4.r T4_11.r T5_3.r suffix17602 = some suffix17610 := by decide +kernel

private theorem ok_root_4_11_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_6.r T3_4.l T4_11.l T5_3.l suffix17610 = some suffix17610 := by decide +kernel

private theorem ok_root_4_11_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_6.r T3_4.l T4_11.l T5_3.r suffix17610 = some suffix17610 := by decide +kernel

private theorem ok_root_4_11_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_6.r T3_4.l T4_11.r T5_3.l suffix17610 = some suffix17611 := by decide +kernel

private theorem ok_root_4_11_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_6.r T3_4.l T4_11.r T5_3.r suffix17611 = some suffix17611 := by decide +kernel

private theorem ok_root_4_11_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_6.r T3_4.r T4_11.l T5_3.l suffix17611 = some suffix17612 := by decide +kernel

private theorem ok_root_4_11_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_6.r T3_4.r T4_11.l T5_3.r suffix17612 = some suffix17612 := by decide +kernel

private theorem ok_root_4_11_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_6.r T3_4.r T4_11.r T5_3.l suffix17612 = some suffix17613 := by decide +kernel

private theorem ok_root_4_11_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_6.r T3_4.r T4_11.r T5_3.r suffix17613 = some suffix17613 := by decide +kernel

private theorem ok_root_4_11_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_6.l T3_4.l T4_11.l T5_3.l suffix17613 = some suffix17615 := by decide +kernel

private theorem ok_root_4_11_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_6.l T3_4.l T4_11.l T5_3.r suffix17615 = some suffix17615 := by decide +kernel

private theorem ok_root_4_11_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_6.l T3_4.l T4_11.r T5_3.l suffix17615 = some suffix17668 := by decide +kernel

private theorem ok_root_4_11_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_6.l T3_4.l T4_11.r T5_3.r suffix17668 = some suffix17669 := by decide +kernel

private theorem ok_root_4_11_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_6.l T3_4.r T4_11.l T5_3.l suffix17669 = some suffix17672 := by decide +kernel

private theorem ok_root_4_11_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_6.l T3_4.r T4_11.l T5_3.r suffix17672 = some suffix17672 := by decide +kernel

private theorem ok_root_4_11_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_6.l T3_4.r T4_11.r T5_3.l suffix17672 = some suffix17780 := by decide +kernel

private theorem ok_root_4_11_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_6.l T3_4.r T4_11.r T5_3.r suffix17780 = some suffix17788 := by decide +kernel

private theorem ok_root_4_11_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_6.r T3_4.l T4_11.l T5_3.l suffix17788 = some suffix17788 := by decide +kernel

private theorem ok_root_4_11_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_6.r T3_4.l T4_11.l T5_3.r suffix17788 = some suffix17788 := by decide +kernel

private theorem ok_root_4_11_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_6.r T3_4.l T4_11.r T5_3.l suffix17788 = some suffix17789 := by decide +kernel

private theorem ok_root_4_11_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_6.r T3_4.l T4_11.r T5_3.r suffix17789 = some suffix17789 := by decide +kernel

private theorem ok_root_4_11_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_6.r T3_4.r T4_11.l T5_3.l suffix17789 = some suffix17789 := by decide +kernel

private theorem ok_root_4_11_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_6.r T3_4.r T4_11.l T5_3.r suffix17789 = some suffix17789 := by decide +kernel

private theorem ok_root_4_11_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_6.r T3_4.r T4_11.r T5_3.l suffix17789 = some suffix17792 := by decide +kernel

private theorem ok_root_4_11_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_6.r T3_4.r T4_11.r T5_3.r suffix17792 = some suffix17793 := by decide +kernel

private theorem ok_root_4_11_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_4.v).add T4_11.v).add T5_3.v) T1_1 T2_6 T3_4 T4_11 T5_3 suffix17133 = some suffix17793 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_4 T4_11 T5_3 suffix17134 = some suffix17793
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17613)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17171)
            · exact ok_root_4_11_3_b0
            · exact ok_root_4_11_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17298)
            · exact ok_root_4_11_3_b2
            · exact ok_root_4_11_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17360)
            · exact ok_root_4_11_3_b4
            · exact ok_root_4_11_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17602)
            · exact ok_root_4_11_3_b6
            · exact ok_root_4_11_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17610)
            · exact ok_root_4_11_3_b8
            · exact ok_root_4_11_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17611)
            · exact ok_root_4_11_3_b10
            · exact ok_root_4_11_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17612)
            · exact ok_root_4_11_3_b12
            · exact ok_root_4_11_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17613)
            · exact ok_root_4_11_3_b14
            · exact ok_root_4_11_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17788)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17615)
            · exact ok_root_4_11_3_b16
            · exact ok_root_4_11_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17668)
            · exact ok_root_4_11_3_b18
            · exact ok_root_4_11_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17672)
            · exact ok_root_4_11_3_b20
            · exact ok_root_4_11_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17780)
            · exact ok_root_4_11_3_b22
            · exact ok_root_4_11_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17788)
            · exact ok_root_4_11_3_b24
            · exact ok_root_4_11_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
            · exact ok_root_4_11_3_b26
            · exact ok_root_4_11_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
            · exact ok_root_4_11_3_b28
            · exact ok_root_4_11_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17792)
            · exact ok_root_4_11_3_b30
            · exact ok_root_4_11_3_b31

private theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix17793 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_8 : run_root_4_11 T5_8 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_9 : run_root_4_11 T5_9 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_10 : run_root_4_11 T5_10 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11_11 : run_root_4_11 T5_11 suffix17794 = some suffix17794 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix15269 = some suffix17794 := by
  have h12 : allH [] run_root_4_11 suffix17794 = some suffix17794 := rfl
  have h11 := prepend (f := run_root_4_11) ok_root_4_11_11 h12
  have h10 := prepend (f := run_root_4_11) ok_root_4_11_10 h11
  have h9 := prepend (f := run_root_4_11) ok_root_4_11_9 h10
  have h8 := prepend (f := run_root_4_11) ok_root_4_11_8 h9
  have h7 := prepend (f := run_root_4_11) ok_root_4_11_7 h8
  have h6 := prepend (f := run_root_4_11) ok_root_4_11_6 h7
  have h5 := prepend (f := run_root_4_11) ok_root_4_11_5 h6
  have h4 := prepend (f := run_root_4_11) ok_root_4_11_4 h5
  have h3 := prepend (f := run_root_4_11) ok_root_4_11_3 h4
  have h2 := prepend (f := run_root_4_11) ok_root_4_11_2 h3
  have h1 := prepend (f := run_root_4_11) ok_root_4_11_1 h2
  have h0 := prepend (f := run_root_4_11) ok_root_4_11_0 h1
  exact h0

private theorem ok_root_4 : run_root T3_4 suffix14881 = some suffix17794 := by
  have h12 : allH [] run_root_4 suffix17794 = some suffix17794 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

private theorem ok_root_5 : run_root T3_5 suffix17794 = some suffix17852 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix17852 = some suffix17858 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix17858 = some suffix17861 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix17861 = some suffix17864 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix17864 = some suffix17877 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix17877 = some suffix17934 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix17934 = some suffix17953 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_6.v) T1_1 T2_6 L3 L4 L5 suffix0 = some suffix17953 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_6 L3 L4 L5 hs_1_6 = true := by
  rw [Replay01_06.original]
  exact Replay01_06.checked
#print axioms sub2_1_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
