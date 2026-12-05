import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_6.v).add v.v) T1_5 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add v.v) T1_5 T2_6 T3_1 v L5

private noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_0.v).add v.v) T1_5 T2_6 T3_1 T4_0 v

private theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix31 = some suffix31 := by decide +kernel

private theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix31 = some suffix32 := by decide +kernel

private theorem ok_root_1_0_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_2.l suffix33 = some suffix34 := by decide +kernel

private theorem ok_root_1_0_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_2.r suffix34 = some suffix131 := by decide +kernel

private theorem ok_root_1_0_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_2.l suffix131 = some suffix132 := by decide +kernel

private theorem ok_root_1_0_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_2.r suffix132 = some suffix305 := by decide +kernel

private theorem ok_root_1_0_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_2.l suffix305 = some suffix306 := by decide +kernel

private theorem ok_root_1_0_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_2.r suffix306 = some suffix385 := by decide +kernel

private theorem ok_root_1_0_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_2.l suffix385 = some suffix386 := by decide +kernel

private theorem ok_root_1_0_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_2.r suffix386 = some suffix569 := by decide +kernel

private theorem ok_root_1_0_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_2.l suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_1_0_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_2.r suffix570 = some suffix618 := by decide +kernel

private theorem ok_root_1_0_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_2.l suffix618 = some suffix619 := by decide +kernel

private theorem ok_root_1_0_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_2.r suffix619 = some suffix738 := by decide +kernel

private theorem ok_root_1_0_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_2.l suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_1_0_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_2.r suffix739 = some suffix776 := by decide +kernel

private theorem ok_root_1_0_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_2.l suffix776 = some suffix777 := by decide +kernel

private theorem ok_root_1_0_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_2.r suffix777 = some suffix906 := by decide +kernel

private theorem ok_root_1_0_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_2.l suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_1_0_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_2.r suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_1_0_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_2.l suffix906 = some suffix906 := by decide +kernel

private theorem ok_root_1_0_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_2.r suffix906 = some suffix907 := by decide +kernel

private theorem ok_root_1_0_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_2.l suffix907 = some suffix907 := by decide +kernel

private theorem ok_root_1_0_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_2.r suffix907 = some suffix907 := by decide +kernel

private theorem ok_root_1_0_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_2.l suffix907 = some suffix907 := by decide +kernel

private theorem ok_root_1_0_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_2.r suffix907 = some suffix908 := by decide +kernel

private theorem ok_root_1_0_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_2.l suffix908 = some suffix908 := by decide +kernel

private theorem ok_root_1_0_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_2.r suffix908 = some suffix909 := by decide +kernel

private theorem ok_root_1_0_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_2.l suffix909 = some suffix909 := by decide +kernel

private theorem ok_root_1_0_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_2.r suffix909 = some suffix910 := by decide +kernel

private theorem ok_root_1_0_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_2.l suffix910 = some suffix910 := by decide +kernel

private theorem ok_root_1_0_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_2.r suffix910 = some suffix911 := by decide +kernel

private theorem ok_root_1_0_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_2.l suffix911 = some suffix911 := by decide +kernel

private theorem ok_root_1_0_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_2.r suffix911 = some suffix913 := by decide +kernel

private theorem ok_root_1_0_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_0.v).add T5_2.v) T1_5 T2_6 T3_1 T4_0 T5_2 suffix32 = some suffix913 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_6 T3_1 T4_0 T5_2 suffix33 = some suffix913
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix34)
            · exact ok_root_1_0_2_b0
            · exact ok_root_1_0_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
            · exact ok_root_1_0_2_b2
            · exact ok_root_1_0_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
            · exact ok_root_1_0_2_b4
            · exact ok_root_1_0_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
            · exact ok_root_1_0_2_b6
            · exact ok_root_1_0_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_1_0_2_b8
            · exact ok_root_1_0_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_1_0_2_b10
            · exact ok_root_1_0_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_1_0_2_b12
            · exact ok_root_1_0_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_1_0_2_b14
            · exact ok_root_1_0_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_0_2_b16
            · exact ok_root_1_0_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_0_2_b18
            · exact ok_root_1_0_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
            · exact ok_root_1_0_2_b20
            · exact ok_root_1_0_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
            · exact ok_root_1_0_2_b22
            · exact ok_root_1_0_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_1_0_2_b24
            · exact ok_root_1_0_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
            · exact ok_root_1_0_2_b26
            · exact ok_root_1_0_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_1_0_2_b28
            · exact ok_root_1_0_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
            · exact ok_root_1_0_2_b30
            · exact ok_root_1_0_2_b31

private theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_3.l suffix914 = some suffix1071 := by decide +kernel

private theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_3.r suffix1071 = some suffix1150 := by decide +kernel

private theorem ok_root_1_0_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_1_0_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r suffix1152 = some suffix1153 := by decide +kernel

private theorem ok_root_1_0_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l suffix1153 = some suffix1154 := by decide +kernel

private theorem ok_root_1_0_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r suffix1154 = some suffix1155 := by decide +kernel

private theorem ok_root_1_0_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l suffix1155 = some suffix1188 := by decide +kernel

private theorem ok_root_1_0_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r suffix1188 = some suffix1221 := by decide +kernel

private theorem ok_root_1_0_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l suffix1221 = some suffix1251 := by decide +kernel

private theorem ok_root_1_0_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r suffix1251 = some suffix1284 := by decide +kernel

private theorem ok_root_1_0_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l suffix1284 = some suffix1285 := by decide +kernel

private theorem ok_root_1_0_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r suffix1285 = some suffix1286 := by decide +kernel

private theorem ok_root_1_0_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_1_0_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r suffix1287 = some suffix1288 := by decide +kernel

private theorem ok_root_1_0_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l suffix1288 = some suffix1321 := by decide +kernel

private theorem ok_root_1_0_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r suffix1321 = some suffix1354 := by decide +kernel

private theorem ok_root_1_0_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l suffix1354 = some suffix1387 := by decide +kernel

private theorem ok_root_1_0_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r suffix1387 = some suffix1420 := by decide +kernel

private theorem ok_root_1_0_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l suffix1420 = some suffix1421 := by decide +kernel

private theorem ok_root_1_0_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r suffix1421 = some suffix1422 := by decide +kernel

private theorem ok_root_1_0_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l suffix1422 = some suffix1423 := by decide +kernel

private theorem ok_root_1_0_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r suffix1423 = some suffix1424 := by decide +kernel

private theorem ok_root_1_0_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l suffix1424 = some suffix1452 := by decide +kernel

private theorem ok_root_1_0_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r suffix1452 = some suffix1485 := by decide +kernel

private theorem ok_root_1_0_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l suffix1485 = some suffix1501 := by decide +kernel

private theorem ok_root_1_0_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r suffix1501 = some suffix1530 := by decide +kernel

private theorem ok_root_1_0_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l suffix1530 = some suffix1531 := by decide +kernel

private theorem ok_root_1_0_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r suffix1531 = some suffix1532 := by decide +kernel

private theorem ok_root_1_0_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l suffix1532 = some suffix1533 := by decide +kernel

private theorem ok_root_1_0_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r suffix1533 = some suffix1534 := by decide +kernel

private theorem ok_root_1_0_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l suffix1534 = some suffix1567 := by decide +kernel

private theorem ok_root_1_0_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r suffix1567 = some suffix1600 := by decide +kernel

private theorem ok_root_1_0_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l suffix1600 = some suffix1632 := by decide +kernel

private theorem ok_root_1_0_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r suffix1632 = some suffix1665 := by decide +kernel

private theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.l suffix1150 = some suffix1665 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.l suffix1151 = some suffix1665
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1284)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
            · exact ok_root_1_0_3_b2_b0
            · exact ok_root_1_0_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_1_0_3_b2_b2
            · exact ok_root_1_0_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_1_0_3_b2_b4
            · exact ok_root_1_0_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1251)
            · exact ok_root_1_0_3_b2_b6
            · exact ok_root_1_0_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_1_0_3_b2_b8
            · exact ok_root_1_0_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_1_0_3_b2_b10
            · exact ok_root_1_0_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_1_0_3_b2_b12
            · exact ok_root_1_0_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
            · exact ok_root_1_0_3_b2_b14
            · exact ok_root_1_0_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
            · exact ok_root_1_0_3_b2_b16
            · exact ok_root_1_0_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
            · exact ok_root_1_0_3_b2_b18
            · exact ok_root_1_0_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
            · exact ok_root_1_0_3_b2_b20
            · exact ok_root_1_0_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
            · exact ok_root_1_0_3_b2_b22
            · exact ok_root_1_0_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_1_0_3_b2_b24
            · exact ok_root_1_0_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
            · exact ok_root_1_0_3_b2_b26
            · exact ok_root_1_0_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_1_0_3_b2_b28
            · exact ok_root_1_0_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
            · exact ok_root_1_0_3_b2_b30
            · exact ok_root_1_0_3_b2_b31

private theorem ok_root_1_0_3_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.l suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_1_0_3_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.r suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_1_0_3_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.l suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_1_0_3_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.r suffix1669 = some suffix1669 := by decide +kernel

private theorem ok_root_1_0_3_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.l suffix1669 = some suffix1702 := by decide +kernel

private theorem ok_root_1_0_3_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.r suffix1702 = some suffix1722 := by decide +kernel

private theorem ok_root_1_0_3_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.l suffix1722 = some suffix1754 := by decide +kernel

private theorem ok_root_1_0_3_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.r suffix1754 = some suffix1764 := by decide +kernel

private theorem ok_root_1_0_3_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.l suffix1764 = some suffix1765 := by decide +kernel

private theorem ok_root_1_0_3_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.r suffix1765 = some suffix1765 := by decide +kernel

private theorem ok_root_1_0_3_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.l suffix1765 = some suffix1766 := by decide +kernel

private theorem ok_root_1_0_3_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.r suffix1766 = some suffix1766 := by decide +kernel

private theorem ok_root_1_0_3_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.l suffix1766 = some suffix1799 := by decide +kernel

private theorem ok_root_1_0_3_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.r suffix1799 = some suffix1812 := by decide +kernel

private theorem ok_root_1_0_3_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.l suffix1812 = some suffix1843 := by decide +kernel

private theorem ok_root_1_0_3_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.r suffix1843 = some suffix1852 := by decide +kernel

private theorem ok_root_1_0_3_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.l suffix1852 = some suffix1853 := by decide +kernel

private theorem ok_root_1_0_3_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.r.r suffix1853 = some suffix1853 := by decide +kernel

private theorem ok_root_1_0_3_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.l suffix1853 = some suffix1854 := by decide +kernel

private theorem ok_root_1_0_3_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.r.r suffix1854 = some suffix1854 := by decide +kernel

private theorem ok_root_1_0_3_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.l suffix1854 = some suffix1885 := by decide +kernel

private theorem ok_root_1_0_3_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.r.r suffix1885 = some suffix1896 := by decide +kernel

private theorem ok_root_1_0_3_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.l suffix1896 = some suffix1928 := by decide +kernel

private theorem ok_root_1_0_3_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.r.r suffix1928 = some suffix1939 := by decide +kernel

private theorem ok_root_1_0_3_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.l suffix1939 = some suffix1940 := by decide +kernel

private theorem ok_root_1_0_3_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.r.r suffix1940 = some suffix1940 := by decide +kernel

private theorem ok_root_1_0_3_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.l suffix1940 = some suffix1941 := by decide +kernel

private theorem ok_root_1_0_3_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.r.r suffix1941 = some suffix1941 := by decide +kernel

private theorem ok_root_1_0_3_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.l suffix1941 = some suffix1972 := by decide +kernel

private theorem ok_root_1_0_3_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.r.r suffix1972 = some suffix1982 := by decide +kernel

private theorem ok_root_1_0_3_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.l suffix1982 = some suffix2015 := by decide +kernel

private theorem ok_root_1_0_3_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.r.r suffix2015 = some suffix2030 := by decide +kernel

private theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.r suffix1665 = some suffix2030 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.l T4_0.r T5_3.r suffix1666 = some suffix2030
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_1_0_3_b3_b0
            · exact ok_root_1_0_3_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_1_0_3_b3_b2
            · exact ok_root_1_0_3_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_1_0_3_b3_b4
            · exact ok_root_1_0_3_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_1_0_3_b3_b6
            · exact ok_root_1_0_3_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_1_0_3_b3_b8
            · exact ok_root_1_0_3_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
            · exact ok_root_1_0_3_b3_b10
            · exact ok_root_1_0_3_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_1_0_3_b3_b12
            · exact ok_root_1_0_3_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
            · exact ok_root_1_0_3_b3_b14
            · exact ok_root_1_0_3_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
            · exact ok_root_1_0_3_b3_b16
            · exact ok_root_1_0_3_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_1_0_3_b3_b18
            · exact ok_root_1_0_3_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_1_0_3_b3_b20
            · exact ok_root_1_0_3_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
            · exact ok_root_1_0_3_b3_b22
            · exact ok_root_1_0_3_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
            · exact ok_root_1_0_3_b3_b24
            · exact ok_root_1_0_3_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_1_0_3_b3_b26
            · exact ok_root_1_0_3_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
            · exact ok_root_1_0_3_b3_b28
            · exact ok_root_1_0_3_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_1_0_3_b3_b30
            · exact ok_root_1_0_3_b3_b31

private theorem ok_root_1_0_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l suffix2031 = some suffix2032 := by decide +kernel

private theorem ok_root_1_0_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r suffix2032 = some suffix2033 := by decide +kernel

private theorem ok_root_1_0_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l suffix2033 = some suffix2066 := by decide +kernel

private theorem ok_root_1_0_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r suffix2066 = some suffix2099 := by decide +kernel

private theorem ok_root_1_0_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l suffix2099 = some suffix2100 := by decide +kernel

private theorem ok_root_1_0_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r suffix2100 = some suffix2101 := by decide +kernel

private theorem ok_root_1_0_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l suffix2101 = some suffix2126 := by decide +kernel

private theorem ok_root_1_0_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r suffix2126 = some suffix2159 := by decide +kernel

private theorem ok_root_1_0_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l suffix2159 = some suffix2160 := by decide +kernel

private theorem ok_root_1_0_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r suffix2160 = some suffix2161 := by decide +kernel

private theorem ok_root_1_0_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l suffix2161 = some suffix2194 := by decide +kernel

private theorem ok_root_1_0_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r suffix2194 = some suffix2227 := by decide +kernel

private theorem ok_root_1_0_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l suffix2227 = some suffix2228 := by decide +kernel

private theorem ok_root_1_0_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r suffix2228 = some suffix2229 := by decide +kernel

private theorem ok_root_1_0_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l suffix2229 = some suffix2260 := by decide +kernel

private theorem ok_root_1_0_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r suffix2260 = some suffix2293 := by decide +kernel

private theorem ok_root_1_0_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.l suffix2293 = some suffix2294 := by decide +kernel

private theorem ok_root_1_0_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.l T5_3.l.r suffix2294 = some suffix2295 := by decide +kernel

private theorem ok_root_1_0_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.l suffix2295 = some suffix2296 := by decide +kernel

private theorem ok_root_1_0_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.l.r T5_3.l.r suffix2296 = some suffix2297 := by decide +kernel

private theorem ok_root_1_0_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.l suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_1_0_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.l T5_3.l.r suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_1_0_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.l suffix2297 = some suffix2298 := by decide +kernel

private theorem ok_root_1_0_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.l.r T5_3.l.r suffix2298 = some suffix2299 := by decide +kernel

private theorem ok_root_1_0_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.l suffix2299 = some suffix2300 := by decide +kernel

private theorem ok_root_1_0_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.l T5_3.l.r suffix2300 = some suffix2301 := by decide +kernel

private theorem ok_root_1_0_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.l suffix2301 = some suffix2302 := by decide +kernel

private theorem ok_root_1_0_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.l.r T5_3.l.r suffix2302 = some suffix2303 := by decide +kernel

private theorem ok_root_1_0_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.l suffix2303 = some suffix2303 := by decide +kernel

private theorem ok_root_1_0_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.l T5_3.l.r suffix2303 = some suffix2303 := by decide +kernel

private theorem ok_root_1_0_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.l suffix2303 = some suffix2304 := by decide +kernel

private theorem ok_root_1_0_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.l.r T5_3.l.r suffix2304 = some suffix2305 := by decide +kernel

private theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_3.l suffix2030 = some suffix2305 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_0.l T5_3.l suffix2031 = some suffix2305
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
            · exact ok_root_1_0_3_b4_b0
            · exact ok_root_1_0_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
            · exact ok_root_1_0_3_b4_b2
            · exact ok_root_1_0_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2100)
            · exact ok_root_1_0_3_b4_b4
            · exact ok_root_1_0_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_1_0_3_b4_b6
            · exact ok_root_1_0_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
            · exact ok_root_1_0_3_b4_b8
            · exact ok_root_1_0_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_1_0_3_b4_b10
            · exact ok_root_1_0_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_1_0_3_b4_b12
            · exact ok_root_1_0_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
            · exact ok_root_1_0_3_b4_b14
            · exact ok_root_1_0_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2299)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_1_0_3_b4_b16
            · exact ok_root_1_0_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
            · exact ok_root_1_0_3_b4_b18
            · exact ok_root_1_0_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
            · exact ok_root_1_0_3_b4_b20
            · exact ok_root_1_0_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2298)
            · exact ok_root_1_0_3_b4_b22
            · exact ok_root_1_0_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2300)
            · exact ok_root_1_0_3_b4_b24
            · exact ok_root_1_0_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_1_0_3_b4_b26
            · exact ok_root_1_0_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2303)
            · exact ok_root_1_0_3_b4_b28
            · exact ok_root_1_0_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_1_0_3_b4_b30
            · exact ok_root_1_0_3_b4_b31

private theorem ok_root_1_0_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_3.r suffix2305 = some suffix2491 := by decide +kernel

private theorem ok_root_1_0_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.l suffix2492 = some suffix2525 := by decide +kernel

private theorem ok_root_1_0_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.r suffix2525 = some suffix2558 := by decide +kernel

private theorem ok_root_1_0_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.l suffix2558 = some suffix2591 := by decide +kernel

private theorem ok_root_1_0_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.r suffix2591 = some suffix2624 := by decide +kernel

private theorem ok_root_1_0_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.l suffix2624 = some suffix2655 := by decide +kernel

private theorem ok_root_1_0_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.r suffix2655 = some suffix2688 := by decide +kernel

private theorem ok_root_1_0_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.l suffix2688 = some suffix2711 := by decide +kernel

private theorem ok_root_1_0_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.r suffix2711 = some suffix2744 := by decide +kernel

private theorem ok_root_1_0_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.l suffix2744 = some suffix2777 := by decide +kernel

private theorem ok_root_1_0_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.r suffix2777 = some suffix2810 := by decide +kernel

private theorem ok_root_1_0_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.l suffix2810 = some suffix2843 := by decide +kernel

private theorem ok_root_1_0_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.r suffix2843 = some suffix2876 := by decide +kernel

private theorem ok_root_1_0_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.l suffix2876 = some suffix2909 := by decide +kernel

private theorem ok_root_1_0_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.r suffix2909 = some suffix2942 := by decide +kernel

private theorem ok_root_1_0_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.l suffix2942 = some suffix2975 := by decide +kernel

private theorem ok_root_1_0_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.r suffix2975 = some suffix3008 := by decide +kernel

private theorem ok_root_1_0_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.l suffix3008 = some suffix3036 := by decide +kernel

private theorem ok_root_1_0_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.l.r suffix3036 = some suffix3069 := by decide +kernel

private theorem ok_root_1_0_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.l suffix3069 = some suffix3093 := by decide +kernel

private theorem ok_root_1_0_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.l.r suffix3093 = some suffix3126 := by decide +kernel

private theorem ok_root_1_0_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.l suffix3126 = some suffix3127 := by decide +kernel

private theorem ok_root_1_0_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.l.r suffix3127 = some suffix3156 := by decide +kernel

private theorem ok_root_1_0_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.l suffix3156 = some suffix3166 := by decide +kernel

private theorem ok_root_1_0_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.l.r suffix3166 = some suffix3195 := by decide +kernel

private theorem ok_root_1_0_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.l suffix3195 = some suffix3228 := by decide +kernel

private theorem ok_root_1_0_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.l.r suffix3228 = some suffix3261 := by decide +kernel

private theorem ok_root_1_0_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.l suffix3261 = some suffix3294 := by decide +kernel

private theorem ok_root_1_0_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.l.r suffix3294 = some suffix3327 := by decide +kernel

private theorem ok_root_1_0_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.l suffix3327 = some suffix3351 := by decide +kernel

private theorem ok_root_1_0_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.l.r suffix3351 = some suffix3384 := by decide +kernel

private theorem ok_root_1_0_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.l suffix3384 = some suffix3404 := by decide +kernel

private theorem ok_root_1_0_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.l.r suffix3404 = some suffix3437 := by decide +kernel

private theorem ok_root_1_0_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_3.l suffix2491 = some suffix3437 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_0.r T5_3.l suffix2492 = some suffix3437
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3008)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2525)
            · exact ok_root_1_0_3_b6_b0
            · exact ok_root_1_0_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_1_0_3_b6_b2
            · exact ok_root_1_0_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2655)
            · exact ok_root_1_0_3_b6_b4
            · exact ok_root_1_0_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
            · exact ok_root_1_0_3_b6_b6
            · exact ok_root_1_0_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_1_0_3_b6_b8
            · exact ok_root_1_0_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_1_0_3_b6_b10
            · exact ok_root_1_0_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2909)
            · exact ok_root_1_0_3_b6_b12
            · exact ok_root_1_0_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
            · exact ok_root_1_0_3_b6_b14
            · exact ok_root_1_0_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
            · exact ok_root_1_0_3_b6_b16
            · exact ok_root_1_0_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_1_0_3_b6_b18
            · exact ok_root_1_0_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_1_0_3_b6_b20
            · exact ok_root_1_0_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
            · exact ok_root_1_0_3_b6_b22
            · exact ok_root_1_0_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_1_0_3_b6_b24
            · exact ok_root_1_0_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
            · exact ok_root_1_0_3_b6_b26
            · exact ok_root_1_0_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
            · exact ok_root_1_0_3_b6_b28
            · exact ok_root_1_0_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3404)
            · exact ok_root_1_0_3_b6_b30
            · exact ok_root_1_0_3_b6_b31

private theorem ok_root_1_0_3_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.l suffix3438 = some suffix3471 := by decide +kernel

private theorem ok_root_1_0_3_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.r suffix3471 = some suffix3504 := by decide +kernel

private theorem ok_root_1_0_3_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.l suffix3504 = some suffix3537 := by decide +kernel

private theorem ok_root_1_0_3_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.r suffix3537 = some suffix3564 := by decide +kernel

private theorem ok_root_1_0_3_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.l suffix3564 = some suffix3597 := by decide +kernel

private theorem ok_root_1_0_3_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.r suffix3597 = some suffix3623 := by decide +kernel

private theorem ok_root_1_0_3_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.l suffix3623 = some suffix3655 := by decide +kernel

private theorem ok_root_1_0_3_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.r suffix3655 = some suffix3669 := by decide +kernel

private theorem ok_root_1_0_3_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.l suffix3669 = some suffix3702 := by decide +kernel

private theorem ok_root_1_0_3_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.r suffix3702 = some suffix3734 := by decide +kernel

private theorem ok_root_1_0_3_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.l suffix3734 = some suffix3767 := by decide +kernel

private theorem ok_root_1_0_3_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.r suffix3767 = some suffix3798 := by decide +kernel

private theorem ok_root_1_0_3_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.l suffix3798 = some suffix3831 := by decide +kernel

private theorem ok_root_1_0_3_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.r suffix3831 = some suffix3864 := by decide +kernel

private theorem ok_root_1_0_3_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.l suffix3864 = some suffix3897 := by decide +kernel

private theorem ok_root_1_0_3_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.r suffix3897 = some suffix3929 := by decide +kernel

private theorem ok_root_1_0_3_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.l suffix3929 = some suffix3962 := by decide +kernel

private theorem ok_root_1_0_3_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.l T5_3.r.r suffix3962 = some suffix3992 := by decide +kernel

private theorem ok_root_1_0_3_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.l suffix3992 = some suffix4025 := by decide +kernel

private theorem ok_root_1_0_3_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_0.r.r T5_3.r.r suffix4025 = some suffix4058 := by decide +kernel

private theorem ok_root_1_0_3_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.l suffix4058 = some suffix4091 := by decide +kernel

private theorem ok_root_1_0_3_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.l T5_3.r.r suffix4091 = some suffix4092 := by decide +kernel

private theorem ok_root_1_0_3_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.l suffix4092 = some suffix4125 := by decide +kernel

private theorem ok_root_1_0_3_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_0.r.r T5_3.r.r suffix4125 = some suffix4151 := by decide +kernel

private theorem ok_root_1_0_3_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.l suffix4151 = some suffix4184 := by decide +kernel

private theorem ok_root_1_0_3_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.l T5_3.r.r suffix4184 = some suffix4214 := by decide +kernel

private theorem ok_root_1_0_3_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.l suffix4214 = some suffix4247 := by decide +kernel

private theorem ok_root_1_0_3_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_0.r.r T5_3.r.r suffix4247 = some suffix4280 := by decide +kernel

private theorem ok_root_1_0_3_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.l suffix4280 = some suffix4313 := by decide +kernel

private theorem ok_root_1_0_3_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.l T5_3.r.r suffix4313 = some suffix4344 := by decide +kernel

private theorem ok_root_1_0_3_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.l suffix4344 = some suffix4377 := by decide +kernel

private theorem ok_root_1_0_3_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.r suffix4377 = some suffix4410 := by decide +kernel

private theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_3.r suffix3437 = some suffix4410 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_0.r T5_3.r suffix3438 = some suffix4410
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
            · exact ok_root_1_0_3_b7_b0
            · exact ok_root_1_0_3_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
            · exact ok_root_1_0_3_b7_b2
            · exact ok_root_1_0_3_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
            · exact ok_root_1_0_3_b7_b4
            · exact ok_root_1_0_3_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_1_0_3_b7_b6
            · exact ok_root_1_0_3_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_1_0_3_b7_b8
            · exact ok_root_1_0_3_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
            · exact ok_root_1_0_3_b7_b10
            · exact ok_root_1_0_3_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
            · exact ok_root_1_0_3_b7_b12
            · exact ok_root_1_0_3_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
            · exact ok_root_1_0_3_b7_b14
            · exact ok_root_1_0_3_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
            · exact ok_root_1_0_3_b7_b16
            · exact ok_root_1_0_3_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
            · exact ok_root_1_0_3_b7_b18
            · exact ok_root_1_0_3_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_1_0_3_b7_b20
            · exact ok_root_1_0_3_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_1_0_3_b7_b22
            · exact ok_root_1_0_3_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4184)
            · exact ok_root_1_0_3_b7_b24
            · exact ok_root_1_0_3_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_1_0_3_b7_b26
            · exact ok_root_1_0_3_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
            · exact ok_root_1_0_3_b7_b28
            · exact ok_root_1_0_3_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_1_0_3_b7_b30
            · exact ok_root_1_0_3_b7_b31

private theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_3.l suffix4410 = some suffix4485 := by decide +kernel

private theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_3.r suffix4485 = some suffix4488 := by decide +kernel

private theorem ok_root_1_0_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.l suffix4489 = some suffix4490 := by decide +kernel

private theorem ok_root_1_0_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.r suffix4490 = some suffix4491 := by decide +kernel

private theorem ok_root_1_0_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.l suffix4491 = some suffix4492 := by decide +kernel

private theorem ok_root_1_0_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.r suffix4492 = some suffix4493 := by decide +kernel

private theorem ok_root_1_0_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.l suffix4493 = some suffix4526 := by decide +kernel

private theorem ok_root_1_0_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.r suffix4526 = some suffix4559 := by decide +kernel

private theorem ok_root_1_0_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.l suffix4559 = some suffix4592 := by decide +kernel

private theorem ok_root_1_0_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.r suffix4592 = some suffix4625 := by decide +kernel

private theorem ok_root_1_0_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.l suffix4625 = some suffix4626 := by decide +kernel

private theorem ok_root_1_0_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.r suffix4626 = some suffix4627 := by decide +kernel

private theorem ok_root_1_0_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.l suffix4627 = some suffix4628 := by decide +kernel

private theorem ok_root_1_0_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.r suffix4628 = some suffix4629 := by decide +kernel

private theorem ok_root_1_0_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.l suffix4629 = some suffix4654 := by decide +kernel

private theorem ok_root_1_0_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.r suffix4654 = some suffix4655 := by decide +kernel

private theorem ok_root_1_0_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.l suffix4655 = some suffix4656 := by decide +kernel

private theorem ok_root_1_0_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.r suffix4656 = some suffix4678 := by decide +kernel

private theorem ok_root_1_0_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.l suffix4678 = some suffix4679 := by decide +kernel

private theorem ok_root_1_0_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.r suffix4679 = some suffix4680 := by decide +kernel

private theorem ok_root_1_0_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.l suffix4680 = some suffix4681 := by decide +kernel

private theorem ok_root_1_0_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.r suffix4681 = some suffix4682 := by decide +kernel

private theorem ok_root_1_0_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.l suffix4682 = some suffix4713 := by decide +kernel

private theorem ok_root_1_0_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.r suffix4713 = some suffix4743 := by decide +kernel

private theorem ok_root_1_0_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.l suffix4743 = some suffix4775 := by decide +kernel

private theorem ok_root_1_0_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.r suffix4775 = some suffix4808 := by decide +kernel

private theorem ok_root_1_0_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.l suffix4808 = some suffix4809 := by decide +kernel

private theorem ok_root_1_0_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.r suffix4809 = some suffix4809 := by decide +kernel

private theorem ok_root_1_0_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.l suffix4809 = some suffix4810 := by decide +kernel

private theorem ok_root_1_0_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.r suffix4810 = some suffix4811 := by decide +kernel

private theorem ok_root_1_0_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.l suffix4811 = some suffix4823 := by decide +kernel

private theorem ok_root_1_0_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.r suffix4823 = some suffix4824 := by decide +kernel

private theorem ok_root_1_0_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.l suffix4824 = some suffix4844 := by decide +kernel

private theorem ok_root_1_0_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.r suffix4844 = some suffix4845 := by decide +kernel

private theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.l suffix4488 = some suffix4845 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.l suffix4489 = some suffix4845
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4625)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_1_0_3_b10_b0
            · exact ok_root_1_0_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
            · exact ok_root_1_0_3_b10_b2
            · exact ok_root_1_0_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4526)
            · exact ok_root_1_0_3_b10_b4
            · exact ok_root_1_0_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_1_0_3_b10_b6
            · exact ok_root_1_0_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
            · exact ok_root_1_0_3_b10_b8
            · exact ok_root_1_0_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4628)
            · exact ok_root_1_0_3_b10_b10
            · exact ok_root_1_0_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_1_0_3_b10_b12
            · exact ok_root_1_0_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_1_0_3_b10_b14
            · exact ok_root_1_0_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
            · exact ok_root_1_0_3_b10_b16
            · exact ok_root_1_0_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
            · exact ok_root_1_0_3_b10_b18
            · exact ok_root_1_0_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
            · exact ok_root_1_0_3_b10_b20
            · exact ok_root_1_0_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
            · exact ok_root_1_0_3_b10_b22
            · exact ok_root_1_0_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
            · exact ok_root_1_0_3_b10_b24
            · exact ok_root_1_0_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4810)
            · exact ok_root_1_0_3_b10_b26
            · exact ok_root_1_0_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_1_0_3_b10_b28
            · exact ok_root_1_0_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4844)
            · exact ok_root_1_0_3_b10_b30
            · exact ok_root_1_0_3_b10_b31

private theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.r suffix4845 = some suffix4966 := by decide +kernel

private theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_3.l suffix4966 = some suffix5100 := by decide +kernel

private theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_3.r suffix5100 = some suffix5132 := by decide +kernel

private theorem ok_root_1_0_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l suffix5133 = some suffix5166 := by decide +kernel

private theorem ok_root_1_0_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r suffix5166 = some suffix5199 := by decide +kernel

private theorem ok_root_1_0_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l suffix5199 = some suffix5232 := by decide +kernel

private theorem ok_root_1_0_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r suffix5232 = some suffix5265 := by decide +kernel

private theorem ok_root_1_0_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.l suffix5265 = some suffix5298 := by decide +kernel

private theorem ok_root_1_0_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.r suffix5298 = some suffix5331 := by decide +kernel

private theorem ok_root_1_0_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.l suffix5331 = some suffix5363 := by decide +kernel

private theorem ok_root_1_0_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.r suffix5363 = some suffix5396 := by decide +kernel

private theorem ok_root_1_0_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.l suffix5396 = some suffix5429 := by decide +kernel

private theorem ok_root_1_0_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.r suffix5429 = some suffix5461 := by decide +kernel

private theorem ok_root_1_0_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.l suffix5461 = some suffix5491 := by decide +kernel

private theorem ok_root_1_0_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.r suffix5491 = some suffix5524 := by decide +kernel

private theorem ok_root_1_0_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.l suffix5524 = some suffix5525 := by decide +kernel

private theorem ok_root_1_0_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.r suffix5525 = some suffix5526 := by decide +kernel

private theorem ok_root_1_0_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.l suffix5526 = some suffix5527 := by decide +kernel

private theorem ok_root_1_0_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.r suffix5527 = some suffix5528 := by decide +kernel

private theorem ok_root_1_0_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l suffix5528 = some suffix5561 := by decide +kernel

private theorem ok_root_1_0_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r suffix5561 = some suffix5594 := by decide +kernel

private theorem ok_root_1_0_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l suffix5594 = some suffix5627 := by decide +kernel

private theorem ok_root_1_0_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r suffix5627 = some suffix5660 := by decide +kernel

private theorem ok_root_1_0_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.l suffix5660 = some suffix5684 := by decide +kernel

private theorem ok_root_1_0_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.r suffix5684 = some suffix5717 := by decide +kernel

private theorem ok_root_1_0_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.l suffix5717 = some suffix5745 := by decide +kernel

private theorem ok_root_1_0_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.r suffix5745 = some suffix5778 := by decide +kernel

private theorem ok_root_1_0_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.l suffix5778 = some suffix5801 := by decide +kernel

private theorem ok_root_1_0_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.r suffix5801 = some suffix5827 := by decide +kernel

private theorem ok_root_1_0_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.l suffix5827 = some suffix5856 := by decide +kernel

private theorem ok_root_1_0_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.r suffix5856 = some suffix5889 := by decide +kernel

private theorem ok_root_1_0_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.l suffix5889 = some suffix5890 := by decide +kernel

private theorem ok_root_1_0_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.r suffix5890 = some suffix5891 := by decide +kernel

private theorem ok_root_1_0_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.l suffix5891 = some suffix5892 := by decide +kernel

private theorem ok_root_1_0_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.r suffix5892 = some suffix5925 := by decide +kernel

private theorem ok_root_1_0_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_3.l suffix5132 = some suffix5925 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.r T3_1.r T4_0.r T5_3.l suffix5133 = some suffix5925
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5528)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5166)
            · exact ok_root_1_0_3_b14_b0
            · exact ok_root_1_0_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
            · exact ok_root_1_0_3_b14_b2
            · exact ok_root_1_0_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
            · exact ok_root_1_0_3_b14_b4
            · exact ok_root_1_0_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5363)
            · exact ok_root_1_0_3_b14_b6
            · exact ok_root_1_0_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
            · exact ok_root_1_0_3_b14_b8
            · exact ok_root_1_0_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
            · exact ok_root_1_0_3_b14_b10
            · exact ok_root_1_0_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5525)
            · exact ok_root_1_0_3_b14_b12
            · exact ok_root_1_0_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
            · exact ok_root_1_0_3_b14_b14
            · exact ok_root_1_0_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5778)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5561)
            · exact ok_root_1_0_3_b14_b16
            · exact ok_root_1_0_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
            · exact ok_root_1_0_3_b14_b18
            · exact ok_root_1_0_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5684)
            · exact ok_root_1_0_3_b14_b20
            · exact ok_root_1_0_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
            · exact ok_root_1_0_3_b14_b22
            · exact ok_root_1_0_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
            · exact ok_root_1_0_3_b14_b24
            · exact ok_root_1_0_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
            · exact ok_root_1_0_3_b14_b26
            · exact ok_root_1_0_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5890)
            · exact ok_root_1_0_3_b14_b28
            · exact ok_root_1_0_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_1_0_3_b14_b30
            · exact ok_root_1_0_3_b14_b31

private theorem ok_root_1_0_3_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.r.l suffix5926 = some suffix5959 := by decide +kernel

private theorem ok_root_1_0_3_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.r.r suffix5959 = some suffix5978 := by decide +kernel

private theorem ok_root_1_0_3_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.r.l suffix5978 = some suffix6011 := by decide +kernel

private theorem ok_root_1_0_3_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.r.r suffix6011 = some suffix6032 := by decide +kernel

private theorem ok_root_1_0_3_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.r.l suffix6032 = some suffix6065 := by decide +kernel

private theorem ok_root_1_0_3_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.r.r suffix6065 = some suffix6066 := by decide +kernel

private theorem ok_root_1_0_3_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.r.l suffix6066 = some suffix6099 := by decide +kernel

private theorem ok_root_1_0_3_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.r.r suffix6099 = some suffix6128 := by decide +kernel

private theorem ok_root_1_0_3_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.r.l suffix6128 = some suffix6146 := by decide +kernel

private theorem ok_root_1_0_3_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.r.r suffix6146 = some suffix6147 := by decide +kernel

private theorem ok_root_1_0_3_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.r.l suffix6147 = some suffix6173 := by decide +kernel

private theorem ok_root_1_0_3_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.r.r suffix6173 = some suffix6174 := by decide +kernel

private theorem ok_root_1_0_3_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.r.l suffix6174 = some suffix6175 := by decide +kernel

private theorem ok_root_1_0_3_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.r.r suffix6175 = some suffix6176 := by decide +kernel

private theorem ok_root_1_0_3_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.r.l suffix6176 = some suffix6177 := by decide +kernel

private theorem ok_root_1_0_3_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.r.r suffix6177 = some suffix6178 := by decide +kernel

private theorem ok_root_1_0_3_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.r.l suffix6178 = some suffix6208 := by decide +kernel

private theorem ok_root_1_0_3_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.r.r suffix6208 = some suffix6224 := by decide +kernel

private theorem ok_root_1_0_3_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.r.l suffix6224 = some suffix6257 := by decide +kernel

private theorem ok_root_1_0_3_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.r.r suffix6257 = some suffix6288 := by decide +kernel

private theorem ok_root_1_0_3_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.l T5_3.r.l suffix6288 = some suffix6321 := by decide +kernel

private theorem ok_root_1_0_3_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.l T5_3.r.r suffix6321 = some suffix6322 := by decide +kernel

private theorem ok_root_1_0_3_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.r T5_3.r.l suffix6322 = some suffix6355 := by decide +kernel

private theorem ok_root_1_0_3_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_0.r.r T5_3.r.r suffix6355 = some suffix6388 := by decide +kernel

private theorem ok_root_1_0_3_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.l T5_3.r.l suffix6388 = some suffix6399 := by decide +kernel

private theorem ok_root_1_0_3_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.l T5_3.r.r suffix6399 = some suffix6400 := by decide +kernel

private theorem ok_root_1_0_3_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.r T5_3.r.l suffix6400 = some suffix6430 := by decide +kernel

private theorem ok_root_1_0_3_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_0.r.r T5_3.r.r suffix6430 = some suffix6431 := by decide +kernel

private theorem ok_root_1_0_3_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.l T5_3.r.l suffix6431 = some suffix6432 := by decide +kernel

private theorem ok_root_1_0_3_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.l T5_3.r.r suffix6432 = some suffix6433 := by decide +kernel

private theorem ok_root_1_0_3_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.r T5_3.r.l suffix6433 = some suffix6434 := by decide +kernel

private theorem ok_root_1_0_3_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_0.r.r T5_3.r.r suffix6434 = some suffix6435 := by decide +kernel

private theorem ok_root_1_0_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_3.r suffix5925 = some suffix6435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.r T3_1.r T4_0.r T5_3.r suffix5926 = some suffix6435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
            · exact ok_root_1_0_3_b15_b0
            · exact ok_root_1_0_3_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6011)
            · exact ok_root_1_0_3_b15_b2
            · exact ok_root_1_0_3_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
            · exact ok_root_1_0_3_b15_b4
            · exact ok_root_1_0_3_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6099)
            · exact ok_root_1_0_3_b15_b6
            · exact ok_root_1_0_3_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6146)
            · exact ok_root_1_0_3_b15_b8
            · exact ok_root_1_0_3_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6173)
            · exact ok_root_1_0_3_b15_b10
            · exact ok_root_1_0_3_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
            · exact ok_root_1_0_3_b15_b12
            · exact ok_root_1_0_3_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6177)
            · exact ok_root_1_0_3_b15_b14
            · exact ok_root_1_0_3_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6208)
            · exact ok_root_1_0_3_b15_b16
            · exact ok_root_1_0_3_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6257)
            · exact ok_root_1_0_3_b15_b18
            · exact ok_root_1_0_3_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6321)
            · exact ok_root_1_0_3_b15_b20
            · exact ok_root_1_0_3_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6355)
            · exact ok_root_1_0_3_b15_b22
            · exact ok_root_1_0_3_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
            · exact ok_root_1_0_3_b15_b24
            · exact ok_root_1_0_3_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6430)
            · exact ok_root_1_0_3_b15_b26
            · exact ok_root_1_0_3_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_1_0_3_b15_b28
            · exact ok_root_1_0_3_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6434)
            · exact ok_root_1_0_3_b15_b30
            · exact ok_root_1_0_3_b15_b31

private theorem ok_root_1_0_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_3.l suffix6435 = some suffix6436 := by decide +kernel

private theorem ok_root_1_0_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_3.r suffix6436 = some suffix6437 := by decide +kernel

private theorem ok_root_1_0_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_3.l suffix6437 = some suffix6447 := by decide +kernel

private theorem ok_root_1_0_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_3.r suffix6447 = some suffix6456 := by decide +kernel

private theorem ok_root_1_0_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_3.l suffix6456 = some suffix6457 := by decide +kernel

private theorem ok_root_1_0_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_3.r suffix6457 = some suffix6460 := by decide +kernel

private theorem ok_root_1_0_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_3.l suffix6460 = some suffix6539 := by decide +kernel

private theorem ok_root_1_0_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_3.r suffix6539 = some suffix6661 := by decide +kernel

private theorem ok_root_1_0_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_3.l suffix6661 = some suffix6662 := by decide +kernel

private theorem ok_root_1_0_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_3.r suffix6662 = some suffix6662 := by decide +kernel

private theorem ok_root_1_0_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_3.l suffix6662 = some suffix6672 := by decide +kernel

private theorem ok_root_1_0_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_3.r suffix6672 = some suffix6677 := by decide +kernel

private theorem ok_root_1_0_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_3.l suffix6677 = some suffix6678 := by decide +kernel

private theorem ok_root_1_0_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_3.r suffix6678 = some suffix6679 := by decide +kernel

private theorem ok_root_1_0_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_3.l suffix6679 = some suffix6781 := by decide +kernel

private theorem ok_root_1_0_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_3.r suffix6781 = some suffix6875 := by decide +kernel

private theorem ok_root_1_0_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_0.v).add T5_3.v) T1_5 T2_6 T3_1 T4_0 T5_3 suffix913 = some suffix6875 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_6 T3_1 T4_0 T5_3 suffix914 = some suffix6875
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_1_0_3_b0
            · exact ok_root_1_0_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
            · exact ok_root_1_0_3_b2
            · exact ok_root_1_0_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
            · exact ok_root_1_0_3_b4
            · exact ok_root_1_0_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_1_0_3_b6
            · exact ok_root_1_0_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
            · exact ok_root_1_0_3_b8
            · exact ok_root_1_0_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4845)
            · exact ok_root_1_0_3_b10
            · exact ok_root_1_0_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5100)
            · exact ok_root_1_0_3_b12
            · exact ok_root_1_0_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
            · exact ok_root_1_0_3_b14
            · exact ok_root_1_0_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6436)
            · exact ok_root_1_0_3_b16
            · exact ok_root_1_0_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6447)
            · exact ok_root_1_0_3_b18
            · exact ok_root_1_0_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_1_0_3_b20
            · exact ok_root_1_0_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
            · exact ok_root_1_0_3_b22
            · exact ok_root_1_0_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
            · exact ok_root_1_0_3_b24
            · exact ok_root_1_0_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
            · exact ok_root_1_0_3_b26
            · exact ok_root_1_0_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6678)
            · exact ok_root_1_0_3_b28
            · exact ok_root_1_0_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6781)
            · exact ok_root_1_0_3_b30
            · exact ok_root_1_0_3_b31

private theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix6875 = some suffix6928 := by decide +kernel

private theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix6928 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_0 : run_root_1 T4_0 suffix31 = some suffix6929 := by
  have h12 : allH [] run_root_1_0 suffix6929 = some suffix6929 := rfl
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

private noncomputable def run_root_1_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_1.v).add v.v) T1_5 T2_6 T3_1 T4_1 v

private theorem ok_root_1_1_0 : run_root_1_1 T5_0 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_1_1 : run_root_1_1 T5_1 suffix6929 = some suffix6929 := by decide +kernel

private theorem ok_root_1_1_2 : run_root_1_1 T5_2 suffix6929 = some suffix6958 := by decide +kernel

private theorem ok_root_1_1_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_1.l T5_3.l suffix6959 = some suffix7072 := by decide +kernel

private theorem ok_root_1_1_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_1.l T5_3.r suffix7072 = some suffix7137 := by decide +kernel

private theorem ok_root_1_1_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_1.r T5_3.l suffix7137 = some suffix7138 := by decide +kernel

private theorem ok_root_1_1_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_1.r T5_3.r suffix7138 = some suffix7138 := by decide +kernel

private theorem ok_root_1_1_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.l suffix7138 = some suffix7383 := by decide +kernel

private theorem ok_root_1_1_3_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.l suffix7384 = some suffix7404 := by decide +kernel

private theorem ok_root_1_1_3_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.r suffix7404 = some suffix7409 := by decide +kernel

private theorem ok_root_1_1_3_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.l suffix7409 = some suffix7409 := by decide +kernel

private theorem ok_root_1_1_3_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.r suffix7409 = some suffix7409 := by decide +kernel

private theorem ok_root_1_1_3_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.l suffix7409 = some suffix7410 := by decide +kernel

private theorem ok_root_1_1_3_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.r suffix7410 = some suffix7411 := by decide +kernel

private theorem ok_root_1_1_3_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.l suffix7411 = some suffix7411 := by decide +kernel

private theorem ok_root_1_1_3_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.r suffix7411 = some suffix7411 := by decide +kernel

private theorem ok_root_1_1_3_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.l suffix7411 = some suffix7442 := by decide +kernel

private theorem ok_root_1_1_3_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.r suffix7442 = some suffix7453 := by decide +kernel

private theorem ok_root_1_1_3_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.l suffix7453 = some suffix7454 := by decide +kernel

private theorem ok_root_1_1_3_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.r suffix7454 = some suffix7454 := by decide +kernel

private theorem ok_root_1_1_3_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.l suffix7454 = some suffix7455 := by decide +kernel

private theorem ok_root_1_1_3_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.r suffix7455 = some suffix7456 := by decide +kernel

private theorem ok_root_1_1_3_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.l suffix7456 = some suffix7457 := by decide +kernel

private theorem ok_root_1_1_3_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.l T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.r suffix7457 = some suffix7458 := by decide +kernel

private theorem ok_root_1_1_3_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.l suffix7458 = some suffix7483 := by decide +kernel

private theorem ok_root_1_1_3_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.l T5_3.r.r suffix7483 = some suffix7499 := by decide +kernel

private theorem ok_root_1_1_3_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.l suffix7499 = some suffix7500 := by decide +kernel

private theorem ok_root_1_1_3_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.l T4_1.l.r T5_3.r.r suffix7500 = some suffix7501 := by decide +kernel

private theorem ok_root_1_1_3_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.l suffix7501 = some suffix7525 := by decide +kernel

private theorem ok_root_1_1_3_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.l T5_3.r.r suffix7525 = some suffix7526 := by decide +kernel

private theorem ok_root_1_1_3_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.l suffix7526 = some suffix7527 := by decide +kernel

private theorem ok_root_1_1_3_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.l T3_1.r.r T4_1.l.r T5_3.r.r suffix7527 = some suffix7528 := by decide +kernel

private theorem ok_root_1_1_3_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.l suffix7528 = some suffix7561 := by decide +kernel

private theorem ok_root_1_1_3_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.l T5_3.r.r suffix7561 = some suffix7591 := by decide +kernel

private theorem ok_root_1_1_3_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.l suffix7591 = some suffix7607 := by decide +kernel

private theorem ok_root_1_1_3_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.l T4_1.l.r T5_3.r.r suffix7607 = some suffix7613 := by decide +kernel

private theorem ok_root_1_1_3_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.l suffix7613 = some suffix7646 := by decide +kernel

private theorem ok_root_1_1_3_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.l T5_3.r.r suffix7646 = some suffix7678 := by decide +kernel

private theorem ok_root_1_1_3_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.l suffix7678 = some suffix7679 := by decide +kernel

private theorem ok_root_1_1_3_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_1.l.r T5_3.r.r suffix7679 = some suffix7680 := by decide +kernel

private theorem ok_root_1_1_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.r suffix7383 = some suffix7680 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_1.l T5_3.r suffix7384 = some suffix7680
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
            · exact ok_root_1_1_3_b5_b0
            · exact ok_root_1_1_3_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
            · exact ok_root_1_1_3_b5_b2
            · exact ok_root_1_1_3_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
            · exact ok_root_1_1_3_b5_b4
            · exact ok_root_1_1_3_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
            · exact ok_root_1_1_3_b5_b6
            · exact ok_root_1_1_3_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7442)
            · exact ok_root_1_1_3_b5_b8
            · exact ok_root_1_1_3_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
            · exact ok_root_1_1_3_b5_b10
            · exact ok_root_1_1_3_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7455)
            · exact ok_root_1_1_3_b5_b12
            · exact ok_root_1_1_3_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
            · exact ok_root_1_1_3_b5_b14
            · exact ok_root_1_1_3_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7483)
            · exact ok_root_1_1_3_b5_b16
            · exact ok_root_1_1_3_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
            · exact ok_root_1_1_3_b5_b18
            · exact ok_root_1_1_3_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7525)
            · exact ok_root_1_1_3_b5_b20
            · exact ok_root_1_1_3_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7527)
            · exact ok_root_1_1_3_b5_b22
            · exact ok_root_1_1_3_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_1_1_3_b5_b24
            · exact ok_root_1_1_3_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7607)
            · exact ok_root_1_1_3_b5_b26
            · exact ok_root_1_1_3_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7646)
            · exact ok_root_1_1_3_b5_b28
            · exact ok_root_1_1_3_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
            · exact ok_root_1_1_3_b5_b30
            · exact ok_root_1_1_3_b5_b31

private theorem ok_root_1_1_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.r T4_1.r T5_3.l suffix7680 = some suffix7681 := by decide +kernel

private theorem ok_root_1_1_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_1.r T5_3.r suffix7681 = some suffix7682 := by decide +kernel

private theorem ok_root_1_1_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_1.l T5_3.l suffix7682 = some suffix7767 := by decide +kernel

private theorem ok_root_1_1_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_1.l T5_3.r suffix7767 = some suffix7801 := by decide +kernel

private theorem ok_root_1_1_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_1.r T5_3.l suffix7801 = some suffix7802 := by decide +kernel

private theorem ok_root_1_1_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_1.r T5_3.r suffix7802 = some suffix7803 := by decide +kernel

private theorem ok_root_1_1_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.l suffix7804 = some suffix7833 := by decide +kernel

private theorem ok_root_1_1_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.r suffix7833 = some suffix7866 := by decide +kernel

private theorem ok_root_1_1_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.l suffix7866 = some suffix7867 := by decide +kernel

private theorem ok_root_1_1_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.r suffix7867 = some suffix7868 := by decide +kernel

private theorem ok_root_1_1_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.l suffix7868 = some suffix7869 := by decide +kernel

private theorem ok_root_1_1_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.r suffix7869 = some suffix7870 := by decide +kernel

private theorem ok_root_1_1_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.l suffix7870 = some suffix7871 := by decide +kernel

private theorem ok_root_1_1_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.r suffix7871 = some suffix7872 := by decide +kernel

private theorem ok_root_1_1_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.l suffix7872 = some suffix7873 := by decide +kernel

private theorem ok_root_1_1_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.r suffix7873 = some suffix7874 := by decide +kernel

private theorem ok_root_1_1_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.l suffix7874 = some suffix7875 := by decide +kernel

private theorem ok_root_1_1_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.r suffix7875 = some suffix7876 := by decide +kernel

private theorem ok_root_1_1_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.l suffix7876 = some suffix7877 := by decide +kernel

private theorem ok_root_1_1_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.r suffix7877 = some suffix7878 := by decide +kernel

private theorem ok_root_1_1_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.l suffix7878 = some suffix7878 := by decide +kernel

private theorem ok_root_1_1_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.r suffix7878 = some suffix7879 := by decide +kernel

private theorem ok_root_1_1_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.l suffix7879 = some suffix7908 := by decide +kernel

private theorem ok_root_1_1_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.l.r suffix7908 = some suffix7941 := by decide +kernel

private theorem ok_root_1_1_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.l suffix7941 = some suffix7942 := by decide +kernel

private theorem ok_root_1_1_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.l.r suffix7942 = some suffix7943 := by decide +kernel

private theorem ok_root_1_1_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.l suffix7943 = some suffix7958 := by decide +kernel

private theorem ok_root_1_1_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.l.r suffix7958 = some suffix7991 := by decide +kernel

private theorem ok_root_1_1_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.l suffix7991 = some suffix7992 := by decide +kernel

private theorem ok_root_1_1_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.r T4_1.l.r T5_3.l.r suffix7992 = some suffix8007 := by decide +kernel

private theorem ok_root_1_1_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.l suffix8007 = some suffix8026 := by decide +kernel

private theorem ok_root_1_1_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_1.l.l T5_3.l.r suffix8026 = some suffix8059 := by decide +kernel

private theorem ok_root_1_1_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.l suffix8059 = some suffix8060 := by decide +kernel

private theorem ok_root_1_1_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.l T4_1.l.r T5_3.l.r suffix8060 = some suffix8061 := by decide +kernel

private theorem ok_root_1_1_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.l suffix8061 = some suffix8071 := by decide +kernel

private theorem ok_root_1_1_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_1.l.l T5_3.l.r suffix8071 = some suffix8104 := by decide +kernel

private theorem ok_root_1_1_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.l suffix8104 = some suffix8105 := by decide +kernel

private theorem ok_root_1_1_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.r.r T4_1.l.r T5_3.l.r suffix8105 = some suffix8106 := by decide +kernel

private theorem ok_root_1_1_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.r T4_1.l T5_3.l suffix7803 = some suffix8106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.r T3_1.r T4_1.l T5_3.l suffix7804 = some suffix8106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7872)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
            · exact ok_root_1_1_3_b12_b0
            · exact ok_root_1_1_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
            · exact ok_root_1_1_3_b12_b2
            · exact ok_root_1_1_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7869)
            · exact ok_root_1_1_3_b12_b4
            · exact ok_root_1_1_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7871)
            · exact ok_root_1_1_3_b12_b6
            · exact ok_root_1_1_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7873)
            · exact ok_root_1_1_3_b12_b8
            · exact ok_root_1_1_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
            · exact ok_root_1_1_3_b12_b10
            · exact ok_root_1_1_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7877)
            · exact ok_root_1_1_3_b12_b12
            · exact ok_root_1_1_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
            · exact ok_root_1_1_3_b12_b14
            · exact ok_root_1_1_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7908)
            · exact ok_root_1_1_3_b12_b16
            · exact ok_root_1_1_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7942)
            · exact ok_root_1_1_3_b12_b18
            · exact ok_root_1_1_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
            · exact ok_root_1_1_3_b12_b20
            · exact ok_root_1_1_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
            · exact ok_root_1_1_3_b12_b22
            · exact ok_root_1_1_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
            · exact ok_root_1_1_3_b12_b24
            · exact ok_root_1_1_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8060)
            · exact ok_root_1_1_3_b12_b26
            · exact ok_root_1_1_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8071)
            · exact ok_root_1_1_3_b12_b28
            · exact ok_root_1_1_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_1_1_3_b12_b30
            · exact ok_root_1_1_3_b12_b31

private theorem ok_root_1_1_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.r T4_1.l T5_3.r suffix8106 = some suffix8348 := by decide +kernel

private theorem ok_root_1_1_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.r T4_1.r T5_3.l suffix8348 = some suffix8349 := by decide +kernel

private theorem ok_root_1_1_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.r T4_1.r T5_3.r suffix8349 = some suffix8356 := by decide +kernel

private theorem ok_root_1_1_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.l T4_1.l T5_3.l suffix8356 = some suffix8368 := by decide +kernel

private theorem ok_root_1_1_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.l T4_1.l T5_3.r suffix8368 = some suffix8375 := by decide +kernel

private theorem ok_root_1_1_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.l T4_1.r T5_3.l suffix8375 = some suffix8375 := by decide +kernel

private theorem ok_root_1_1_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.l T4_1.r T5_3.r suffix8375 = some suffix8376 := by decide +kernel

private theorem ok_root_1_1_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.r T4_1.l T5_3.l suffix8376 = some suffix8421 := by decide +kernel

private theorem ok_root_1_1_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.r T4_1.l T5_3.r suffix8421 = some suffix8579 := by decide +kernel

private theorem ok_root_1_1_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_6.l T3_1.r T4_1.r T5_3.l suffix8579 = some suffix8580 := by decide +kernel

private theorem ok_root_1_1_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_6.l T3_1.r T4_1.r T5_3.r suffix8580 = some suffix8581 := by decide +kernel

private theorem ok_root_1_1_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.l T4_1.l T5_3.l suffix8581 = some suffix8588 := by decide +kernel

private theorem ok_root_1_1_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.l T4_1.l T5_3.r suffix8588 = some suffix8597 := by decide +kernel

private theorem ok_root_1_1_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.l T4_1.r T5_3.l suffix8597 = some suffix8598 := by decide +kernel

private theorem ok_root_1_1_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.l T4_1.r T5_3.r suffix8598 = some suffix8599 := by decide +kernel

private theorem ok_root_1_1_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_1.l.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.r T4_1.l T5_3.l suffix8599 = some suffix8744 := by decide +kernel

private theorem ok_root_1_1_3_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.r.l suffix8745 = some suffix8778 := by decide +kernel

private theorem ok_root_1_1_3_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.l T3_1.r.l T4_1.l.l T5_3.r.r suffix8778 = some suffix8806 := by decide +kernel

private theorem ok_root_1_1_3_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.r.l suffix8806 = some suffix8830 := by decide +kernel

private theorem ok_root_1_1_3_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.l T3_1.r.l T4_1.l.r T5_3.r.r suffix8830 = some suffix8831 := by decide +kernel

private theorem ok_root_1_1_3_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.r.l suffix8831 = some suffix8864 := by decide +kernel

private theorem ok_root_1_1_3_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.l T3_1.r.r T4_1.l.l T5_3.r.r suffix8864 = some suffix8897 := by decide +kernel

private theorem ok_root_1_1_3_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.r.l suffix8897 = some suffix8926 := by decide +kernel

private theorem ok_root_1_1_3_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.l T3_1.r.r T4_1.l.r T5_3.r.r suffix8926 = some suffix8927 := by decide +kernel

private theorem ok_root_1_1_3_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.r.l suffix8927 = some suffix8952 := by decide +kernel

private theorem ok_root_1_1_3_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.r T3_1.r.l T4_1.l.l T5_3.r.r suffix8952 = some suffix8953 := by decide +kernel

private theorem ok_root_1_1_3_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.r.l suffix8953 = some suffix8954 := by decide +kernel

private theorem ok_root_1_1_3_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.r T3_1.r.l T4_1.l.r T5_3.r.r suffix8954 = some suffix8955 := by decide +kernel

private theorem ok_root_1_1_3_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.r.l suffix8955 = some suffix8988 := by decide +kernel

private theorem ok_root_1_1_3_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.r T3_1.r.r T4_1.l.l T5_3.r.r suffix8988 = some suffix8989 := by decide +kernel

private theorem ok_root_1_1_3_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.r.l suffix8989 = some suffix8990 := by decide +kernel

private theorem ok_root_1_1_3_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.l T2_6.r.r T3_1.r.r T4_1.l.r T5_3.r.r suffix8990 = some suffix8991 := by decide +kernel

private theorem ok_root_1_1_3_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.r.l suffix8991 = some suffix8992 := by decide +kernel

private theorem ok_root_1_1_3_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.l T3_1.r.l T4_1.l.l T5_3.r.r suffix8992 = some suffix8993 := by decide +kernel

private theorem ok_root_1_1_3_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.r.l suffix8993 = some suffix8994 := by decide +kernel

private theorem ok_root_1_1_3_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.l T3_1.r.l T4_1.l.r T5_3.r.r suffix8994 = some suffix8995 := by decide +kernel

private theorem ok_root_1_1_3_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.r.l suffix8995 = some suffix8996 := by decide +kernel

private theorem ok_root_1_1_3_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.l T3_1.r.r T4_1.l.l T5_3.r.r suffix8996 = some suffix8997 := by decide +kernel

private theorem ok_root_1_1_3_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.l T3_1.r.r T4_1.l.r T5_3.r.l suffix8997 = some suffix9002 := by decide +kernel

private theorem ok_root_1_1_3_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.l T3_1.r.r T4_1.l.r T5_3.r.r suffix9002 = some suffix9003 := by decide +kernel

private theorem ok_root_1_1_3_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.r T3_1.r.l T4_1.l.l T5_3.r.l suffix9003 = some suffix9004 := by decide +kernel

private theorem ok_root_1_1_3_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.r T3_1.r.l T4_1.l.l T5_3.r.r suffix9004 = some suffix9005 := by decide +kernel

private theorem ok_root_1_1_3_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.r T3_1.r.l T4_1.l.r T5_3.r.l suffix9005 = some suffix9006 := by decide +kernel

private theorem ok_root_1_1_3_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.r T3_1.r.l T4_1.l.r T5_3.r.r suffix9006 = some suffix9007 := by decide +kernel

private theorem ok_root_1_1_3_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.r T3_1.r.r T4_1.l.l T5_3.r.l suffix9007 = some suffix9008 := by decide +kernel

private theorem ok_root_1_1_3_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.l.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.r T3_1.r.r T4_1.l.l T5_3.r.r suffix9008 = some suffix9009 := by decide +kernel

private theorem ok_root_1_1_3_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.l.v) T1_5.r.r T2_6.r.r T3_1.r.r T4_1.l.r T5_3.r.l suffix9009 = some suffix9010 := by decide +kernel

private theorem ok_root_1_1_3_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_1.l.r.v).add T5_3.r.r.v) T1_5.r.r T2_6.r.r T3_1.r.r T4_1.l.r T5_3.r.r suffix9010 = some suffix9011 := by decide +kernel

private theorem ok_root_1_1_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_1.l.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.r T4_1.l T5_3.r suffix8744 = some suffix9011 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_6.r T3_1.r T4_1.l T5_3.r suffix8745 = some suffix9011
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8991)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8927)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8778)
            · exact ok_root_1_1_3_b29_b0
            · exact ok_root_1_1_3_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8830)
            · exact ok_root_1_1_3_b29_b2
            · exact ok_root_1_1_3_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
            · exact ok_root_1_1_3_b29_b4
            · exact ok_root_1_1_3_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_1_1_3_b29_b6
            · exact ok_root_1_1_3_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
            · exact ok_root_1_1_3_b29_b8
            · exact ok_root_1_1_3_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
            · exact ok_root_1_1_3_b29_b10
            · exact ok_root_1_1_3_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8988)
            · exact ok_root_1_1_3_b29_b12
            · exact ok_root_1_1_3_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8990)
            · exact ok_root_1_1_3_b29_b14
            · exact ok_root_1_1_3_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9003)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8992)
            · exact ok_root_1_1_3_b29_b16
            · exact ok_root_1_1_3_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8994)
            · exact ok_root_1_1_3_b29_b18
            · exact ok_root_1_1_3_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
            · exact ok_root_1_1_3_b29_b20
            · exact ok_root_1_1_3_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
            · exact ok_root_1_1_3_b29_b22
            · exact ok_root_1_1_3_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
            · exact ok_root_1_1_3_b29_b24
            · exact ok_root_1_1_3_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9006)
            · exact ok_root_1_1_3_b29_b26
            · exact ok_root_1_1_3_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9008)
            · exact ok_root_1_1_3_b29_b28
            · exact ok_root_1_1_3_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9010)
            · exact ok_root_1_1_3_b29_b30
            · exact ok_root_1_1_3_b29_b31

private theorem ok_root_1_1_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_1.r.v).add T5_3.l.v) T1_5.r T2_6.r T3_1.r T4_1.r T5_3.l suffix9011 = some suffix9016 := by decide +kernel

private theorem ok_root_1_1_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_1.r.v).add T5_3.r.v) T1_5.r T2_6.r T3_1.r T4_1.r T5_3.r suffix9016 = some suffix9032 := by decide +kernel

private theorem ok_root_1_1_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_1.v).add T5_3.v) T1_5 T2_6 T3_1 T4_1 T5_3 suffix6958 = some suffix9032 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_6 T3_1 T4_1 T5_3 suffix6959 = some suffix9032
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8356)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7682)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
            · exact ok_root_1_1_3_b0
            · exact ok_root_1_1_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7138)
            · exact ok_root_1_1_3_b2
            · exact ok_root_1_1_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7383)
            · exact ok_root_1_1_3_b4
            · exact ok_root_1_1_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7681)
            · exact ok_root_1_1_3_b6
            · exact ok_root_1_1_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7767)
            · exact ok_root_1_1_3_b8
            · exact ok_root_1_1_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
            · exact ok_root_1_1_3_b10
            · exact ok_root_1_1_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_1_1_3_b12
            · exact ok_root_1_1_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8349)
            · exact ok_root_1_1_3_b14
            · exact ok_root_1_1_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_1_1_3_b16
            · exact ok_root_1_1_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
            · exact ok_root_1_1_3_b18
            · exact ok_root_1_1_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8421)
            · exact ok_root_1_1_3_b20
            · exact ok_root_1_1_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_1_1_3_b22
            · exact ok_root_1_1_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8588)
            · exact ok_root_1_1_3_b24
            · exact ok_root_1_1_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8598)
            · exact ok_root_1_1_3_b26
            · exact ok_root_1_1_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8744)
            · exact ok_root_1_1_3_b28
            · exact ok_root_1_1_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9016)
            · exact ok_root_1_1_3_b30
            · exact ok_root_1_1_3_b31

private theorem ok_root_1_1_4 : run_root_1_1 T5_4 suffix9032 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_5 : run_root_1_1 T5_5 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_6 : run_root_1_1 T5_6 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_7 : run_root_1_1 T5_7 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_8 : run_root_1_1 T5_8 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_9 : run_root_1_1 T5_9 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_10 : run_root_1_1 T5_10 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1_11 : run_root_1_1 T5_11 suffix9087 = some suffix9087 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix6929 = some suffix9087 := by
  have h12 : allH [] run_root_1_1 suffix9087 = some suffix9087 := rfl
  have h11 := prepend (f := run_root_1_1) ok_root_1_1_11 h12
  have h10 := prepend (f := run_root_1_1) ok_root_1_1_10 h11
  have h9 := prepend (f := run_root_1_1) ok_root_1_1_9 h10
  have h8 := prepend (f := run_root_1_1) ok_root_1_1_8 h9
  have h7 := prepend (f := run_root_1_1) ok_root_1_1_7 h8
  have h6 := prepend (f := run_root_1_1) ok_root_1_1_6 h7
  have h5 := prepend (f := run_root_1_1) ok_root_1_1_5 h6
  have h4 := prepend (f := run_root_1_1) ok_root_1_1_4 h5
  have h3 := prepend (f := run_root_1_1) ok_root_1_1_3 h4
  have h2 := prepend (f := run_root_1_1) ok_root_1_1_2 h3
  have h1 := prepend (f := run_root_1_1) ok_root_1_1_1 h2
  have h0 := prepend (f := run_root_1_1) ok_root_1_1_0 h1
  exact h0

private theorem ok_root_1_2 : run_root_1 T4_2 suffix9087 = some suffix9091 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix9091 = some suffix9093 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix9093 = some suffix9095 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix9095 = some suffix9096 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix9096 = some suffix9096 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix9096 = some suffix9096 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix9096 = some suffix9096 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix9096 = some suffix9099 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix9099 = some suffix9102 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix9102 = some suffix9114 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix31 = some suffix9114 := by
  have h12 : allH [] run_root_1 suffix9114 = some suffix9114 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_2.v).add v.v) T1_5 T2_6 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix9114 = some suffix9259 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix9259 = some suffix9391 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix9391 = some suffix9395 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix9395 = some suffix9395 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix9395 = some suffix9395 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix9395 = some suffix9397 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix9397 = some suffix9480 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix9480 = some suffix9483 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix9483 = some suffix9485 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix9485 = some suffix9487 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix9487 = some suffix9487 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix9487 = some suffix9489 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9114 = some suffix9489 := by
  have h12 : allH [] run_root_2 suffix9489 = some suffix9489 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_3.v).add v.v) T1_5 T2_6 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9489 = some suffix9491 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix9491 = some suffix9493 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix9493 = some suffix9493 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix9493 = some suffix9493 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix9493 = some suffix9493 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix9493 = some suffix9498 := by decide +kernel

private noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_3.v).add T4_6.v).add v.v) T1_5 T2_6 T3_3 T4_6 v

private theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix9498 = some suffix9502 := by decide +kernel

private theorem ok_root_3_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.l T4_6.l T5_1.l suffix9503 = some suffix9584 := by decide +kernel

private theorem ok_root_3_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.l T4_6.l T5_1.r suffix9584 = some suffix9712 := by decide +kernel

private theorem ok_root_3_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.l suffix9712 = some suffix9846 := by decide +kernel

private theorem ok_root_3_6_1_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix9847 = some suffix9880 := by decide +kernel

private theorem ok_root_3_6_1_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix9880 = some suffix9905 := by decide +kernel

private theorem ok_root_3_6_1_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix9905 = some suffix9929 := by decide +kernel

private theorem ok_root_3_6_1_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix9929 = some suffix9930 := by decide +kernel

private theorem ok_root_3_6_1_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix9930 = some suffix9963 := by decide +kernel

private theorem ok_root_3_6_1_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix9963 = some suffix9996 := by decide +kernel

private theorem ok_root_3_6_1_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix9996 = some suffix10029 := by decide +kernel

private theorem ok_root_3_6_1_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix10029 = some suffix10058 := by decide +kernel

private theorem ok_root_3_6_1_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix10058 = some suffix10059 := by decide +kernel

private theorem ok_root_3_6_1_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix10059 = some suffix10060 := by decide +kernel

private theorem ok_root_3_6_1_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix10060 = some suffix10061 := by decide +kernel

private theorem ok_root_3_6_1_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix10061 = some suffix10062 := by decide +kernel

private theorem ok_root_3_6_1_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix10062 = some suffix10063 := by decide +kernel

private theorem ok_root_3_6_1_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix10063 = some suffix10092 := by decide +kernel

private theorem ok_root_3_6_1_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix10092 = some suffix10093 := by decide +kernel

private theorem ok_root_3_6_1_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix10093 = some suffix10106 := by decide +kernel

private theorem ok_root_3_6_1_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix10106 = some suffix10107 := by decide +kernel

private theorem ok_root_3_6_1_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix10107 = some suffix10108 := by decide +kernel

private theorem ok_root_3_6_1_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix10108 = some suffix10109 := by decide +kernel

private theorem ok_root_3_6_1_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix10109 = some suffix10110 := by decide +kernel

private theorem ok_root_3_6_1_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix10110 = some suffix10143 := by decide +kernel

private theorem ok_root_3_6_1_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_3_6_1_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix10144 = some suffix10175 := by decide +kernel

private theorem ok_root_3_6_1_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix10175 = some suffix10176 := by decide +kernel

private theorem ok_root_3_6_1_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix10176 = some suffix10177 := by decide +kernel

private theorem ok_root_3_6_1_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix10177 = some suffix10178 := by decide +kernel

private theorem ok_root_3_6_1_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix10178 = some suffix10179 := by decide +kernel

private theorem ok_root_3_6_1_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix10179 = some suffix10180 := by decide +kernel

private theorem ok_root_3_6_1_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix10180 = some suffix10181 := by decide +kernel

private theorem ok_root_3_6_1_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix10181 = some suffix10182 := by decide +kernel

private theorem ok_root_3_6_1_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix10182 = some suffix10183 := by decide +kernel

private theorem ok_root_3_6_1_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix10183 = some suffix10184 := by decide +kernel

private theorem ok_root_3_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.r suffix9846 = some suffix10184 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.r suffix9847 = some suffix10184
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
            · exact ok_root_3_6_1_b3_b0
            · exact ok_root_3_6_1_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
            · exact ok_root_3_6_1_b3_b2
            · exact ok_root_3_6_1_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
            · exact ok_root_3_6_1_b3_b4
            · exact ok_root_3_6_1_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
            · exact ok_root_3_6_1_b3_b6
            · exact ok_root_3_6_1_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10062)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10059)
            · exact ok_root_3_6_1_b3_b8
            · exact ok_root_3_6_1_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10061)
            · exact ok_root_3_6_1_b3_b10
            · exact ok_root_3_6_1_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10063)
            · exact ok_root_3_6_1_b3_b12
            · exact ok_root_3_6_1_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_3_6_1_b3_b14
            · exact ok_root_3_6_1_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
            · exact ok_root_3_6_1_b3_b16
            · exact ok_root_3_6_1_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
            · exact ok_root_3_6_1_b3_b18
            · exact ok_root_3_6_1_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_3_6_1_b3_b20
            · exact ok_root_3_6_1_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
            · exact ok_root_3_6_1_b3_b22
            · exact ok_root_3_6_1_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10177)
            · exact ok_root_3_6_1_b3_b24
            · exact ok_root_3_6_1_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
            · exact ok_root_3_6_1_b3_b26
            · exact ok_root_3_6_1_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
            · exact ok_root_3_6_1_b3_b28
            · exact ok_root_3_6_1_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
            · exact ok_root_3_6_1_b3_b30
            · exact ok_root_3_6_1_b3_b31

private theorem ok_root_3_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.r T4_6.l T5_1.l suffix10184 = some suffix10224 := by decide +kernel

private theorem ok_root_3_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.r T4_6.l T5_1.r suffix10224 = some suffix10351 := by decide +kernel

private theorem ok_root_3_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.r T4_6.r T5_1.l suffix10351 = some suffix10448 := by decide +kernel

private theorem ok_root_3_6_1_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.l suffix10449 = some suffix10482 := by decide +kernel

private theorem ok_root_3_6_1_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.r suffix10482 = some suffix10515 := by decide +kernel

private theorem ok_root_3_6_1_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.r T5_1.r.l suffix10515 = some suffix10548 := by decide +kernel

private theorem ok_root_3_6_1_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.r T5_1.r.r suffix10548 = some suffix10580 := by decide +kernel

private theorem ok_root_3_6_1_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.r.r T4_6.r.l T5_1.r.l suffix10580 = some suffix10613 := by decide +kernel

private theorem ok_root_3_6_1_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.r.r T4_6.r.l T5_1.r.r suffix10613 = some suffix10614 := by decide +kernel

private theorem ok_root_3_6_1_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.r.r T4_6.r.r T5_1.r.l suffix10614 = some suffix10634 := by decide +kernel

private theorem ok_root_3_6_1_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.r.r T4_6.r.r T5_1.r.r suffix10634 = some suffix10635 := by decide +kernel

private theorem ok_root_3_6_1_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.r.l T4_6.r.l T5_1.r.l suffix10635 = some suffix10668 := by decide +kernel

private theorem ok_root_3_6_1_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.r.l T4_6.r.l T5_1.r.r suffix10668 = some suffix10669 := by decide +kernel

private theorem ok_root_3_6_1_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.r.l T4_6.r.r T5_1.r.l suffix10669 = some suffix10670 := by decide +kernel

private theorem ok_root_3_6_1_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.r.l T4_6.r.r T5_1.r.r suffix10670 = some suffix10692 := by decide +kernel

private theorem ok_root_3_6_1_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.r.r T4_6.r.l T5_1.r.l suffix10692 = some suffix10693 := by decide +kernel

private theorem ok_root_3_6_1_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.r.r T4_6.r.l T5_1.r.r suffix10693 = some suffix10694 := by decide +kernel

private theorem ok_root_3_6_1_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.r.r T4_6.r.r T5_1.r.l suffix10694 = some suffix10695 := by decide +kernel

private theorem ok_root_3_6_1_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.r.r T4_6.r.r T5_1.r.r suffix10695 = some suffix10696 := by decide +kernel

private theorem ok_root_3_6_1_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.l suffix10696 = some suffix10728 := by decide +kernel

private theorem ok_root_3_6_1_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.r suffix10728 = some suffix10729 := by decide +kernel

private theorem ok_root_3_6_1_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.r.l T4_6.r.r T5_1.r.l suffix10729 = some suffix10762 := by decide +kernel

private theorem ok_root_3_6_1_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.r.l T4_6.r.r T5_1.r.r suffix10762 = some suffix10763 := by decide +kernel

private theorem ok_root_3_6_1_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.r.r T4_6.r.l T5_1.r.l suffix10763 = some suffix10785 := by decide +kernel

private theorem ok_root_3_6_1_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.r.r T4_6.r.l T5_1.r.r suffix10785 = some suffix10786 := by decide +kernel

private theorem ok_root_3_6_1_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.r.r T4_6.r.r T5_1.r.l suffix10786 = some suffix10787 := by decide +kernel

private theorem ok_root_3_6_1_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.r.r T4_6.r.r T5_1.r.r suffix10787 = some suffix10788 := by decide +kernel

private theorem ok_root_3_6_1_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.r.l T4_6.r.l T5_1.r.l suffix10788 = some suffix10809 := by decide +kernel

private theorem ok_root_3_6_1_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.r.l T4_6.r.l T5_1.r.r suffix10809 = some suffix10810 := by decide +kernel

private theorem ok_root_3_6_1_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.r.l T4_6.r.r T5_1.r.l suffix10810 = some suffix10811 := by decide +kernel

private theorem ok_root_3_6_1_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.r.l T4_6.r.r T5_1.r.r suffix10811 = some suffix10812 := by decide +kernel

private theorem ok_root_3_6_1_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.r.r T4_6.r.l T5_1.r.l suffix10812 = some suffix10820 := by decide +kernel

private theorem ok_root_3_6_1_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.r.r T4_6.r.l T5_1.r.r suffix10820 = some suffix10821 := by decide +kernel

private theorem ok_root_3_6_1_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.r.r T4_6.r.r T5_1.r.l suffix10821 = some suffix10822 := by decide +kernel

private theorem ok_root_3_6_1_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.r.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.r.r T4_6.r.r T5_1.r.r suffix10822 = some suffix10823 := by decide +kernel

private theorem ok_root_3_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.r T4_6.r T5_1.r suffix10448 = some suffix10823 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_3.r T4_6.r T5_1.r suffix10449 = some suffix10823
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10696)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10482)
            · exact ok_root_3_6_1_b7_b0
            · exact ok_root_3_6_1_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_3_6_1_b7_b2
            · exact ok_root_3_6_1_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10613)
            · exact ok_root_3_6_1_b7_b4
            · exact ok_root_3_6_1_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
            · exact ok_root_3_6_1_b7_b6
            · exact ok_root_3_6_1_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10668)
            · exact ok_root_3_6_1_b7_b8
            · exact ok_root_3_6_1_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10670)
            · exact ok_root_3_6_1_b7_b10
            · exact ok_root_3_6_1_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10693)
            · exact ok_root_3_6_1_b7_b12
            · exact ok_root_3_6_1_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10695)
            · exact ok_root_3_6_1_b7_b14
            · exact ok_root_3_6_1_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10788)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
            · exact ok_root_3_6_1_b7_b16
            · exact ok_root_3_6_1_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10762)
            · exact ok_root_3_6_1_b7_b18
            · exact ok_root_3_6_1_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10785)
            · exact ok_root_3_6_1_b7_b20
            · exact ok_root_3_6_1_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
            · exact ok_root_3_6_1_b7_b22
            · exact ok_root_3_6_1_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10809)
            · exact ok_root_3_6_1_b7_b24
            · exact ok_root_3_6_1_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10811)
            · exact ok_root_3_6_1_b7_b26
            · exact ok_root_3_6_1_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10820)
            · exact ok_root_3_6_1_b7_b28
            · exact ok_root_3_6_1_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10822)
            · exact ok_root_3_6_1_b7_b30
            · exact ok_root_3_6_1_b7_b31

private theorem ok_root_3_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.r T3_3.l T4_6.l T5_1.l suffix10823 = some suffix10824 := by decide +kernel

private theorem ok_root_3_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.r T3_3.l T4_6.l T5_1.r suffix10824 = some suffix10825 := by decide +kernel

private theorem ok_root_3_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.r T3_3.l T4_6.r T5_1.l suffix10825 = some suffix10826 := by decide +kernel

private theorem ok_root_3_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_6.r T3_3.l T4_6.r T5_1.r suffix10826 = some suffix10827 := by decide +kernel

private theorem ok_root_3_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.r T3_3.r T4_6.l T5_1.l suffix10827 = some suffix10828 := by decide +kernel

private theorem ok_root_3_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.r T3_3.r T4_6.l T5_1.r suffix10828 = some suffix10829 := by decide +kernel

private theorem ok_root_3_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.r T3_3.r T4_6.r T5_1.l suffix10829 = some suffix10830 := by decide +kernel

private theorem ok_root_3_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_6.r T3_3.r T4_6.r T5_1.r suffix10830 = some suffix10831 := by decide +kernel

private theorem ok_root_3_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_6.l T3_3.l T4_6.l T5_1.l suffix10831 = some suffix10832 := by decide +kernel

private theorem ok_root_3_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_6.l T3_3.l T4_6.l T5_1.r suffix10832 = some suffix10833 := by decide +kernel

private theorem ok_root_3_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_6.l T3_3.l T4_6.r T5_1.l suffix10833 = some suffix10836 := by decide +kernel

private theorem ok_root_3_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_6.l T3_3.l T4_6.r T5_1.r suffix10836 = some suffix10843 := by decide +kernel

private theorem ok_root_3_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_6.l T3_3.r T4_6.l T5_1.l suffix10843 = some suffix10844 := by decide +kernel

private theorem ok_root_3_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_6.l T3_3.r T4_6.l T5_1.r suffix10844 = some suffix10845 := by decide +kernel

private theorem ok_root_3_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_6.l T3_3.r T4_6.r T5_1.l suffix10845 = some suffix10850 := by decide +kernel

private theorem ok_root_3_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_6.l T3_3.r T4_6.r T5_1.r suffix10850 = some suffix10867 := by decide +kernel

private theorem ok_root_3_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_6.r T3_3.l T4_6.l T5_1.l suffix10867 = some suffix10867 := by decide +kernel

private theorem ok_root_3_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_6.r T3_3.l T4_6.l T5_1.r suffix10867 = some suffix10867 := by decide +kernel

private theorem ok_root_3_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_6.r T3_3.l T4_6.r T5_1.l suffix10867 = some suffix10867 := by decide +kernel

private theorem ok_root_3_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_6.r T3_3.l T4_6.r T5_1.r suffix10867 = some suffix10868 := by decide +kernel

private theorem ok_root_3_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_6.r T3_3.r T4_6.l T5_1.l suffix10868 = some suffix10868 := by decide +kernel

private theorem ok_root_3_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_6.r T3_3.r T4_6.l T5_1.r suffix10868 = some suffix10868 := by decide +kernel

private theorem ok_root_3_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_6.r T3_3.r T4_6.r T5_1.l suffix10868 = some suffix10869 := by decide +kernel

private theorem ok_root_3_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_6.r T3_3.r T4_6.r T5_1.r suffix10869 = some suffix10870 := by decide +kernel

private theorem ok_root_3_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_3.v).add T4_6.v).add T5_1.v) T1_5 T2_6 T3_3 T4_6 T5_1 suffix9502 = some suffix10870 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_6 T3_3 T4_6 T5_1 suffix9503 = some suffix10870
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10823)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9584)
            · exact ok_root_3_6_1_b0
            · exact ok_root_3_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
            · exact ok_root_3_6_1_b2
            · exact ok_root_3_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10224)
            · exact ok_root_3_6_1_b4
            · exact ok_root_3_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10448)
            · exact ok_root_3_6_1_b6
            · exact ok_root_3_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10824)
            · exact ok_root_3_6_1_b8
            · exact ok_root_3_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10826)
            · exact ok_root_3_6_1_b10
            · exact ok_root_3_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
            · exact ok_root_3_6_1_b12
            · exact ok_root_3_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
            · exact ok_root_3_6_1_b14
            · exact ok_root_3_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
            · exact ok_root_3_6_1_b16
            · exact ok_root_3_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10836)
            · exact ok_root_3_6_1_b18
            · exact ok_root_3_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10844)
            · exact ok_root_3_6_1_b20
            · exact ok_root_3_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10850)
            · exact ok_root_3_6_1_b22
            · exact ok_root_3_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
            · exact ok_root_3_6_1_b24
            · exact ok_root_3_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
            · exact ok_root_3_6_1_b26
            · exact ok_root_3_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
            · exact ok_root_3_6_1_b28
            · exact ok_root_3_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
            · exact ok_root_3_6_1_b30
            · exact ok_root_3_6_1_b31

private theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix10870 = some suffix10928 := by decide +kernel

private theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix10928 = some suffix10929 := by decide +kernel

private theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix10929 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix10930 = some suffix10930 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix9498 = some suffix10930 := by
  have h12 : allH [] run_root_3_6 suffix10930 = some suffix10930 := rfl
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

private theorem ok_root_3_7 : run_root_3 T4_7 suffix10930 = some suffix10990 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix10990 = some suffix11010 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix11010 = some suffix11037 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix11037 = some suffix11040 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix11040 = some suffix11040 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix9489 = some suffix11040 := by
  have h12 : allH [] run_root_3 suffix11040 = some suffix11040 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix11040 = some suffix11219 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix11219 = some suffix11238 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix11238 = some suffix11254 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix11254 = some suffix11286 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix11286 = some suffix11312 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix11312 = some suffix11319 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix11319 = some suffix11326 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11326 = some suffix11328 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_6.v) T1_5 T2_6 L3 L4 L5 suffix0 = some suffix11328 := by
  have h12 : allH [] run_root suffix11328 = some suffix11328 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_6 L3 L4 L5 hs_5_6 = true := by
  rw [Replay05_06.original]
  exact Replay05_06.checked
#print axioms sub2_5_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
