import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_0.v).add v.v) T1_2 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add v.v) T1_2 T2_0 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix50 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix50 = some suffix50 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix50 = some suffix51 := by decide +kernel

private noncomputable def run_root_1_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_5.v).add v.v) T1_2 T2_0 T3_1 T4_5 v

private theorem ok_root_1_5_0 : run_root_1_5 T5_0 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_5_1 : run_root_1_5 T5_1 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_5_2 : run_root_1_5 T5_2 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_5_3 : run_root_1_5 T5_3 suffix51 = some suffix55 := by decide +kernel

private theorem ok_root_1_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_5.l T5_4.l suffix56 = some suffix57 := by decide +kernel

private theorem ok_root_1_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_5.l T5_4.r suffix57 = some suffix57 := by decide +kernel

private theorem ok_root_1_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_5.r T5_4.l suffix57 = some suffix65 := by decide +kernel

private theorem ok_root_1_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_5.r T5_4.r suffix65 = some suffix73 := by decide +kernel

private theorem ok_root_1_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_5.l T5_4.l suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_1_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_5.l T5_4.r suffix73 = some suffix73 := by decide +kernel

private theorem ok_root_1_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_5.r T5_4.l suffix73 = some suffix74 := by decide +kernel

private theorem ok_root_1_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_5.r T5_4.r suffix74 = some suffix76 := by decide +kernel

private theorem ok_root_1_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_5.l T5_4.l suffix76 = some suffix76 := by decide +kernel

private theorem ok_root_1_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_5.l T5_4.r suffix76 = some suffix76 := by decide +kernel

private theorem ok_root_1_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_5.r T5_4.l suffix76 = some suffix76 := by decide +kernel

private theorem ok_root_1_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_5.r T5_4.r suffix76 = some suffix77 := by decide +kernel

private theorem ok_root_1_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_5.l T5_4.l suffix77 = some suffix77 := by decide +kernel

private theorem ok_root_1_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_5.l T5_4.r suffix77 = some suffix77 := by decide +kernel

private theorem ok_root_1_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_5.r T5_4.l suffix77 = some suffix77 := by decide +kernel

private theorem ok_root_1_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_5.r T5_4.r suffix77 = some suffix77 := by decide +kernel

private theorem ok_root_1_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_5.l T5_4.l suffix77 = some suffix80 := by decide +kernel

private theorem ok_root_1_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_5.l T5_4.r suffix80 = some suffix81 := by decide +kernel

private theorem ok_root_1_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_5.r T5_4.l suffix81 = some suffix189 := by decide +kernel

private theorem ok_root_1_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_5.r T5_4.r suffix189 = some suffix430 := by decide +kernel

private theorem ok_root_1_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_5.l T5_4.l suffix430 = some suffix431 := by decide +kernel

private theorem ok_root_1_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_5.l T5_4.r suffix431 = some suffix432 := by decide +kernel

private theorem ok_root_1_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_5.r T5_4.l suffix432 = some suffix485 := by decide +kernel

private theorem ok_root_1_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_5.r T5_4.r suffix485 = some suffix612 := by decide +kernel

private theorem ok_root_1_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_5.l T5_4.l suffix612 = some suffix612 := by decide +kernel

private theorem ok_root_1_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_5.l T5_4.r suffix612 = some suffix613 := by decide +kernel

private theorem ok_root_1_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_5.r T5_4.l suffix613 = some suffix616 := by decide +kernel

private theorem ok_root_1_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_5.r T5_4.r suffix616 = some suffix676 := by decide +kernel

private theorem ok_root_1_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_5.l T5_4.l suffix676 = some suffix676 := by decide +kernel

private theorem ok_root_1_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_5.l T5_4.r suffix676 = some suffix676 := by decide +kernel

private theorem ok_root_1_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_5.r T5_4.l suffix676 = some suffix678 := by decide +kernel

private theorem ok_root_1_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_5.r T5_4.r suffix678 = some suffix715 := by decide +kernel

private theorem ok_root_1_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_5.v).add T5_4.v) T1_2 T2_0 T3_1 T4_5 T5_4 suffix55 = some suffix715 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_0 T3_1 T4_5 T5_4 suffix56 = some suffix715
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix57)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix57)
            · exact ok_root_1_5_4_b0
            · exact ok_root_1_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
            · exact ok_root_1_5_4_b2
            · exact ok_root_1_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_5_4_b4
            · exact ok_root_1_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_5_4_b6
            · exact ok_root_1_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
            · exact ok_root_1_5_4_b8
            · exact ok_root_1_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
            · exact ok_root_1_5_4_b10
            · exact ok_root_1_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
            · exact ok_root_1_5_4_b12
            · exact ok_root_1_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
            · exact ok_root_1_5_4_b14
            · exact ok_root_1_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix81)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix80)
            · exact ok_root_1_5_4_b16
            · exact ok_root_1_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix189)
            · exact ok_root_1_5_4_b18
            · exact ok_root_1_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
            · exact ok_root_1_5_4_b20
            · exact ok_root_1_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
            · exact ok_root_1_5_4_b22
            · exact ok_root_1_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
            · exact ok_root_1_5_4_b24
            · exact ok_root_1_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_1_5_4_b26
            · exact ok_root_1_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
            · exact ok_root_1_5_4_b28
            · exact ok_root_1_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
            · exact ok_root_1_5_4_b30
            · exact ok_root_1_5_4_b31

private theorem ok_root_1_5_5 : run_root_1_5 T5_5 suffix715 = some suffix781 := by decide +kernel

private theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_5_11 : run_root_1_5 T5_11 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix51 = some suffix781 := by
  have h12 : allH [] run_root_1_5 suffix781 = some suffix781 := rfl
  have h11 := prepend (f := run_root_1_5) ok_root_1_5_11 h12
  have h10 := prepend (f := run_root_1_5) ok_root_1_5_10 h11
  have h9 := prepend (f := run_root_1_5) ok_root_1_5_9 h10
  have h8 := prepend (f := run_root_1_5) ok_root_1_5_8 h9
  have h7 := prepend (f := run_root_1_5) ok_root_1_5_7 h8
  have h6 := prepend (f := run_root_1_5) ok_root_1_5_6 h7
  have h5 := prepend (f := run_root_1_5) ok_root_1_5_5 h6
  have h4 := prepend (f := run_root_1_5) ok_root_1_5_4 h5
  have h3 := prepend (f := run_root_1_5) ok_root_1_5_3 h4
  have h2 := prepend (f := run_root_1_5) ok_root_1_5_2 h3
  have h1 := prepend (f := run_root_1_5) ok_root_1_5_1 h2
  have h0 := prepend (f := run_root_1_5) ok_root_1_5_0 h1
  exact h0

private noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_6.v).add v.v) T1_2 T2_0 T3_1 T4_6 v

private theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix781 = some suffix781 := by decide +kernel

private theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix781 = some suffix782 := by decide +kernel

private theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix782 = some suffix783 := by decide +kernel

private theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix783 = some suffix789 := by decide +kernel

private theorem ok_root_1_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_4.l suffix790 = some suffix801 := by decide +kernel

private theorem ok_root_1_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_4.r suffix801 = some suffix818 := by decide +kernel

private theorem ok_root_1_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_4.l suffix818 = some suffix819 := by decide +kernel

private theorem ok_root_1_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_4.r suffix819 = some suffix826 := by decide +kernel

private theorem ok_root_1_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_4.l suffix826 = some suffix827 := by decide +kernel

private theorem ok_root_1_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_4.r suffix827 = some suffix834 := by decide +kernel

private theorem ok_root_1_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_4.l suffix834 = some suffix835 := by decide +kernel

private theorem ok_root_1_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_4.r suffix835 = some suffix836 := by decide +kernel

private theorem ok_root_1_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_4.l suffix836 = some suffix837 := by decide +kernel

private theorem ok_root_1_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_4.r suffix837 = some suffix838 := by decide +kernel

private theorem ok_root_1_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_4.l suffix838 = some suffix838 := by decide +kernel

private theorem ok_root_1_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_4.r suffix838 = some suffix839 := by decide +kernel

private theorem ok_root_1_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_4.l suffix839 = some suffix839 := by decide +kernel

private theorem ok_root_1_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_4.r suffix839 = some suffix840 := by decide +kernel

private theorem ok_root_1_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_4.l suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_1_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_4.r suffix840 = some suffix841 := by decide +kernel

private theorem ok_root_1_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.l suffix841 = some suffix962 := by decide +kernel

private theorem ok_root_1_6_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix963 = some suffix964 := by decide +kernel

private theorem ok_root_1_6_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix964 = some suffix965 := by decide +kernel

private theorem ok_root_1_6_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix965 = some suffix966 := by decide +kernel

private theorem ok_root_1_6_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix966 = some suffix967 := by decide +kernel

private theorem ok_root_1_6_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix967 = some suffix1000 := by decide +kernel

private theorem ok_root_1_6_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix1000 = some suffix1026 := by decide +kernel

private theorem ok_root_1_6_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix1026 = some suffix1059 := by decide +kernel

private theorem ok_root_1_6_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix1059 = some suffix1083 := by decide +kernel

private theorem ok_root_1_6_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix1083 = some suffix1084 := by decide +kernel

private theorem ok_root_1_6_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix1084 = some suffix1085 := by decide +kernel

private theorem ok_root_1_6_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix1085 = some suffix1086 := by decide +kernel

private theorem ok_root_1_6_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix1086 = some suffix1087 := by decide +kernel

private theorem ok_root_1_6_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix1087 = some suffix1120 := by decide +kernel

private theorem ok_root_1_6_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix1120 = some suffix1152 := by decide +kernel

private theorem ok_root_1_6_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix1152 = some suffix1184 := by decide +kernel

private theorem ok_root_1_6_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix1184 = some suffix1217 := by decide +kernel

private theorem ok_root_1_6_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix1217 = some suffix1218 := by decide +kernel

private theorem ok_root_1_6_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix1218 = some suffix1219 := by decide +kernel

private theorem ok_root_1_6_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix1219 = some suffix1220 := by decide +kernel

private theorem ok_root_1_6_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix1220 = some suffix1221 := by decide +kernel

private theorem ok_root_1_6_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix1221 = some suffix1254 := by decide +kernel

private theorem ok_root_1_6_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix1254 = some suffix1287 := by decide +kernel

private theorem ok_root_1_6_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix1287 = some suffix1320 := by decide +kernel

private theorem ok_root_1_6_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix1320 = some suffix1353 := by decide +kernel

private theorem ok_root_1_6_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix1353 = some suffix1354 := by decide +kernel

private theorem ok_root_1_6_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix1354 = some suffix1355 := by decide +kernel

private theorem ok_root_1_6_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix1355 = some suffix1356 := by decide +kernel

private theorem ok_root_1_6_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix1356 = some suffix1357 := by decide +kernel

private theorem ok_root_1_6_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix1357 = some suffix1390 := by decide +kernel

private theorem ok_root_1_6_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix1390 = some suffix1423 := by decide +kernel

private theorem ok_root_1_6_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix1423 = some suffix1456 := by decide +kernel

private theorem ok_root_1_6_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix1456 = some suffix1489 := by decide +kernel

private theorem ok_root_1_6_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.r suffix962 = some suffix1489 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.r suffix963 = some suffix1489
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_1_6_4_b17_b0
            · exact ok_root_1_6_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_1_6_4_b17_b2
            · exact ok_root_1_6_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_1_6_4_b17_b4
            · exact ok_root_1_6_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_1_6_4_b17_b6
            · exact ok_root_1_6_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
            · exact ok_root_1_6_4_b17_b8
            · exact ok_root_1_6_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
            · exact ok_root_1_6_4_b17_b10
            · exact ok_root_1_6_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1120)
            · exact ok_root_1_6_4_b17_b12
            · exact ok_root_1_6_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_1_6_4_b17_b14
            · exact ok_root_1_6_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
            · exact ok_root_1_6_4_b17_b16
            · exact ok_root_1_6_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_1_6_4_b17_b18
            · exact ok_root_1_6_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1254)
            · exact ok_root_1_6_4_b17_b20
            · exact ok_root_1_6_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_1_6_4_b17_b22
            · exact ok_root_1_6_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_1_6_4_b17_b24
            · exact ok_root_1_6_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1356)
            · exact ok_root_1_6_4_b17_b26
            · exact ok_root_1_6_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_1_6_4_b17_b28
            · exact ok_root_1_6_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_1_6_4_b17_b30
            · exact ok_root_1_6_4_b17_b31

private theorem ok_root_1_6_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_4.l suffix1489 = some suffix1498 := by decide +kernel

private theorem ok_root_1_6_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_4.r suffix1498 = some suffix1629 := by decide +kernel

private theorem ok_root_1_6_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.l suffix1629 = some suffix1764 := by decide +kernel

private theorem ok_root_1_6_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix1765 = some suffix1787 := by decide +kernel

private theorem ok_root_1_6_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix1787 = some suffix1794 := by decide +kernel

private theorem ok_root_1_6_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix1794 = some suffix1815 := by decide +kernel

private theorem ok_root_1_6_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix1815 = some suffix1826 := by decide +kernel

private theorem ok_root_1_6_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix1826 = some suffix1827 := by decide +kernel

private theorem ok_root_1_6_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_1_6_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix1827 = some suffix1828 := by decide +kernel

private theorem ok_root_1_6_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_1_6_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix1829 = some suffix1852 := by decide +kernel

private theorem ok_root_1_6_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix1852 = some suffix1870 := by decide +kernel

private theorem ok_root_1_6_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix1870 = some suffix1894 := by decide +kernel

private theorem ok_root_1_6_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix1894 = some suffix1918 := by decide +kernel

private theorem ok_root_1_6_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix1918 = some suffix1919 := by decide +kernel

private theorem ok_root_1_6_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix1919 = some suffix1920 := by decide +kernel

private theorem ok_root_1_6_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix1920 = some suffix1921 := by decide +kernel

private theorem ok_root_1_6_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix1921 = some suffix1922 := by decide +kernel

private theorem ok_root_1_6_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix1922 = some suffix1955 := by decide +kernel

private theorem ok_root_1_6_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix1955 = some suffix1980 := by decide +kernel

private theorem ok_root_1_6_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix1980 = some suffix2013 := by decide +kernel

private theorem ok_root_1_6_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix2013 = some suffix2044 := by decide +kernel

private theorem ok_root_1_6_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix2044 = some suffix2063 := by decide +kernel

private theorem ok_root_1_6_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix2063 = some suffix2064 := by decide +kernel

private theorem ok_root_1_6_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix2064 = some suffix2075 := by decide +kernel

private theorem ok_root_1_6_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix2075 = some suffix2076 := by decide +kernel

private theorem ok_root_1_6_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix2076 = some suffix2109 := by decide +kernel

private theorem ok_root_1_6_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix2109 = some suffix2142 := by decide +kernel

private theorem ok_root_1_6_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix2142 = some suffix2175 := by decide +kernel

private theorem ok_root_1_6_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix2175 = some suffix2208 := by decide +kernel

private theorem ok_root_1_6_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix2208 = some suffix2232 := by decide +kernel

private theorem ok_root_1_6_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix2232 = some suffix2254 := by decide +kernel

private theorem ok_root_1_6_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix2254 = some suffix2277 := by decide +kernel

private theorem ok_root_1_6_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix2277 = some suffix2302 := by decide +kernel

private theorem ok_root_1_6_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.r suffix1764 = some suffix2302 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_0.l T3_1.r T4_6.l T5_4.r suffix1765 = some suffix2302
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1787)
            · exact ok_root_1_6_4_b21_b0
            · exact ok_root_1_6_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
            · exact ok_root_1_6_4_b21_b2
            · exact ok_root_1_6_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_1_6_4_b21_b4
            · exact ok_root_1_6_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_1_6_4_b21_b6
            · exact ok_root_1_6_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
            · exact ok_root_1_6_4_b21_b8
            · exact ok_root_1_6_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
            · exact ok_root_1_6_4_b21_b10
            · exact ok_root_1_6_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
            · exact ok_root_1_6_4_b21_b12
            · exact ok_root_1_6_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
            · exact ok_root_1_6_4_b21_b14
            · exact ok_root_1_6_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2076)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_1_6_4_b21_b16
            · exact ok_root_1_6_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
            · exact ok_root_1_6_4_b21_b18
            · exact ok_root_1_6_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
            · exact ok_root_1_6_4_b21_b20
            · exact ok_root_1_6_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
            · exact ok_root_1_6_4_b21_b22
            · exact ok_root_1_6_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_1_6_4_b21_b24
            · exact ok_root_1_6_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_1_6_4_b21_b26
            · exact ok_root_1_6_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_1_6_4_b21_b28
            · exact ok_root_1_6_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_1_6_4_b21_b30
            · exact ok_root_1_6_4_b21_b31

private theorem ok_root_1_6_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_4.l suffix2302 = some suffix2308 := by decide +kernel

private theorem ok_root_1_6_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_4.r suffix2308 = some suffix2431 := by decide +kernel

private theorem ok_root_1_6_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_4.l suffix2431 = some suffix2432 := by decide +kernel

private theorem ok_root_1_6_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_4.r suffix2432 = some suffix2649 := by decide +kernel

private theorem ok_root_1_6_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_4.l suffix2649 = some suffix2650 := by decide +kernel

private theorem ok_root_1_6_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_4.r suffix2650 = some suffix2699 := by decide +kernel

private theorem ok_root_1_6_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_4.l suffix2699 = some suffix2706 := by decide +kernel

private theorem ok_root_1_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_4.r suffix2706 = some suffix2946 := by decide +kernel

private theorem ok_root_1_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_4.l suffix2946 = some suffix2947 := by decide +kernel

private theorem ok_root_1_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_4.r suffix2947 = some suffix3021 := by decide +kernel

private theorem ok_root_1_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_6.v).add T5_4.v) T1_2 T2_0 T3_1 T4_6 T5_4 suffix789 = some suffix3021 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_0 T3_1 T4_6 T5_4 suffix790 = some suffix3021
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
            · exact ok_root_1_6_4_b0
            · exact ok_root_1_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_1_6_4_b2
            · exact ok_root_1_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_1_6_4_b4
            · exact ok_root_1_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_1_6_4_b6
            · exact ok_root_1_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix837)
            · exact ok_root_1_6_4_b8
            · exact ok_root_1_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
            · exact ok_root_1_6_4_b10
            · exact ok_root_1_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
            · exact ok_root_1_6_4_b12
            · exact ok_root_1_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_1_6_4_b14
            · exact ok_root_1_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_1_6_4_b16
            · exact ok_root_1_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
            · exact ok_root_1_6_4_b18
            · exact ok_root_1_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_1_6_4_b20
            · exact ok_root_1_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2308)
            · exact ok_root_1_6_4_b22
            · exact ok_root_1_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
            · exact ok_root_1_6_4_b24
            · exact ok_root_1_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_1_6_4_b26
            · exact ok_root_1_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_1_6_4_b28
            · exact ok_root_1_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_1_6_4_b30
            · exact ok_root_1_6_4_b31

private theorem ok_root_1_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_5.l suffix3022 = some suffix3023 := by decide +kernel

private theorem ok_root_1_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_5.r suffix3023 = some suffix3023 := by decide +kernel

private theorem ok_root_1_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_5.l suffix3023 = some suffix3024 := by decide +kernel

private theorem ok_root_1_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_5.r suffix3024 = some suffix3024 := by decide +kernel

private theorem ok_root_1_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_5.l suffix3024 = some suffix3025 := by decide +kernel

private theorem ok_root_1_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_5.r suffix3025 = some suffix3025 := by decide +kernel

private theorem ok_root_1_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_5.l suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_1_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_5.r suffix3026 = some suffix3026 := by decide +kernel

private theorem ok_root_1_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_5.l suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_1_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_5.r suffix3027 = some suffix3027 := by decide +kernel

private theorem ok_root_1_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_5.l suffix3027 = some suffix3028 := by decide +kernel

private theorem ok_root_1_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_5.r suffix3028 = some suffix3028 := by decide +kernel

private theorem ok_root_1_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_5.l suffix3028 = some suffix3029 := by decide +kernel

private theorem ok_root_1_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_5.r suffix3029 = some suffix3029 := by decide +kernel

private theorem ok_root_1_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_5.l suffix3029 = some suffix3030 := by decide +kernel

private theorem ok_root_1_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_5.r suffix3030 = some suffix3030 := by decide +kernel

private theorem ok_root_1_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_5.l suffix3030 = some suffix3127 := by decide +kernel

private theorem ok_root_1_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_5.r suffix3127 = some suffix3127 := by decide +kernel

private theorem ok_root_1_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_5.l suffix3127 = some suffix3175 := by decide +kernel

private theorem ok_root_1_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.l T4_6.r T5_5.r suffix3175 = some suffix3176 := by decide +kernel

private theorem ok_root_1_6_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_5.l suffix3176 = some suffix3255 := by decide +kernel

private theorem ok_root_1_6_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.r T4_6.l T5_5.r suffix3255 = some suffix3255 := by decide +kernel

private theorem ok_root_1_6_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_5.l suffix3255 = some suffix3292 := by decide +kernel

private theorem ok_root_1_6_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.l T3_1.r T4_6.r T5_5.r suffix3292 = some suffix3293 := by decide +kernel

private theorem ok_root_1_6_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_5.l suffix3293 = some suffix3466 := by decide +kernel

private theorem ok_root_1_6_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.l T4_6.l T5_5.r suffix3466 = some suffix3467 := by decide +kernel

private theorem ok_root_1_6_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_5.l suffix3467 = some suffix3586 := by decide +kernel

private theorem ok_root_1_6_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.l T4_6.r T5_5.r suffix3586 = some suffix3587 := by decide +kernel

private theorem ok_root_1_6_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_5.l suffix3587 = some suffix3770 := by decide +kernel

private theorem ok_root_1_6_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.r T4_6.l T5_5.r suffix3770 = some suffix3771 := by decide +kernel

private theorem ok_root_1_6_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_5.l suffix3771 = some suffix3900 := by decide +kernel

private theorem ok_root_1_6_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_2.r T2_0.r T3_1.r T4_6.r T5_5.r suffix3900 = some suffix3902 := by decide +kernel

private theorem ok_root_1_6_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_2 T2_0 T3_1 T4_6 T5_5 suffix3021 = some suffix3902 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_0 T3_1 T4_6 T5_5 suffix3022 = some suffix3902
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3175)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3586)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3900)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

private theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix3902 = some suffix3903 := by decide +kernel

private theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix3903 = some suffix3903 := by decide +kernel

private theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix3903 = some suffix3903 := by decide +kernel

private theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix3903 = some suffix3903 := by decide +kernel

private theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix3903 = some suffix3903 := by decide +kernel

private theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix3903 = some suffix3903 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix781 = some suffix3903 := by
  have h12 : allH [] run_root_1_6 suffix3903 = some suffix3903 := rfl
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

private theorem ok_root_1_7 : run_root_1 T4_7 suffix3903 = some suffix3924 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix3924 = some suffix3927 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix3927 = some suffix3930 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix3930 = some suffix3933 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix3933 = some suffix3934 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix49 = some suffix3934 := by
  have h12 : allH [] run_root_1 suffix3934 = some suffix3934 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix3934 = some suffix3973 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3973 = some suffix3999 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_0.v).add T3_4.v).add v.v) T1_2 T2_0 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix3999 = some suffix3999 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix3999 = some suffix3999 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix3999 = some suffix3999 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix3999 = some suffix3999 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix3999 = some suffix4000 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix4000 = some suffix4108 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix4108 = some suffix4311 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix4311 = some suffix4314 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix4314 = some suffix4314 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix4314 = some suffix4314 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix4314 = some suffix4314 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix4314 = some suffix4314 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix3999 = some suffix4314 := by
  have h12 : allH [] run_root_4 suffix4314 = some suffix4314 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix4314 = some suffix4340 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4340 = some suffix4355 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4355 = some suffix4403 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4403 = some suffix4555 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4555 = some suffix4618 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4618 = some suffix4637 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4637 = some suffix4644 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_0.v) T1_2 T2_0 L3 L4 L5 suffix0 = some suffix4644 := by
  have h12 : allH [] run_root suffix4644 = some suffix4644 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_0 L3 L4 L5 hs_2_0 = true := by
  rw [Replay02_00.original]
  exact Replay02_00.checked
#print axioms sub2_2_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
