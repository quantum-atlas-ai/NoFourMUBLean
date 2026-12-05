import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_5.v).add v.v) T1_5 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_1.v).add v.v) T1_5 T2_5 T3_1 v L5

private noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_1.v).add T4_0.v).add v.v) T1_5 T2_5 T3_1 T4_0 v

private theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_1_0_2 : run_root_1_0 T5_2 suffix18 = some suffix84 := by decide +kernel

private theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.l T4_0.l T5_3.l suffix85 = some suffix86 := by decide +kernel

private theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.l T4_0.l T5_3.r suffix86 = some suffix87 := by decide +kernel

private theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.l T4_0.r T5_3.l suffix87 = some suffix88 := by decide +kernel

private theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.l T4_0.r T5_3.r suffix88 = some suffix89 := by decide +kernel

private theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.r T4_0.l T5_3.l suffix89 = some suffix90 := by decide +kernel

private theorem ok_root_1_0_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.r T4_0.l T5_3.r suffix90 = some suffix91 := by decide +kernel

private theorem ok_root_1_0_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.r T4_0.r T5_3.l suffix91 = some suffix92 := by decide +kernel

private theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.r T4_0.r T5_3.r suffix92 = some suffix93 := by decide +kernel

private theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.l T4_0.l T5_3.l suffix93 = some suffix178 := by decide +kernel

private theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.l T4_0.l T5_3.r suffix178 = some suffix224 := by decide +kernel

private theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.l T4_0.r T5_3.l suffix224 = some suffix358 := by decide +kernel

private theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.l T4_0.r T5_3.r suffix358 = some suffix445 := by decide +kernel

private theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.r T4_0.l T5_3.l suffix445 = some suffix524 := by decide +kernel

private theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.r T4_0.l T5_3.r suffix524 = some suffix579 := by decide +kernel

private theorem ok_root_1_0_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.r T4_0.r T5_3.l suffix579 = some suffix744 := by decide +kernel

private theorem ok_root_1_0_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.r T4_0.r T5_3.r suffix744 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.l T4_0.l T5_3.l suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.l T4_0.l T5_3.r suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.l T4_0.r T5_3.l suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.l T4_0.r T5_3.r suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.r T4_0.l T5_3.l suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.r T4_0.l T5_3.r suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.r T4_0.r T5_3.l suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.r T4_0.r T5_3.r suffix905 = some suffix905 := by decide +kernel

private theorem ok_root_1_0_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.l T4_0.l T5_3.l suffix905 = some suffix906 := by decide +kernel

private theorem ok_root_1_0_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.l T4_0.l T5_3.r suffix906 = some suffix907 := by decide +kernel

private theorem ok_root_1_0_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.l T4_0.r T5_3.l suffix907 = some suffix908 := by decide +kernel

private theorem ok_root_1_0_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.l T4_0.r T5_3.r suffix908 = some suffix912 := by decide +kernel

private theorem ok_root_1_0_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.r T4_0.l T5_3.l suffix912 = some suffix912 := by decide +kernel

private theorem ok_root_1_0_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.r T4_0.l T5_3.r suffix912 = some suffix913 := by decide +kernel

private theorem ok_root_1_0_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.r T4_0.r T5_3.l suffix913 = some suffix914 := by decide +kernel

private theorem ok_root_1_0_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.r T4_0.r T5_3.r suffix914 = some suffix921 := by decide +kernel

private theorem ok_root_1_0_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_1.v).add T4_0.v).add T5_3.v) T1_5 T2_5 T3_1 T4_0 T5_3 suffix84 = some suffix921 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_5 T3_1 T4_0 T5_3 suffix85 = some suffix921
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix93)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix89)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix87)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix86)
            · exact ok_root_1_0_3_b0
            · exact ok_root_1_0_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix88)
            · exact ok_root_1_0_3_b2
            · exact ok_root_1_0_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix91)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix90)
            · exact ok_root_1_0_3_b4
            · exact ok_root_1_0_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix92)
            · exact ok_root_1_0_3_b6
            · exact ok_root_1_0_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix178)
            · exact ok_root_1_0_3_b8
            · exact ok_root_1_0_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_1_0_3_b10
            · exact ok_root_1_0_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_1_0_3_b12
            · exact ok_root_1_0_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix744)
            · exact ok_root_1_0_3_b14
            · exact ok_root_1_0_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b16
            · exact ok_root_1_0_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b18
            · exact ok_root_1_0_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b20
            · exact ok_root_1_0_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b22
            · exact ok_root_1_0_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_0_3_b24
            · exact ok_root_1_0_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_1_0_3_b26
            · exact ok_root_1_0_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
            · exact ok_root_1_0_3_b28
            · exact ok_root_1_0_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
            · exact ok_root_1_0_3_b30
            · exact ok_root_1_0_3_b31

private theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix921 = some suffix934 := by decide +kernel

private theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix934 = some suffix935 := by decide +kernel

private theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix935 = some suffix935 := by decide +kernel

private theorem ok_root_1_0 : run_root_1 T4_0 suffix18 = some suffix935 := by
  have h12 : allH [] run_root_1_0 suffix935 = some suffix935 := rfl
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

private theorem ok_root_1_1 : run_root_1 T4_1 suffix935 = some suffix961 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix961 = some suffix961 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix961 = some suffix961 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix961 = some suffix961 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix961 = some suffix963 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix963 = some suffix965 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix965 = some suffix965 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix965 = some suffix965 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix965 = some suffix965 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix965 = some suffix965 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix965 = some suffix973 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix18 = some suffix973 := by
  have h12 : allH [] run_root_1 suffix973 = some suffix973 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_2.v).add v.v) T1_5 T2_5 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix973 = some suffix989 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix989 = some suffix994 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix994 = some suffix994 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix994 = some suffix994 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix994 = some suffix994 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix994 = some suffix1003 := by decide +kernel

private noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_2.v).add T4_6.v).add v.v) T1_5 T2_5 T3_2 T4_6 v

private theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix1003 = some suffix1034 := by decide +kernel

private theorem ok_root_2_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.l T4_6.l T5_1.l suffix1035 = some suffix1036 := by decide +kernel

private theorem ok_root_2_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.l T4_6.l T5_1.r suffix1036 = some suffix1036 := by decide +kernel

private theorem ok_root_2_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.l T4_6.r T5_1.l suffix1036 = some suffix1036 := by decide +kernel

private theorem ok_root_2_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.l T4_6.r T5_1.r suffix1036 = some suffix1036 := by decide +kernel

private theorem ok_root_2_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.r T4_6.l T5_1.l suffix1036 = some suffix1046 := by decide +kernel

private theorem ok_root_2_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.r T4_6.l T5_1.r suffix1046 = some suffix1047 := by decide +kernel

private theorem ok_root_2_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.r T4_6.r T5_1.l suffix1047 = some suffix1060 := by decide +kernel

private theorem ok_root_2_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.r T4_6.r T5_1.r suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_2_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.l T4_6.l T5_1.l suffix1061 = some suffix1063 := by decide +kernel

private theorem ok_root_2_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.l T4_6.l T5_1.r suffix1063 = some suffix1063 := by decide +kernel

private theorem ok_root_2_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.l T4_6.r T5_1.l suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_2_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.l T4_6.r T5_1.r suffix1064 = some suffix1064 := by decide +kernel

private theorem ok_root_2_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.r T4_6.l T5_1.l suffix1064 = some suffix1220 := by decide +kernel

private theorem ok_root_2_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.r T4_6.l T5_1.r suffix1220 = some suffix1249 := by decide +kernel

private theorem ok_root_2_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.r T4_6.r T5_1.l suffix1249 = some suffix1401 := by decide +kernel

private theorem ok_root_2_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.r T4_6.r T5_1.r suffix1401 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_2.l T4_6.l T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_2.l T4_6.l T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_2.l T4_6.r T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_2.l T4_6.r T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_2.r T4_6.l T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_2.r T4_6.l T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_2.r T4_6.r T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_2.r T4_6.r T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_2.l T4_6.l T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_2.l T4_6.l T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_2.l T4_6.r T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_2.l T4_6.r T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_2.r T4_6.l T5_1.l suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_2.r T4_6.l T5_1.r suffix1439 = some suffix1439 := by decide +kernel

private theorem ok_root_2_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_2.r T4_6.r T5_1.l suffix1439 = some suffix1440 := by decide +kernel

private theorem ok_root_2_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_2.r T4_6.r T5_1.r suffix1440 = some suffix1440 := by decide +kernel

private theorem ok_root_2_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_2.v).add T4_6.v).add T5_1.v) T1_5 T2_5 T3_2 T4_6 T5_1 suffix1034 = some suffix1440 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_5 T3_2 T4_6 T5_1 suffix1035 = some suffix1440
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
            · exact ok_root_2_6_1_b0
            · exact ok_root_2_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
            · exact ok_root_2_6_1_b2
            · exact ok_root_2_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_2_6_1_b4
            · exact ok_root_2_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_6_1_b6
            · exact ok_root_2_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_2_6_1_b8
            · exact ok_root_2_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
            · exact ok_root_2_6_1_b10
            · exact ok_root_2_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
            · exact ok_root_2_6_1_b12
            · exact ok_root_2_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
            · exact ok_root_2_6_1_b14
            · exact ok_root_2_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b16
            · exact ok_root_2_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b18
            · exact ok_root_2_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b20
            · exact ok_root_2_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b22
            · exact ok_root_2_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b24
            · exact ok_root_2_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b26
            · exact ok_root_2_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
            · exact ok_root_2_6_1_b28
            · exact ok_root_2_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
            · exact ok_root_2_6_1_b30
            · exact ok_root_2_6_1_b31

private theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix1440 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix1441 = some suffix1441 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1003 = some suffix1441 := by
  have h12 : allH [] run_root_2_6 suffix1441 = some suffix1441 := rfl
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

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1441 = some suffix1447 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1447 = some suffix1449 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1450 = some suffix1450 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix973 = some suffix1451 := by
  have h12 : allH [] run_root_2 suffix1451 = some suffix1451 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_3.v).add v.v) T1_5 T2_5 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1451 = some suffix1453 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1453 = some suffix1453 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1453 = some suffix1453 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1453 = some suffix1453 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1453 = some suffix1453 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1453 = some suffix1461 := by decide +kernel

private noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_3.v).add T4_6.v).add v.v) T1_5 T2_5 T3_3 T4_6 v

private theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix1461 = some suffix1492 := by decide +kernel

private theorem ok_root_3_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_3.l T4_6.l T5_1.l suffix1493 = some suffix1510 := by decide +kernel

private theorem ok_root_3_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_3.l T4_6.l T5_1.r suffix1510 = some suffix1513 := by decide +kernel

private theorem ok_root_3_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_3.l T4_6.r T5_1.l suffix1513 = some suffix1536 := by decide +kernel

private theorem ok_root_3_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_3.l T4_6.r T5_1.r suffix1536 = some suffix1543 := by decide +kernel

private theorem ok_root_3_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_3.r T4_6.l T5_1.l suffix1543 = some suffix1546 := by decide +kernel

private theorem ok_root_3_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_3.r T4_6.l T5_1.r suffix1546 = some suffix1547 := by decide +kernel

private theorem ok_root_3_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_3.r T4_6.r T5_1.l suffix1547 = some suffix1554 := by decide +kernel

private theorem ok_root_3_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_3.r T4_6.r T5_1.r suffix1554 = some suffix1555 := by decide +kernel

private theorem ok_root_3_6_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.l suffix1556 = some suffix1557 := by decide +kernel

private theorem ok_root_3_6_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.r suffix1557 = some suffix1558 := by decide +kernel

private theorem ok_root_3_6_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.l suffix1558 = some suffix1591 := by decide +kernel

private theorem ok_root_3_6_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.r suffix1591 = some suffix1624 := by decide +kernel

private theorem ok_root_3_6_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.l suffix1624 = some suffix1625 := by decide +kernel

private theorem ok_root_3_6_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.r suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_3_6_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.l suffix1626 = some suffix1657 := by decide +kernel

private theorem ok_root_3_6_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.r suffix1657 = some suffix1690 := by decide +kernel

private theorem ok_root_3_6_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.l suffix1690 = some suffix1691 := by decide +kernel

private theorem ok_root_3_6_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.r suffix1691 = some suffix1692 := by decide +kernel

private theorem ok_root_3_6_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.l suffix1692 = some suffix1725 := by decide +kernel

private theorem ok_root_3_6_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.r suffix1725 = some suffix1758 := by decide +kernel

private theorem ok_root_3_6_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.l suffix1758 = some suffix1759 := by decide +kernel

private theorem ok_root_3_6_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.r suffix1759 = some suffix1760 := by decide +kernel

private theorem ok_root_3_6_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.l suffix1760 = some suffix1791 := by decide +kernel

private theorem ok_root_3_6_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.r suffix1791 = some suffix1824 := by decide +kernel

private theorem ok_root_3_6_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.l suffix1824 = some suffix1824 := by decide +kernel

private theorem ok_root_3_6_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.l.l T5_1.l.r suffix1824 = some suffix1825 := by decide +kernel

private theorem ok_root_3_6_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.l suffix1825 = some suffix1826 := by decide +kernel

private theorem ok_root_3_6_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.l.r T5_1.l.r suffix1826 = some suffix1827 := by decide +kernel

private theorem ok_root_3_6_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.l suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_3_6_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.l.l T5_1.l.r suffix1827 = some suffix1827 := by decide +kernel

private theorem ok_root_3_6_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.l suffix1827 = some suffix1828 := by decide +kernel

private theorem ok_root_3_6_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.l.r T5_1.l.r suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_3_6_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.l suffix1829 = some suffix1829 := by decide +kernel

private theorem ok_root_3_6_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.l.l T5_1.l.r suffix1829 = some suffix1830 := by decide +kernel

private theorem ok_root_3_6_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.l suffix1830 = some suffix1831 := by decide +kernel

private theorem ok_root_3_6_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.l.r T5_1.l.r suffix1831 = some suffix1832 := by decide +kernel

private theorem ok_root_3_6_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.l suffix1832 = some suffix1832 := by decide +kernel

private theorem ok_root_3_6_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.l.l T5_1.l.r suffix1832 = some suffix1833 := by decide +kernel

private theorem ok_root_3_6_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.l suffix1833 = some suffix1834 := by decide +kernel

private theorem ok_root_3_6_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.l.r T5_1.l.r suffix1834 = some suffix1835 := by decide +kernel

private theorem ok_root_3_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_3.l T4_6.l T5_1.l suffix1555 = some suffix1835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_5.r T3_3.l T4_6.l T5_1.l suffix1556 = some suffix1835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
            · exact ok_root_3_6_1_b8_b0
            · exact ok_root_3_6_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_3_6_1_b8_b2
            · exact ok_root_3_6_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_3_6_1_b8_b4
            · exact ok_root_3_6_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_3_6_1_b8_b6
            · exact ok_root_3_6_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
            · exact ok_root_3_6_1_b8_b8
            · exact ok_root_3_6_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_3_6_1_b8_b10
            · exact ok_root_3_6_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
            · exact ok_root_3_6_1_b8_b12
            · exact ok_root_3_6_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_3_6_1_b8_b14
            · exact ok_root_3_6_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_3_6_1_b8_b16
            · exact ok_root_3_6_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
            · exact ok_root_3_6_1_b8_b18
            · exact ok_root_3_6_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_3_6_1_b8_b20
            · exact ok_root_3_6_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_3_6_1_b8_b22
            · exact ok_root_3_6_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_3_6_1_b8_b24
            · exact ok_root_3_6_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1831)
            · exact ok_root_3_6_1_b8_b26
            · exact ok_root_3_6_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
            · exact ok_root_3_6_1_b8_b28
            · exact ok_root_3_6_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
            · exact ok_root_3_6_1_b8_b30
            · exact ok_root_3_6_1_b8_b31

private theorem ok_root_3_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_3.l T4_6.l T5_1.r suffix1835 = some suffix1979 := by decide +kernel

private theorem ok_root_3_6_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.l suffix1980 = some suffix2013 := by decide +kernel

private theorem ok_root_3_6_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.r suffix2013 = some suffix2046 := by decide +kernel

private theorem ok_root_3_6_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.l suffix2046 = some suffix2047 := by decide +kernel

private theorem ok_root_3_6_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.r suffix2047 = some suffix2078 := by decide +kernel

private theorem ok_root_3_6_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.l suffix2078 = some suffix2111 := by decide +kernel

private theorem ok_root_3_6_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.r suffix2111 = some suffix2144 := by decide +kernel

private theorem ok_root_3_6_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.l suffix2144 = some suffix2145 := by decide +kernel

private theorem ok_root_3_6_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.r suffix2145 = some suffix2146 := by decide +kernel

private theorem ok_root_3_6_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.l suffix2146 = some suffix2175 := by decide +kernel

private theorem ok_root_3_6_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.r suffix2175 = some suffix2208 := by decide +kernel

private theorem ok_root_3_6_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.l suffix2208 = some suffix2209 := by decide +kernel

private theorem ok_root_3_6_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.r suffix2209 = some suffix2238 := by decide +kernel

private theorem ok_root_3_6_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.l suffix2238 = some suffix2271 := by decide +kernel

private theorem ok_root_3_6_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.r suffix2271 = some suffix2304 := by decide +kernel

private theorem ok_root_3_6_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.l suffix2304 = some suffix2305 := by decide +kernel

private theorem ok_root_3_6_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.r suffix2305 = some suffix2338 := by decide +kernel

private theorem ok_root_3_6_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.l suffix2338 = some suffix2339 := by decide +kernel

private theorem ok_root_3_6_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.l.r suffix2339 = some suffix2340 := by decide +kernel

private theorem ok_root_3_6_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.l suffix2340 = some suffix2341 := by decide +kernel

private theorem ok_root_3_6_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.l.r suffix2341 = some suffix2342 := by decide +kernel

private theorem ok_root_3_6_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.l suffix2342 = some suffix2343 := by decide +kernel

private theorem ok_root_3_6_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.l.r suffix2343 = some suffix2344 := by decide +kernel

private theorem ok_root_3_6_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.l suffix2344 = some suffix2345 := by decide +kernel

private theorem ok_root_3_6_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.l.r suffix2345 = some suffix2346 := by decide +kernel

private theorem ok_root_3_6_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.l suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_3_6_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.l.r suffix2347 = some suffix2348 := by decide +kernel

private theorem ok_root_3_6_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.l suffix2348 = some suffix2349 := by decide +kernel

private theorem ok_root_3_6_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.l.r suffix2349 = some suffix2350 := by decide +kernel

private theorem ok_root_3_6_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.l suffix2350 = some suffix2351 := by decide +kernel

private theorem ok_root_3_6_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.l.r suffix2351 = some suffix2352 := by decide +kernel

private theorem ok_root_3_6_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.l.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.l suffix2352 = some suffix2353 := by decide +kernel

private theorem ok_root_3_6_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.l.r.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.l.r suffix2353 = some suffix2354 := by decide +kernel

private theorem ok_root_3_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_3.l T4_6.r T5_1.l suffix1979 = some suffix2354 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_5.r T3_3.l T4_6.r T5_1.l suffix1980 = some suffix2354
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2146)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2013)
            · exact ok_root_3_6_1_b10_b0
            · exact ok_root_3_6_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
            · exact ok_root_3_6_1_b10_b2
            · exact ok_root_3_6_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2111)
            · exact ok_root_3_6_1_b10_b4
            · exact ok_root_3_6_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
            · exact ok_root_3_6_1_b10_b6
            · exact ok_root_3_6_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_3_6_1_b10_b8
            · exact ok_root_3_6_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
            · exact ok_root_3_6_1_b10_b10
            · exact ok_root_3_6_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_3_6_1_b10_b12
            · exact ok_root_3_6_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
            · exact ok_root_3_6_1_b10_b14
            · exact ok_root_3_6_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
            · exact ok_root_3_6_1_b10_b16
            · exact ok_root_3_6_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_3_6_1_b10_b18
            · exact ok_root_3_6_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2343)
            · exact ok_root_3_6_1_b10_b20
            · exact ok_root_3_6_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
            · exact ok_root_3_6_1_b10_b22
            · exact ok_root_3_6_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_3_6_1_b10_b24
            · exact ok_root_3_6_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
            · exact ok_root_3_6_1_b10_b26
            · exact ok_root_3_6_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2351)
            · exact ok_root_3_6_1_b10_b28
            · exact ok_root_3_6_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
            · exact ok_root_3_6_1_b10_b30
            · exact ok_root_3_6_1_b10_b31

private theorem ok_root_3_6_1_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.l suffix2355 = some suffix2382 := by decide +kernel

private theorem ok_root_3_6_1_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.r suffix2382 = some suffix2383 := by decide +kernel

private theorem ok_root_3_6_1_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.l suffix2383 = some suffix2384 := by decide +kernel

private theorem ok_root_3_6_1_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.r suffix2384 = some suffix2385 := by decide +kernel

private theorem ok_root_3_6_1_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.l suffix2385 = some suffix2418 := by decide +kernel

private theorem ok_root_3_6_1_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.r suffix2418 = some suffix2419 := by decide +kernel

private theorem ok_root_3_6_1_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.l suffix2419 = some suffix2420 := by decide +kernel

private theorem ok_root_3_6_1_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.r suffix2420 = some suffix2421 := by decide +kernel

private theorem ok_root_3_6_1_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.l suffix2421 = some suffix2454 := by decide +kernel

private theorem ok_root_3_6_1_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.r suffix2454 = some suffix2476 := by decide +kernel

private theorem ok_root_3_6_1_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.l suffix2476 = some suffix2505 := by decide +kernel

private theorem ok_root_3_6_1_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.r suffix2505 = some suffix2506 := by decide +kernel

private theorem ok_root_3_6_1_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.l suffix2506 = some suffix2539 := by decide +kernel

private theorem ok_root_3_6_1_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.r suffix2539 = some suffix2572 := by decide +kernel

private theorem ok_root_3_6_1_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.l suffix2572 = some suffix2605 := by decide +kernel

private theorem ok_root_3_6_1_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.r suffix2605 = some suffix2606 := by decide +kernel

private theorem ok_root_3_6_1_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.l suffix2606 = some suffix2607 := by decide +kernel

private theorem ok_root_3_6_1_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.l T5_1.r.r suffix2607 = some suffix2607 := by decide +kernel

private theorem ok_root_3_6_1_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.l suffix2607 = some suffix2608 := by decide +kernel

private theorem ok_root_3_6_1_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.l T3_3.l.l T4_6.r.r T5_1.r.r suffix2608 = some suffix2608 := by decide +kernel

private theorem ok_root_3_6_1_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.l suffix2608 = some suffix2609 := by decide +kernel

private theorem ok_root_3_6_1_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.l T5_1.r.r suffix2609 = some suffix2610 := by decide +kernel

private theorem ok_root_3_6_1_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.l suffix2610 = some suffix2611 := by decide +kernel

private theorem ok_root_3_6_1_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.l T3_3.l.r T4_6.r.r T5_1.r.r suffix2611 = some suffix2612 := by decide +kernel

private theorem ok_root_3_6_1_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.l suffix2612 = some suffix2630 := by decide +kernel

private theorem ok_root_3_6_1_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.l T5_1.r.r suffix2630 = some suffix2631 := by decide +kernel

private theorem ok_root_3_6_1_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.l suffix2631 = some suffix2642 := by decide +kernel

private theorem ok_root_3_6_1_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.r T3_3.l.l T4_6.r.r T5_1.r.r suffix2642 = some suffix2643 := by decide +kernel

private theorem ok_root_3_6_1_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.l suffix2643 = some suffix2675 := by decide +kernel

private theorem ok_root_3_6_1_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.l T5_1.r.r suffix2675 = some suffix2676 := by decide +kernel

private theorem ok_root_3_6_1_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.l suffix2676 = some suffix2708 := by decide +kernel

private theorem ok_root_3_6_1_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.r.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_5.r.r T3_3.l.r T4_6.r.r T5_1.r.r suffix2708 = some suffix2709 := by decide +kernel

private theorem ok_root_3_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_3.l T4_6.r T5_1.r suffix2354 = some suffix2709 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_5.r T3_3.l T4_6.r T5_1.r suffix2355 = some suffix2709
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
            · exact ok_root_3_6_1_b11_b0
            · exact ok_root_3_6_1_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_3_6_1_b11_b2
            · exact ok_root_3_6_1_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
            · exact ok_root_3_6_1_b11_b4
            · exact ok_root_3_6_1_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2420)
            · exact ok_root_3_6_1_b11_b6
            · exact ok_root_3_6_1_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_3_6_1_b11_b8
            · exact ok_root_3_6_1_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_3_6_1_b11_b10
            · exact ok_root_3_6_1_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_3_6_1_b11_b12
            · exact ok_root_3_6_1_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
            · exact ok_root_3_6_1_b11_b14
            · exact ok_root_3_6_1_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_3_6_1_b11_b16
            · exact ok_root_3_6_1_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2608)
            · exact ok_root_3_6_1_b11_b18
            · exact ok_root_3_6_1_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
            · exact ok_root_3_6_1_b11_b20
            · exact ok_root_3_6_1_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_3_6_1_b11_b22
            · exact ok_root_3_6_1_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
            · exact ok_root_3_6_1_b11_b24
            · exact ok_root_3_6_1_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
            · exact ok_root_3_6_1_b11_b26
            · exact ok_root_3_6_1_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
            · exact ok_root_3_6_1_b11_b28
            · exact ok_root_3_6_1_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
            · exact ok_root_3_6_1_b11_b30
            · exact ok_root_3_6_1_b11_b31

private theorem ok_root_3_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_3.r T4_6.l T5_1.l suffix2709 = some suffix2801 := by decide +kernel

private theorem ok_root_3_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_3.r T4_6.l T5_1.r suffix2801 = some suffix2860 := by decide +kernel

private theorem ok_root_3_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_3.r T4_6.r T5_1.l suffix2860 = some suffix3031 := by decide +kernel

private theorem ok_root_3_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_3.r T4_6.r T5_1.r suffix3031 = some suffix3234 := by decide +kernel

private theorem ok_root_3_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.l T4_6.l T5_1.l suffix3234 = some suffix3234 := by decide +kernel

private theorem ok_root_3_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.l T4_6.l T5_1.r suffix3234 = some suffix3234 := by decide +kernel

private theorem ok_root_3_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.l T4_6.r T5_1.l suffix3234 = some suffix3235 := by decide +kernel

private theorem ok_root_3_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.l T4_6.r T5_1.r suffix3235 = some suffix3235 := by decide +kernel

private theorem ok_root_3_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.r T4_6.l T5_1.l suffix3235 = some suffix3235 := by decide +kernel

private theorem ok_root_3_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.r T4_6.l T5_1.r suffix3235 = some suffix3235 := by decide +kernel

private theorem ok_root_3_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.r T4_6.r T5_1.l suffix3235 = some suffix3236 := by decide +kernel

private theorem ok_root_3_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.r T4_6.r T5_1.r suffix3236 = some suffix3237 := by decide +kernel

private theorem ok_root_3_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.l T4_6.l T5_1.l suffix3237 = some suffix3238 := by decide +kernel

private theorem ok_root_3_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.l T4_6.l T5_1.r suffix3238 = some suffix3239 := by decide +kernel

private theorem ok_root_3_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.l T4_6.r T5_1.l suffix3239 = some suffix3240 := by decide +kernel

private theorem ok_root_3_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.l T4_6.r T5_1.r suffix3240 = some suffix3245 := by decide +kernel

private theorem ok_root_3_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.r T4_6.l T5_1.l suffix3245 = some suffix3246 := by decide +kernel

private theorem ok_root_3_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.r T4_6.l T5_1.r suffix3246 = some suffix3247 := by decide +kernel

private theorem ok_root_3_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.r T4_6.r T5_1.l suffix3247 = some suffix3248 := by decide +kernel

private theorem ok_root_3_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.r T4_6.r T5_1.r suffix3248 = some suffix3257 := by decide +kernel

private theorem ok_root_3_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_3.v).add T4_6.v).add T5_1.v) T1_5 T2_5 T3_3 T4_6 T5_1 suffix1492 = some suffix3257 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_5 T3_3 T4_6 T5_1 suffix1493 = some suffix3257
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1555)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
            · exact ok_root_3_6_1_b0
            · exact ok_root_3_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_3_6_1_b2
            · exact ok_root_3_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1546)
            · exact ok_root_3_6_1_b4
            · exact ok_root_3_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1554)
            · exact ok_root_3_6_1_b6
            · exact ok_root_3_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_6_1_b8
            · exact ok_root_3_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
            · exact ok_root_3_6_1_b10
            · exact ok_root_3_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_3_6_1_b12
            · exact ok_root_3_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_3_6_1_b14
            · exact ok_root_3_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
            · exact ok_root_3_6_1_b16
            · exact ok_root_3_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_3_6_1_b18
            · exact ok_root_3_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_3_6_1_b20
            · exact ok_root_3_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3236)
            · exact ok_root_3_6_1_b22
            · exact ok_root_3_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
            · exact ok_root_3_6_1_b24
            · exact ok_root_3_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
            · exact ok_root_3_6_1_b26
            · exact ok_root_3_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
            · exact ok_root_3_6_1_b28
            · exact ok_root_3_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_3_6_1_b30
            · exact ok_root_3_6_1_b31

private theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix3257 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix3267 = some suffix3267 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1461 = some suffix3267 := by
  have h12 : allH [] run_root_3_6 suffix3267 = some suffix3267 := rfl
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

private theorem ok_root_3_7 : run_root_3 T4_7 suffix3267 = some suffix3329 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix3329 = some suffix3340 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix3340 = some suffix3346 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix3346 = some suffix3347 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix3347 = some suffix3347 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1451 = some suffix3347 := by
  have h12 : allH [] run_root_3 suffix3347 = some suffix3347 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix3347 = some suffix3389 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix3389 = some suffix3399 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3399 = some suffix3418 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_7.v).add v.v) T1_5 T2_5 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix3418 = some suffix3419 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix3419 = some suffix3446 := by decide +kernel

private noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_7.v).add T4_2.v).add v.v) T1_5 T2_5 T3_7 T4_2 v

private theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix3446 = some suffix3446 := by decide +kernel

private theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix3446 = some suffix3446 := by decide +kernel

private theorem ok_root_7_2_2 : run_root_7_2 T5_2 suffix3446 = some suffix3490 := by decide +kernel

private theorem ok_root_7_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.l T4_2.l T5_3.l suffix3491 = some suffix3604 := by decide +kernel

private theorem ok_root_7_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.l T4_2.l T5_3.r suffix3604 = some suffix3609 := by decide +kernel

private theorem ok_root_7_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.l T4_2.r T5_3.l suffix3609 = some suffix3694 := by decide +kernel

private theorem ok_root_7_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.l T4_2.r T5_3.r suffix3694 = some suffix3701 := by decide +kernel

private theorem ok_root_7_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.r T4_2.l T5_3.l suffix3701 = some suffix3947 := by decide +kernel

private theorem ok_root_7_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.r T4_2.l T5_3.r suffix3947 = some suffix3993 := by decide +kernel

private theorem ok_root_7_2_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix3994 = some suffix4023 := by decide +kernel

private theorem ok_root_7_2_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix4023 = some suffix4052 := by decide +kernel

private theorem ok_root_7_2_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix4052 = some suffix4053 := by decide +kernel

private theorem ok_root_7_2_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix4053 = some suffix4054 := by decide +kernel

private theorem ok_root_7_2_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix4054 = some suffix4055 := by decide +kernel

private theorem ok_root_7_2_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix4055 = some suffix4070 := by decide +kernel

private theorem ok_root_7_2_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix4070 = some suffix4071 := by decide +kernel

private theorem ok_root_7_2_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix4071 = some suffix4072 := by decide +kernel

private theorem ok_root_7_2_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix4072 = some suffix4073 := by decide +kernel

private theorem ok_root_7_2_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix4073 = some suffix4074 := by decide +kernel

private theorem ok_root_7_2_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix4074 = some suffix4075 := by decide +kernel

private theorem ok_root_7_2_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix4075 = some suffix4076 := by decide +kernel

private theorem ok_root_7_2_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix4076 = some suffix4077 := by decide +kernel

private theorem ok_root_7_2_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix4077 = some suffix4078 := by decide +kernel

private theorem ok_root_7_2_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix4078 = some suffix4078 := by decide +kernel

private theorem ok_root_7_2_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix4078 = some suffix4079 := by decide +kernel

private theorem ok_root_7_2_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix4079 = some suffix4112 := by decide +kernel

private theorem ok_root_7_2_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix4112 = some suffix4145 := by decide +kernel

private theorem ok_root_7_2_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix4145 = some suffix4167 := by decide +kernel

private theorem ok_root_7_2_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix4167 = some suffix4200 := by decide +kernel

private theorem ok_root_7_2_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix4200 = some suffix4201 := by decide +kernel

private theorem ok_root_7_2_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix4201 = some suffix4234 := by decide +kernel

private theorem ok_root_7_2_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix4234 = some suffix4235 := by decide +kernel

private theorem ok_root_7_2_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix4235 = some suffix4268 := by decide +kernel

private theorem ok_root_7_2_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix4268 = some suffix4269 := by decide +kernel

private theorem ok_root_7_2_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix4269 = some suffix4270 := by decide +kernel

private theorem ok_root_7_2_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix4270 = some suffix4271 := by decide +kernel

private theorem ok_root_7_2_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix4271 = some suffix4272 := by decide +kernel

private theorem ok_root_7_2_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix4272 = some suffix4273 := by decide +kernel

private theorem ok_root_7_2_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix4273 = some suffix4288 := by decide +kernel

private theorem ok_root_7_2_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix4288 = some suffix4289 := by decide +kernel

private theorem ok_root_7_2_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix4289 = some suffix4290 := by decide +kernel

private theorem ok_root_7_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.l suffix3993 = some suffix4290 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.l suffix3994 = some suffix4290
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_7_2_3_b6_b0
            · exact ok_root_7_2_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_7_2_3_b6_b2
            · exact ok_root_7_2_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
            · exact ok_root_7_2_3_b6_b4
            · exact ok_root_7_2_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
            · exact ok_root_7_2_3_b6_b6
            · exact ok_root_7_2_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
            · exact ok_root_7_2_3_b6_b8
            · exact ok_root_7_2_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4075)
            · exact ok_root_7_2_3_b6_b10
            · exact ok_root_7_2_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_7_2_3_b6_b12
            · exact ok_root_7_2_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
            · exact ok_root_7_2_3_b6_b14
            · exact ok_root_7_2_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
            · exact ok_root_7_2_3_b6_b16
            · exact ok_root_7_2_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
            · exact ok_root_7_2_3_b6_b18
            · exact ok_root_7_2_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
            · exact ok_root_7_2_3_b6_b20
            · exact ok_root_7_2_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_7_2_3_b6_b22
            · exact ok_root_7_2_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
            · exact ok_root_7_2_3_b6_b24
            · exact ok_root_7_2_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
            · exact ok_root_7_2_3_b6_b26
            · exact ok_root_7_2_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4273)
            · exact ok_root_7_2_3_b6_b28
            · exact ok_root_7_2_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
            · exact ok_root_7_2_3_b6_b30
            · exact ok_root_7_2_3_b6_b31

private theorem ok_root_7_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.r T4_2.r T5_3.r suffix4290 = some suffix4435 := by decide +kernel

private theorem ok_root_7_2_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.l T4_2.l T5_3.l suffix4435 = some suffix4436 := by decide +kernel

private theorem ok_root_7_2_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.l T4_2.l T5_3.r suffix4436 = some suffix4436 := by decide +kernel

private theorem ok_root_7_2_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.l T4_2.r T5_3.l suffix4436 = some suffix4437 := by decide +kernel

private theorem ok_root_7_2_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.l T4_2.r T5_3.r suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_7_2_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.r T4_2.l T5_3.l suffix4438 = some suffix4439 := by decide +kernel

private theorem ok_root_7_2_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.r T4_2.l T5_3.r suffix4439 = some suffix4440 := by decide +kernel

private theorem ok_root_7_2_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_7.r T4_2.r T5_3.l suffix4440 = some suffix4441 := by decide +kernel

private theorem ok_root_7_2_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_7.r T4_2.r T5_3.r suffix4441 = some suffix4446 := by decide +kernel

private theorem ok_root_7_2_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.l T4_2.l T5_3.l suffix4446 = some suffix4501 := by decide +kernel

private theorem ok_root_7_2_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.l T4_2.l T5_3.r suffix4501 = some suffix4508 := by decide +kernel

private theorem ok_root_7_2_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.l T4_2.r T5_3.l suffix4508 = some suffix4540 := by decide +kernel

private theorem ok_root_7_2_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.l T4_2.r T5_3.r suffix4540 = some suffix4549 := by decide +kernel

private theorem ok_root_7_2_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix4550 = some suffix4570 := by decide +kernel

private theorem ok_root_7_2_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix4570 = some suffix4595 := by decide +kernel

private theorem ok_root_7_2_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix4595 = some suffix4626 := by decide +kernel

private theorem ok_root_7_2_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix4626 = some suffix4659 := by decide +kernel

private theorem ok_root_7_2_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix4659 = some suffix4660 := by decide +kernel

private theorem ok_root_7_2_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix4660 = some suffix4684 := by decide +kernel

private theorem ok_root_7_2_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix4684 = some suffix4715 := by decide +kernel

private theorem ok_root_7_2_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix4715 = some suffix4748 := by decide +kernel

private theorem ok_root_7_2_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix4748 = some suffix4748 := by decide +kernel

private theorem ok_root_7_2_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix4748 = some suffix4749 := by decide +kernel

private theorem ok_root_7_2_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix4749 = some suffix4750 := by decide +kernel

private theorem ok_root_7_2_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix4750 = some suffix4766 := by decide +kernel

private theorem ok_root_7_2_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix4766 = some suffix4766 := by decide +kernel

private theorem ok_root_7_2_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix4766 = some suffix4767 := by decide +kernel

private theorem ok_root_7_2_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix4767 = some suffix4768 := by decide +kernel

private theorem ok_root_7_2_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix4768 = some suffix4769 := by decide +kernel

private theorem ok_root_7_2_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix4769 = some suffix4770 := by decide +kernel

private theorem ok_root_7_2_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_7_2_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix4771 = some suffix4782 := by decide +kernel

private theorem ok_root_7_2_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix4782 = some suffix4812 := by decide +kernel

private theorem ok_root_7_2_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix4812 = some suffix4813 := by decide +kernel

private theorem ok_root_7_2_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix4813 = some suffix4814 := by decide +kernel

private theorem ok_root_7_2_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix4814 = some suffix4815 := by decide +kernel

private theorem ok_root_7_2_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix4815 = some suffix4847 := by decide +kernel

private theorem ok_root_7_2_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix4847 = some suffix4847 := by decide +kernel

private theorem ok_root_7_2_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix4847 = some suffix4848 := by decide +kernel

private theorem ok_root_7_2_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix4848 = some suffix4848 := by decide +kernel

private theorem ok_root_7_2_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix4848 = some suffix4849 := by decide +kernel

private theorem ok_root_7_2_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix4849 = some suffix4849 := by decide +kernel

private theorem ok_root_7_2_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix4849 = some suffix4850 := by decide +kernel

private theorem ok_root_7_2_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix4850 = some suffix4851 := by decide +kernel

private theorem ok_root_7_2_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix4851 = some suffix4852 := by decide +kernel

private theorem ok_root_7_2_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.l suffix4549 = some suffix4852 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.l suffix4550 = some suffix4852
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4570)
            · exact ok_root_7_2_3_b20_b0
            · exact ok_root_7_2_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
            · exact ok_root_7_2_3_b20_b2
            · exact ok_root_7_2_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
            · exact ok_root_7_2_3_b20_b4
            · exact ok_root_7_2_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_7_2_3_b20_b6
            · exact ok_root_7_2_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
            · exact ok_root_7_2_3_b20_b8
            · exact ok_root_7_2_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4750)
            · exact ok_root_7_2_3_b20_b10
            · exact ok_root_7_2_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_7_2_3_b20_b12
            · exact ok_root_7_2_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
            · exact ok_root_7_2_3_b20_b14
            · exact ok_root_7_2_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
            · exact ok_root_7_2_3_b20_b16
            · exact ok_root_7_2_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
            · exact ok_root_7_2_3_b20_b18
            · exact ok_root_7_2_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4813)
            · exact ok_root_7_2_3_b20_b20
            · exact ok_root_7_2_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_7_2_3_b20_b22
            · exact ok_root_7_2_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_7_2_3_b20_b24
            · exact ok_root_7_2_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
            · exact ok_root_7_2_3_b20_b26
            · exact ok_root_7_2_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
            · exact ok_root_7_2_3_b20_b28
            · exact ok_root_7_2_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4851)
            · exact ok_root_7_2_3_b20_b30
            · exact ok_root_7_2_3_b20_b31

private theorem ok_root_7_2_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.r T4_2.l T5_3.r suffix4852 = some suffix5019 := by decide +kernel

private theorem ok_root_7_2_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix5020 = some suffix5047 := by decide +kernel

private theorem ok_root_7_2_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix5047 = some suffix5080 := by decide +kernel

private theorem ok_root_7_2_3_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix5080 = some suffix5096 := by decide +kernel

private theorem ok_root_7_2_3_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix5096 = some suffix5128 := by decide +kernel

private theorem ok_root_7_2_3_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix5128 = some suffix5129 := by decide +kernel

private theorem ok_root_7_2_3_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix5129 = some suffix5162 := by decide +kernel

private theorem ok_root_7_2_3_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_7_2_3_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix5163 = some suffix5196 := by decide +kernel

private theorem ok_root_7_2_3_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix5196 = some suffix5197 := by decide +kernel

private theorem ok_root_7_2_3_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix5197 = some suffix5217 := by decide +kernel

private theorem ok_root_7_2_3_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix5217 = some suffix5218 := by decide +kernel

private theorem ok_root_7_2_3_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix5218 = some suffix5231 := by decide +kernel

private theorem ok_root_7_2_3_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix5231 = some suffix5232 := by decide +kernel

private theorem ok_root_7_2_3_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix5232 = some suffix5233 := by decide +kernel

private theorem ok_root_7_2_3_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix5233 = some suffix5234 := by decide +kernel

private theorem ok_root_7_2_3_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix5234 = some suffix5235 := by decide +kernel

private theorem ok_root_7_2_3_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix5235 = some suffix5239 := by decide +kernel

private theorem ok_root_7_2_3_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix5239 = some suffix5262 := by decide +kernel

private theorem ok_root_7_2_3_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix5262 = some suffix5263 := by decide +kernel

private theorem ok_root_7_2_3_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix5263 = some suffix5277 := by decide +kernel

private theorem ok_root_7_2_3_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix5277 = some suffix5278 := by decide +kernel

private theorem ok_root_7_2_3_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix5278 = some suffix5311 := by decide +kernel

private theorem ok_root_7_2_3_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix5311 = some suffix5312 := by decide +kernel

private theorem ok_root_7_2_3_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix5312 = some suffix5341 := by decide +kernel

private theorem ok_root_7_2_3_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix5341 = some suffix5341 := by decide +kernel

private theorem ok_root_7_2_3_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix5341 = some suffix5344 := by decide +kernel

private theorem ok_root_7_2_3_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix5344 = some suffix5344 := by decide +kernel

private theorem ok_root_7_2_3_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix5344 = some suffix5345 := by decide +kernel

private theorem ok_root_7_2_3_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix5345 = some suffix5346 := by decide +kernel

private theorem ok_root_7_2_3_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix5346 = some suffix5347 := by decide +kernel

private theorem ok_root_7_2_3_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix5347 = some suffix5348 := by decide +kernel

private theorem ok_root_7_2_3_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix5348 = some suffix5349 := by decide +kernel

private theorem ok_root_7_2_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_7.r T4_2.r T5_3.l suffix5019 = some suffix5349 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_5.l T3_7.r T4_2.r T5_3.l suffix5020 = some suffix5349
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_7_2_3_b22_b0
            · exact ok_root_7_2_3_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
            · exact ok_root_7_2_3_b22_b2
            · exact ok_root_7_2_3_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5129)
            · exact ok_root_7_2_3_b22_b4
            · exact ok_root_7_2_3_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
            · exact ok_root_7_2_3_b22_b6
            · exact ok_root_7_2_3_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5197)
            · exact ok_root_7_2_3_b22_b8
            · exact ok_root_7_2_3_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
            · exact ok_root_7_2_3_b22_b10
            · exact ok_root_7_2_3_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
            · exact ok_root_7_2_3_b22_b12
            · exact ok_root_7_2_3_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5234)
            · exact ok_root_7_2_3_b22_b14
            · exact ok_root_7_2_3_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5341)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5239)
            · exact ok_root_7_2_3_b22_b16
            · exact ok_root_7_2_3_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5263)
            · exact ok_root_7_2_3_b22_b18
            · exact ok_root_7_2_3_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
            · exact ok_root_7_2_3_b22_b20
            · exact ok_root_7_2_3_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5312)
            · exact ok_root_7_2_3_b22_b22
            · exact ok_root_7_2_3_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5341)
            · exact ok_root_7_2_3_b22_b24
            · exact ok_root_7_2_3_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
            · exact ok_root_7_2_3_b22_b26
            · exact ok_root_7_2_3_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_7_2_3_b22_b28
            · exact ok_root_7_2_3_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_7_2_3_b22_b30
            · exact ok_root_7_2_3_b22_b31

private theorem ok_root_7_2_3_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.r.l suffix5350 = some suffix5383 := by decide +kernel

private theorem ok_root_7_2_3_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.r.r suffix5383 = some suffix5384 := by decide +kernel

private theorem ok_root_7_2_3_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.r.l suffix5384 = some suffix5409 := by decide +kernel

private theorem ok_root_7_2_3_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.r.r suffix5409 = some suffix5410 := by decide +kernel

private theorem ok_root_7_2_3_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.r.l suffix5410 = some suffix5443 := by decide +kernel

private theorem ok_root_7_2_3_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.r.r suffix5443 = some suffix5444 := by decide +kernel

private theorem ok_root_7_2_3_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.r.l suffix5444 = some suffix5477 := by decide +kernel

private theorem ok_root_7_2_3_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.r.r suffix5477 = some suffix5478 := by decide +kernel

private theorem ok_root_7_2_3_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.r.l suffix5478 = some suffix5502 := by decide +kernel

private theorem ok_root_7_2_3_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.r.r suffix5502 = some suffix5503 := by decide +kernel

private theorem ok_root_7_2_3_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.r.l suffix5503 = some suffix5504 := by decide +kernel

private theorem ok_root_7_2_3_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.r.r suffix5504 = some suffix5505 := by decide +kernel

private theorem ok_root_7_2_3_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.r.l suffix5505 = some suffix5534 := by decide +kernel

private theorem ok_root_7_2_3_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.r.r suffix5534 = some suffix5539 := by decide +kernel

private theorem ok_root_7_2_3_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.r.l suffix5539 = some suffix5540 := by decide +kernel

private theorem ok_root_7_2_3_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.r.r suffix5540 = some suffix5541 := by decide +kernel

private theorem ok_root_7_2_3_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.r.l suffix5541 = some suffix5569 := by decide +kernel

private theorem ok_root_7_2_3_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.r.r suffix5569 = some suffix5570 := by decide +kernel

private theorem ok_root_7_2_3_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.r.l suffix5570 = some suffix5581 := by decide +kernel

private theorem ok_root_7_2_3_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.r.r suffix5581 = some suffix5582 := by decide +kernel

private theorem ok_root_7_2_3_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.r.l suffix5582 = some suffix5615 := by decide +kernel

private theorem ok_root_7_2_3_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.r.r suffix5615 = some suffix5616 := by decide +kernel

private theorem ok_root_7_2_3_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.r.l suffix5616 = some suffix5617 := by decide +kernel

private theorem ok_root_7_2_3_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.r.r suffix5617 = some suffix5618 := by decide +kernel

private theorem ok_root_7_2_3_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.r.l suffix5618 = some suffix5619 := by decide +kernel

private theorem ok_root_7_2_3_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.r.r suffix5619 = some suffix5620 := by decide +kernel

private theorem ok_root_7_2_3_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.r.l suffix5620 = some suffix5621 := by decide +kernel

private theorem ok_root_7_2_3_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.r.r suffix5621 = some suffix5622 := by decide +kernel

private theorem ok_root_7_2_3_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.r.l suffix5622 = some suffix5623 := by decide +kernel

private theorem ok_root_7_2_3_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.r.r suffix5623 = some suffix5624 := by decide +kernel

private theorem ok_root_7_2_3_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.l.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.r.l suffix5624 = some suffix5625 := by decide +kernel

private theorem ok_root_7_2_3_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.r.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.r.r.v) T1_5.r.r T2_5.l.r T3_7.r.r T4_2.r.r T5_3.r.r suffix5625 = some suffix5626 := by decide +kernel

private theorem ok_root_7_2_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_7.r T4_2.r T5_3.r suffix5349 = some suffix5626 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_5.l T3_7.r T4_2.r T5_3.r suffix5350 = some suffix5626
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5541)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5478)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5383)
            · exact ok_root_7_2_3_b23_b0
            · exact ok_root_7_2_3_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5409)
            · exact ok_root_7_2_3_b23_b2
            · exact ok_root_7_2_3_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5443)
            · exact ok_root_7_2_3_b23_b4
            · exact ok_root_7_2_3_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5477)
            · exact ok_root_7_2_3_b23_b6
            · exact ok_root_7_2_3_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5502)
            · exact ok_root_7_2_3_b23_b8
            · exact ok_root_7_2_3_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
            · exact ok_root_7_2_3_b23_b10
            · exact ok_root_7_2_3_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5534)
            · exact ok_root_7_2_3_b23_b12
            · exact ok_root_7_2_3_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_7_2_3_b23_b14
            · exact ok_root_7_2_3_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5569)
            · exact ok_root_7_2_3_b23_b16
            · exact ok_root_7_2_3_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5581)
            · exact ok_root_7_2_3_b23_b18
            · exact ok_root_7_2_3_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5615)
            · exact ok_root_7_2_3_b23_b20
            · exact ok_root_7_2_3_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5617)
            · exact ok_root_7_2_3_b23_b22
            · exact ok_root_7_2_3_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5619)
            · exact ok_root_7_2_3_b23_b24
            · exact ok_root_7_2_3_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5621)
            · exact ok_root_7_2_3_b23_b26
            · exact ok_root_7_2_3_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5623)
            · exact ok_root_7_2_3_b23_b28
            · exact ok_root_7_2_3_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5625)
            · exact ok_root_7_2_3_b23_b30
            · exact ok_root_7_2_3_b23_b31

private theorem ok_root_7_2_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_7.l T4_2.l T5_3.l suffix5626 = some suffix5626 := by decide +kernel

private theorem ok_root_7_2_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_7.l T4_2.l T5_3.r suffix5626 = some suffix5627 := by decide +kernel

private theorem ok_root_7_2_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_7.l T4_2.r T5_3.l suffix5627 = some suffix5628 := by decide +kernel

private theorem ok_root_7_2_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_7.l T4_2.r T5_3.r suffix5628 = some suffix5629 := by decide +kernel

private theorem ok_root_7_2_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_7.r T4_2.l T5_3.l suffix5629 = some suffix5630 := by decide +kernel

private theorem ok_root_7_2_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_7.r T4_2.l T5_3.r suffix5630 = some suffix5631 := by decide +kernel

private theorem ok_root_7_2_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_7.r T4_2.r T5_3.l suffix5631 = some suffix5638 := by decide +kernel

private theorem ok_root_7_2_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_7.r T4_2.r T5_3.r suffix5638 = some suffix5654 := by decide +kernel

private theorem ok_root_7_2_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_7.v).add T4_2.v).add T5_3.v) T1_5 T2_5 T3_7 T4_2 T5_3 suffix3490 = some suffix5654 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_5 T3_7 T4_2 T5_3 suffix3491 = some suffix5654
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4446)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_7_2_3_b0
            · exact ok_root_7_2_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
            · exact ok_root_7_2_3_b2
            · exact ok_root_7_2_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3947)
            · exact ok_root_7_2_3_b4
            · exact ok_root_7_2_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
            · exact ok_root_7_2_3_b6
            · exact ok_root_7_2_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_7_2_3_b8
            · exact ok_root_7_2_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
            · exact ok_root_7_2_3_b10
            · exact ok_root_7_2_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
            · exact ok_root_7_2_3_b12
            · exact ok_root_7_2_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4441)
            · exact ok_root_7_2_3_b14
            · exact ok_root_7_2_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5626)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
            · exact ok_root_7_2_3_b16
            · exact ok_root_7_2_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
            · exact ok_root_7_2_3_b18
            · exact ok_root_7_2_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4852)
            · exact ok_root_7_2_3_b20
            · exact ok_root_7_2_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
            · exact ok_root_7_2_3_b22
            · exact ok_root_7_2_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5626)
            · exact ok_root_7_2_3_b24
            · exact ok_root_7_2_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5628)
            · exact ok_root_7_2_3_b26
            · exact ok_root_7_2_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5630)
            · exact ok_root_7_2_3_b28
            · exact ok_root_7_2_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
            · exact ok_root_7_2_3_b30
            · exact ok_root_7_2_3_b31

private theorem ok_root_7_2_4 : run_root_7_2 T5_4 suffix5654 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_5 : run_root_7_2 T5_5 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_6 : run_root_7_2 T5_6 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_7 : run_root_7_2 T5_7 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_8 : run_root_7_2 T5_8 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_9 : run_root_7_2 T5_9 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_10 : run_root_7_2 T5_10 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2_11 : run_root_7_2 T5_11 suffix5662 = some suffix5662 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix3446 = some suffix5662 := by
  have h12 : allH [] run_root_7_2 suffix5662 = some suffix5662 := rfl
  have h11 := prepend (f := run_root_7_2) ok_root_7_2_11 h12
  have h10 := prepend (f := run_root_7_2) ok_root_7_2_10 h11
  have h9 := prepend (f := run_root_7_2) ok_root_7_2_9 h10
  have h8 := prepend (f := run_root_7_2) ok_root_7_2_8 h9
  have h7 := prepend (f := run_root_7_2) ok_root_7_2_7 h8
  have h6 := prepend (f := run_root_7_2) ok_root_7_2_6 h7
  have h5 := prepend (f := run_root_7_2) ok_root_7_2_5 h6
  have h4 := prepend (f := run_root_7_2) ok_root_7_2_4 h5
  have h3 := prepend (f := run_root_7_2) ok_root_7_2_3 h4
  have h2 := prepend (f := run_root_7_2) ok_root_7_2_2 h3
  have h1 := prepend (f := run_root_7_2) ok_root_7_2_1 h2
  have h0 := prepend (f := run_root_7_2) ok_root_7_2_0 h1
  exact h0

private theorem ok_root_7_3 : run_root_7 T4_3 suffix5662 = some suffix5736 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix5736 = some suffix5753 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix5753 = some suffix5758 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix5758 = some suffix5760 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix5760 = some suffix5760 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix5760 = some suffix5760 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix5760 = some suffix5760 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix5760 = some suffix5760 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix5760 = some suffix5760 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3418 = some suffix5760 := by
  have h12 : allH [] run_root_7 suffix5760 = some suffix5760 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix5760 = some suffix5915 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5915 = some suffix5942 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix5942 = some suffix5966 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5966 = some suffix5971 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_5.v) T1_5 T2_5 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_5 L3 L4 L5 hs_5_5 = true := by
  rw [Replay05_05.original]
  exact Replay05_05.checked
#print axioms sub2_5_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
