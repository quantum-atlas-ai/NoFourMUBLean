import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_01
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_1.v).add v.v) T1_9 T2_1 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_1.v).add v.v) T1_9 T2_1 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix18 = some suffix26 := by decide +kernel

private noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_1.v).add T4_4.v).add v.v) T1_9 T2_1 T3_1 T4_4 v

private theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix26 = some suffix35 := by decide +kernel

private theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix35 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix36 = some suffix36 := by decide +kernel

private theorem ok_root_1_4_10 : run_root_1_4 T5_10 suffix36 = some suffix110 := by decide +kernel

private theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.l T4_4.l T5_11.l suffix111 = some suffix112 := by decide +kernel

private theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.l T4_4.l T5_11.r suffix112 = some suffix113 := by decide +kernel

private theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.l T4_4.r T5_11.l suffix113 = some suffix114 := by decide +kernel

private theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.l T4_4.r T5_11.r suffix114 = some suffix115 := by decide +kernel

private theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.r T4_4.l T5_11.l suffix115 = some suffix116 := by decide +kernel

private theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.r T4_4.l T5_11.r suffix116 = some suffix117 := by decide +kernel

private theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_1.r T4_4.r T5_11.l suffix117 = some suffix118 := by decide +kernel

private theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_1.r T4_4.r T5_11.r suffix118 = some suffix119 := by decide +kernel

private theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.l T4_4.l T5_11.l suffix119 = some suffix204 := by decide +kernel

private theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.l T4_4.l T5_11.r suffix204 = some suffix241 := by decide +kernel

private theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.l T4_4.r T5_11.l suffix241 = some suffix382 := by decide +kernel

private theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.l T4_4.r T5_11.r suffix382 = some suffix453 := by decide +kernel

private theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.r T4_4.l T5_11.l suffix453 = some suffix553 := by decide +kernel

private theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.r T4_4.l T5_11.r suffix553 = some suffix600 := by decide +kernel

private theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_1.r T4_4.r T5_11.l suffix600 = some suffix805 := by decide +kernel

private theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_1.r T4_4.r T5_11.r suffix805 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.l T4_4.l T5_11.l suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.l T4_4.l T5_11.r suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.l T4_4.r T5_11.l suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.l T4_4.r T5_11.r suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.r T4_4.l T5_11.l suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.r T4_4.l T5_11.r suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_1.r T4_4.r T5_11.l suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_1.r T4_4.r T5_11.r suffix932 = some suffix932 := by decide +kernel

private theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.l T4_4.l T5_11.l suffix932 = some suffix933 := by decide +kernel

private theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.l T4_4.l T5_11.r suffix933 = some suffix934 := by decide +kernel

private theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.l T4_4.r T5_11.l suffix934 = some suffix935 := by decide +kernel

private theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.l T4_4.r T5_11.r suffix935 = some suffix939 := by decide +kernel

private theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.r T4_4.l T5_11.l suffix939 = some suffix939 := by decide +kernel

private theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.r T4_4.l T5_11.r suffix939 = some suffix940 := by decide +kernel

private theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_1.r T4_4.r T5_11.l suffix940 = some suffix943 := by decide +kernel

private theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_1.r T4_4.r T5_11.r suffix943 = some suffix950 := by decide +kernel

private theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_9 T2_1 T3_1 T4_4 T5_11 suffix110 = some suffix950 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_1 T4_4 T5_11 suffix111 = some suffix950
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix112)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix114)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix118)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix204)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

private theorem ok_root_1_4 : run_root_1 T4_4 suffix26 = some suffix950 := by
  have h12 : allH [] run_root_1_4 suffix950 = some suffix950 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

private theorem ok_root_1_5 : run_root_1 T4_5 suffix950 = some suffix978 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix978 = some suffix978 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix978 = some suffix980 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix980 = some suffix982 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix982 = some suffix982 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix18 = some suffix982 := by
  have h12 : allH [] run_root_1 suffix982 = some suffix982 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_2.v).add v.v) T1_9 T2_1 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix982 = some suffix984 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix985 = some suffix985 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix985 = some suffix986 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix986 = some suffix1003 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix1003 = some suffix1008 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1008 = some suffix1008 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1008 = some suffix1008 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1008 = some suffix1008 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1008 = some suffix1017 := by decide +kernel

private noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_2.v).add T4_10.v).add v.v) T1_9 T2_1 T3_2 T4_10 v

private theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix1017 = some suffix1017 := by decide +kernel

private theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix1017 = some suffix1048 := by decide +kernel

private theorem ok_root_2_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.l T4_10.l T5_9.l suffix1049 = some suffix1050 := by decide +kernel

private theorem ok_root_2_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.l T4_10.l T5_9.r suffix1050 = some suffix1050 := by decide +kernel

private theorem ok_root_2_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.l T4_10.r T5_9.l suffix1050 = some suffix1050 := by decide +kernel

private theorem ok_root_2_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.l T4_10.r T5_9.r suffix1050 = some suffix1050 := by decide +kernel

private theorem ok_root_2_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.r T4_10.l T5_9.l suffix1050 = some suffix1060 := by decide +kernel

private theorem ok_root_2_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.r T4_10.l T5_9.r suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_2_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_2.r T4_10.r T5_9.l suffix1061 = some suffix1074 := by decide +kernel

private theorem ok_root_2_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_2.r T4_10.r T5_9.r suffix1074 = some suffix1075 := by decide +kernel

private theorem ok_root_2_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.l T4_10.l T5_9.l suffix1075 = some suffix1076 := by decide +kernel

private theorem ok_root_2_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.l T4_10.l T5_9.r suffix1076 = some suffix1076 := by decide +kernel

private theorem ok_root_2_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.l T4_10.r T5_9.l suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_2_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.l T4_10.r T5_9.r suffix1077 = some suffix1077 := by decide +kernel

private theorem ok_root_2_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.r T4_10.l T5_9.l suffix1077 = some suffix1225 := by decide +kernel

private theorem ok_root_2_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.r T4_10.l T5_9.r suffix1225 = some suffix1264 := by decide +kernel

private theorem ok_root_2_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.r T4_10.r T5_9.l suffix1264 = some suffix1406 := by decide +kernel

private theorem ok_root_2_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.r T4_10.r T5_9.r suffix1406 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.l T4_10.l T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.l T4_10.l T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.l T4_10.r T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.l T4_10.r T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.r T4_10.l T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.r T4_10.l T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.r T4_10.r T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.r T4_10.r T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.l T4_10.l T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.l T4_10.l T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.l T4_10.r T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.l T4_10.r T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.r T4_10.l T5_9.l suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.r T4_10.l T5_9.r suffix1444 = some suffix1444 := by decide +kernel

private theorem ok_root_2_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.r T4_10.r T5_9.l suffix1444 = some suffix1445 := by decide +kernel

private theorem ok_root_2_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.r T4_10.r T5_9.r suffix1445 = some suffix1445 := by decide +kernel

private theorem ok_root_2_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_2.v).add T4_10.v).add T5_9.v) T1_9 T2_1 T3_2 T4_10 T5_9 suffix1048 = some suffix1445 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_2 T4_10 T5_9 suffix1049 = some suffix1445
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_2_10_9_b0
            · exact ok_root_2_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_2_10_9_b2
            · exact ok_root_2_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_10_9_b4
            · exact ok_root_2_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_2_10_9_b6
            · exact ok_root_2_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
            · exact ok_root_2_10_9_b8
            · exact ok_root_2_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_2_10_9_b10
            · exact ok_root_2_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_10_9_b12
            · exact ok_root_2_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1406)
            · exact ok_root_2_10_9_b14
            · exact ok_root_2_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b16
            · exact ok_root_2_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b18
            · exact ok_root_2_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b20
            · exact ok_root_2_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b22
            · exact ok_root_2_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b24
            · exact ok_root_2_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b26
            · exact ok_root_2_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b28
            · exact ok_root_2_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_2_10_9_b30
            · exact ok_root_2_10_9_b31

private theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix1445 = some suffix1446 := by decide +kernel

private theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix1446 = some suffix1446 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1017 = some suffix1446 := by
  have h12 : allH [] run_root_2_10 suffix1446 = some suffix1446 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1446 = some suffix1453 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix982 = some suffix1453 := by
  have h12 : allH [] run_root_2 suffix1453 = some suffix1453 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_3.v).add v.v) T1_9 T2_1 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1453 = some suffix1464 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1464 = some suffix1470 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1470 = some suffix1471 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1471 = some suffix1471 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1471 = some suffix1473 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1473 = some suffix1473 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix1473 = some suffix1473 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix1473 = some suffix1473 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix1473 = some suffix1473 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix1473 = some suffix1481 := by decide +kernel

private noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_3.v).add T4_10.v).add v.v) T1_9 T2_1 T3_3 T4_10 v

private theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix1481 = some suffix1481 := by decide +kernel

private theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix1481 = some suffix1512 := by decide +kernel

private theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.l T4_10.l T5_9.l suffix1513 = some suffix1530 := by decide +kernel

private theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.l T4_10.l T5_9.r suffix1530 = some suffix1533 := by decide +kernel

private theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.l T4_10.r T5_9.l suffix1533 = some suffix1579 := by decide +kernel

private theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.l T4_10.r T5_9.r suffix1579 = some suffix1586 := by decide +kernel

private theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.r T4_10.l T5_9.l suffix1586 = some suffix1589 := by decide +kernel

private theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.r T4_10.l T5_9.r suffix1589 = some suffix1590 := by decide +kernel

private theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.r T4_10.r T5_9.l suffix1590 = some suffix1591 := by decide +kernel

private theorem ok_root_3_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.r T4_10.r T5_9.r suffix1591 = some suffix1592 := by decide +kernel

private theorem ok_root_3_10_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix1593 = some suffix1594 := by decide +kernel

private theorem ok_root_3_10_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix1594 = some suffix1595 := by decide +kernel

private theorem ok_root_3_10_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix1595 = some suffix1628 := by decide +kernel

private theorem ok_root_3_10_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix1628 = some suffix1661 := by decide +kernel

private theorem ok_root_3_10_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_3_10_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix1662 = some suffix1663 := by decide +kernel

private theorem ok_root_3_10_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix1663 = some suffix1694 := by decide +kernel

private theorem ok_root_3_10_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix1694 = some suffix1727 := by decide +kernel

private theorem ok_root_3_10_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix1727 = some suffix1728 := by decide +kernel

private theorem ok_root_3_10_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix1728 = some suffix1729 := by decide +kernel

private theorem ok_root_3_10_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix1729 = some suffix1762 := by decide +kernel

private theorem ok_root_3_10_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix1762 = some suffix1795 := by decide +kernel

private theorem ok_root_3_10_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_3_10_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_3_10_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix1797 = some suffix1828 := by decide +kernel

private theorem ok_root_3_10_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix1828 = some suffix1861 := by decide +kernel

private theorem ok_root_3_10_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix1861 = some suffix1861 := by decide +kernel

private theorem ok_root_3_10_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix1861 = some suffix1862 := by decide +kernel

private theorem ok_root_3_10_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix1862 = some suffix1863 := by decide +kernel

private theorem ok_root_3_10_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix1863 = some suffix1864 := by decide +kernel

private theorem ok_root_3_10_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix1864 = some suffix1864 := by decide +kernel

private theorem ok_root_3_10_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix1864 = some suffix1864 := by decide +kernel

private theorem ok_root_3_10_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix1864 = some suffix1865 := by decide +kernel

private theorem ok_root_3_10_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix1865 = some suffix1866 := by decide +kernel

private theorem ok_root_3_10_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix1866 = some suffix1866 := by decide +kernel

private theorem ok_root_3_10_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix1866 = some suffix1867 := by decide +kernel

private theorem ok_root_3_10_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix1867 = some suffix1868 := by decide +kernel

private theorem ok_root_3_10_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix1868 = some suffix1869 := by decide +kernel

private theorem ok_root_3_10_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix1869 = some suffix1869 := by decide +kernel

private theorem ok_root_3_10_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix1869 = some suffix1870 := by decide +kernel

private theorem ok_root_3_10_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix1870 = some suffix1871 := by decide +kernel

private theorem ok_root_3_10_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix1871 = some suffix1872 := by decide +kernel

private theorem ok_root_3_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.l suffix1592 = some suffix1872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.l suffix1593 = some suffix1872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
            · exact ok_root_3_10_9_b8_b0
            · exact ok_root_3_10_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_3_10_9_b8_b2
            · exact ok_root_3_10_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_3_10_9_b8_b4
            · exact ok_root_3_10_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_3_10_9_b8_b6
            · exact ok_root_3_10_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_3_10_9_b8_b8
            · exact ok_root_3_10_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_3_10_9_b8_b10
            · exact ok_root_3_10_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
            · exact ok_root_3_10_9_b8_b12
            · exact ok_root_3_10_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_3_10_9_b8_b14
            · exact ok_root_3_10_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_3_10_9_b8_b16
            · exact ok_root_3_10_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_3_10_9_b8_b18
            · exact ok_root_3_10_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_3_10_9_b8_b20
            · exact ok_root_3_10_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1865)
            · exact ok_root_3_10_9_b8_b22
            · exact ok_root_3_10_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
            · exact ok_root_3_10_9_b8_b24
            · exact ok_root_3_10_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
            · exact ok_root_3_10_9_b8_b26
            · exact ok_root_3_10_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_3_10_9_b8_b28
            · exact ok_root_3_10_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1871)
            · exact ok_root_3_10_9_b8_b30
            · exact ok_root_3_10_9_b8_b31

private theorem ok_root_3_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.l T4_10.l T5_9.r suffix1872 = some suffix2033 := by decide +kernel

private theorem ok_root_3_10_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l suffix2034 = some suffix2067 := by decide +kernel

private theorem ok_root_3_10_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r suffix2067 = some suffix2100 := by decide +kernel

private theorem ok_root_3_10_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l suffix2100 = some suffix2101 := by decide +kernel

private theorem ok_root_3_10_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r suffix2101 = some suffix2132 := by decide +kernel

private theorem ok_root_3_10_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l suffix2132 = some suffix2165 := by decide +kernel

private theorem ok_root_3_10_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r suffix2165 = some suffix2198 := by decide +kernel

private theorem ok_root_3_10_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l suffix2198 = some suffix2199 := by decide +kernel

private theorem ok_root_3_10_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r suffix2199 = some suffix2232 := by decide +kernel

private theorem ok_root_3_10_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l suffix2232 = some suffix2261 := by decide +kernel

private theorem ok_root_3_10_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r suffix2261 = some suffix2294 := by decide +kernel

private theorem ok_root_3_10_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l suffix2294 = some suffix2295 := by decide +kernel

private theorem ok_root_3_10_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r suffix2295 = some suffix2324 := by decide +kernel

private theorem ok_root_3_10_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l suffix2324 = some suffix2357 := by decide +kernel

private theorem ok_root_3_10_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r suffix2357 = some suffix2390 := by decide +kernel

private theorem ok_root_3_10_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l suffix2390 = some suffix2391 := by decide +kernel

private theorem ok_root_3_10_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r suffix2391 = some suffix2424 := by decide +kernel

private theorem ok_root_3_10_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.l suffix2424 = some suffix2425 := by decide +kernel

private theorem ok_root_3_10_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.l.r suffix2425 = some suffix2426 := by decide +kernel

private theorem ok_root_3_10_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.l suffix2426 = some suffix2427 := by decide +kernel

private theorem ok_root_3_10_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.l.r suffix2427 = some suffix2428 := by decide +kernel

private theorem ok_root_3_10_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.l suffix2428 = some suffix2429 := by decide +kernel

private theorem ok_root_3_10_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.l.r suffix2429 = some suffix2430 := by decide +kernel

private theorem ok_root_3_10_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.l suffix2430 = some suffix2431 := by decide +kernel

private theorem ok_root_3_10_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.l.r suffix2431 = some suffix2432 := by decide +kernel

private theorem ok_root_3_10_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.l suffix2432 = some suffix2433 := by decide +kernel

private theorem ok_root_3_10_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.l.r suffix2433 = some suffix2434 := by decide +kernel

private theorem ok_root_3_10_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.l suffix2434 = some suffix2435 := by decide +kernel

private theorem ok_root_3_10_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.l.r suffix2435 = some suffix2447 := by decide +kernel

private theorem ok_root_3_10_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.l suffix2447 = some suffix2448 := by decide +kernel

private theorem ok_root_3_10_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.l.r suffix2448 = some suffix2481 := by decide +kernel

private theorem ok_root_3_10_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.l suffix2481 = some suffix2482 := by decide +kernel

private theorem ok_root_3_10_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.l.r suffix2482 = some suffix2510 := by decide +kernel

private theorem ok_root_3_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.l suffix2033 = some suffix2510 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.l suffix2034 = some suffix2510
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2424)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_3_10_9_b10_b0
            · exact ok_root_3_10_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_3_10_9_b10_b2
            · exact ok_root_3_10_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
            · exact ok_root_3_10_9_b10_b4
            · exact ok_root_3_10_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
            · exact ok_root_3_10_9_b10_b6
            · exact ok_root_3_10_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_3_10_9_b10_b8
            · exact ok_root_3_10_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
            · exact ok_root_3_10_9_b10_b10
            · exact ok_root_3_10_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_3_10_9_b10_b12
            · exact ok_root_3_10_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2391)
            · exact ok_root_3_10_9_b10_b14
            · exact ok_root_3_10_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
            · exact ok_root_3_10_9_b10_b16
            · exact ok_root_3_10_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
            · exact ok_root_3_10_9_b10_b18
            · exact ok_root_3_10_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_3_10_9_b10_b20
            · exact ok_root_3_10_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_3_10_9_b10_b22
            · exact ok_root_3_10_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_3_10_9_b10_b24
            · exact ok_root_3_10_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_3_10_9_b10_b26
            · exact ok_root_3_10_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2448)
            · exact ok_root_3_10_9_b10_b28
            · exact ok_root_3_10_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
            · exact ok_root_3_10_9_b10_b30
            · exact ok_root_3_10_9_b10_b31

private theorem ok_root_3_10_9_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l suffix2511 = some suffix2538 := by decide +kernel

private theorem ok_root_3_10_9_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r suffix2538 = some suffix2539 := by decide +kernel

private theorem ok_root_3_10_9_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l suffix2539 = some suffix2555 := by decide +kernel

private theorem ok_root_3_10_9_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r suffix2555 = some suffix2556 := by decide +kernel

private theorem ok_root_3_10_9_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l suffix2556 = some suffix2589 := by decide +kernel

private theorem ok_root_3_10_9_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r suffix2589 = some suffix2590 := by decide +kernel

private theorem ok_root_3_10_9_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l suffix2590 = some suffix2619 := by decide +kernel

private theorem ok_root_3_10_9_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r suffix2619 = some suffix2620 := by decide +kernel

private theorem ok_root_3_10_9_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l suffix2620 = some suffix2653 := by decide +kernel

private theorem ok_root_3_10_9_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r suffix2653 = some suffix2675 := by decide +kernel

private theorem ok_root_3_10_9_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l suffix2675 = some suffix2704 := by decide +kernel

private theorem ok_root_3_10_9_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r suffix2704 = some suffix2710 := by decide +kernel

private theorem ok_root_3_10_9_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l suffix2710 = some suffix2743 := by decide +kernel

private theorem ok_root_3_10_9_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r suffix2743 = some suffix2776 := by decide +kernel

private theorem ok_root_3_10_9_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l suffix2776 = some suffix2809 := by decide +kernel

private theorem ok_root_3_10_9_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r suffix2809 = some suffix2831 := by decide +kernel

private theorem ok_root_3_10_9_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.l suffix2831 = some suffix2832 := by decide +kernel

private theorem ok_root_3_10_9_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.l T5_9.r.r suffix2832 = some suffix2832 := by decide +kernel

private theorem ok_root_3_10_9_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.l suffix2832 = some suffix2833 := by decide +kernel

private theorem ok_root_3_10_9_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.r.r T5_9.r.r suffix2833 = some suffix2833 := by decide +kernel

private theorem ok_root_3_10_9_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.l suffix2833 = some suffix2834 := by decide +kernel

private theorem ok_root_3_10_9_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.l T5_9.r.r suffix2834 = some suffix2835 := by decide +kernel

private theorem ok_root_3_10_9_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.l suffix2835 = some suffix2836 := by decide +kernel

private theorem ok_root_3_10_9_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.r.r T5_9.r.r suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_3_10_9_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.l suffix2837 = some suffix2855 := by decide +kernel

private theorem ok_root_3_10_9_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.l T5_9.r.r suffix2855 = some suffix2856 := by decide +kernel

private theorem ok_root_3_10_9_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.l suffix2856 = some suffix2867 := by decide +kernel

private theorem ok_root_3_10_9_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.r.r T5_9.r.r suffix2867 = some suffix2868 := by decide +kernel

private theorem ok_root_3_10_9_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.l suffix2868 = some suffix2900 := by decide +kernel

private theorem ok_root_3_10_9_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.l T5_9.r.r suffix2900 = some suffix2901 := by decide +kernel

private theorem ok_root_3_10_9_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.l suffix2901 = some suffix2933 := by decide +kernel

private theorem ok_root_3_10_9_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.r.r T5_9.r.r suffix2933 = some suffix2934 := by decide +kernel

private theorem ok_root_3_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.r suffix2510 = some suffix2934 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.r T3_3.l T4_10.r T5_9.r suffix2511 = some suffix2934
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_3_10_9_b11_b0
            · exact ok_root_3_10_9_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_3_10_9_b11_b2
            · exact ok_root_3_10_9_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_3_10_9_b11_b4
            · exact ok_root_3_10_9_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_3_10_9_b11_b6
            · exact ok_root_3_10_9_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
            · exact ok_root_3_10_9_b11_b8
            · exact ok_root_3_10_9_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
            · exact ok_root_3_10_9_b11_b10
            · exact ok_root_3_10_9_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_3_10_9_b11_b12
            · exact ok_root_3_10_9_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2809)
            · exact ok_root_3_10_9_b11_b14
            · exact ok_root_3_10_9_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_3_10_9_b11_b16
            · exact ok_root_3_10_9_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
            · exact ok_root_3_10_9_b11_b18
            · exact ok_root_3_10_9_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_3_10_9_b11_b20
            · exact ok_root_3_10_9_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_3_10_9_b11_b22
            · exact ok_root_3_10_9_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_3_10_9_b11_b24
            · exact ok_root_3_10_9_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_3_10_9_b11_b26
            · exact ok_root_3_10_9_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_3_10_9_b11_b28
            · exact ok_root_3_10_9_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_3_10_9_b11_b30
            · exact ok_root_3_10_9_b11_b31

private theorem ok_root_3_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.r T4_10.l T5_9.l suffix2934 = some suffix3013 := by decide +kernel

private theorem ok_root_3_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.r T4_10.l T5_9.r suffix3013 = some suffix3062 := by decide +kernel

private theorem ok_root_3_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_3.r T4_10.r T5_9.l suffix3062 = some suffix3227 := by decide +kernel

private theorem ok_root_3_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_3.r T4_10.r T5_9.r suffix3227 = some suffix3428 := by decide +kernel

private theorem ok_root_3_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.l T4_10.l T5_9.l suffix3428 = some suffix3428 := by decide +kernel

private theorem ok_root_3_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.l T4_10.l T5_9.r suffix3428 = some suffix3428 := by decide +kernel

private theorem ok_root_3_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.l T4_10.r T5_9.l suffix3428 = some suffix3429 := by decide +kernel

private theorem ok_root_3_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.l T4_10.r T5_9.r suffix3429 = some suffix3429 := by decide +kernel

private theorem ok_root_3_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.r T4_10.l T5_9.l suffix3429 = some suffix3429 := by decide +kernel

private theorem ok_root_3_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.r T4_10.l T5_9.r suffix3429 = some suffix3429 := by decide +kernel

private theorem ok_root_3_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_3.r T4_10.r T5_9.l suffix3429 = some suffix3430 := by decide +kernel

private theorem ok_root_3_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_3.r T4_10.r T5_9.r suffix3430 = some suffix3431 := by decide +kernel

private theorem ok_root_3_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.l T4_10.l T5_9.l suffix3431 = some suffix3432 := by decide +kernel

private theorem ok_root_3_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.l T4_10.l T5_9.r suffix3432 = some suffix3433 := by decide +kernel

private theorem ok_root_3_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.l T4_10.r T5_9.l suffix3433 = some suffix3434 := by decide +kernel

private theorem ok_root_3_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.l T4_10.r T5_9.r suffix3434 = some suffix3439 := by decide +kernel

private theorem ok_root_3_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.r T4_10.l T5_9.l suffix3439 = some suffix3440 := by decide +kernel

private theorem ok_root_3_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.r T4_10.l T5_9.r suffix3440 = some suffix3441 := by decide +kernel

private theorem ok_root_3_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_3.r T4_10.r T5_9.l suffix3441 = some suffix3442 := by decide +kernel

private theorem ok_root_3_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_3.r T4_10.r T5_9.r suffix3442 = some suffix3451 := by decide +kernel

private theorem ok_root_3_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_3.v).add T4_10.v).add T5_9.v) T1_9 T2_1 T3_3 T4_10 T5_9 suffix1512 = some suffix3451 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_3 T4_10 T5_9 suffix1513 = some suffix3451
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_3_10_9_b0
            · exact ok_root_3_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
            · exact ok_root_3_10_9_b2
            · exact ok_root_3_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
            · exact ok_root_3_10_9_b4
            · exact ok_root_3_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_3_10_9_b6
            · exact ok_root_3_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_3_10_9_b8
            · exact ok_root_3_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_3_10_9_b10
            · exact ok_root_3_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
            · exact ok_root_3_10_9_b12
            · exact ok_root_3_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_3_10_9_b14
            · exact ok_root_3_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
            · exact ok_root_3_10_9_b16
            · exact ok_root_3_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_3_10_9_b18
            · exact ok_root_3_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_3_10_9_b20
            · exact ok_root_3_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3430)
            · exact ok_root_3_10_9_b22
            · exact ok_root_3_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_3_10_9_b24
            · exact ok_root_3_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
            · exact ok_root_3_10_9_b26
            · exact ok_root_3_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
            · exact ok_root_3_10_9_b28
            · exact ok_root_3_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_3_10_9_b30
            · exact ok_root_3_10_9_b31

private theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix3451 = some suffix3466 := by decide +kernel

private theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix3466 = some suffix3466 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix1481 = some suffix3466 := by
  have h12 : allH [] run_root_3_10 suffix3466 = some suffix3466 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

private theorem ok_root_3_11 : run_root_3 T4_11 suffix3466 = some suffix3529 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1453 = some suffix3529 := by
  have h12 : allH [] run_root_3 suffix3529 = some suffix3529 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix3529 = some suffix3571 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix3571 = some suffix3581 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3581 = some suffix3600 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_7.v).add v.v) T1_9 T2_1 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix3600 = some suffix3600 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix3600 = some suffix3600 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix3600 = some suffix3600 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix3600 = some suffix3600 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix3600 = some suffix3601 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix3601 = some suffix3626 := by decide +kernel

private noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_7.v).add T4_6.v).add v.v) T1_9 T2_1 T3_7 T4_6 v

private theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix3626 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_5 : run_root_7_6 T5_5 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_6_10 : run_root_7_6 T5_10 suffix3634 = some suffix3678 := by decide +kernel

private theorem ok_root_7_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.l T4_6.l T5_11.l suffix3679 = some suffix3792 := by decide +kernel

private theorem ok_root_7_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.l T4_6.l T5_11.r suffix3792 = some suffix3804 := by decide +kernel

private theorem ok_root_7_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.l T4_6.r T5_11.l suffix3804 = some suffix3889 := by decide +kernel

private theorem ok_root_7_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.l T4_6.r T5_11.r suffix3889 = some suffix3896 := by decide +kernel

private theorem ok_root_7_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.r T4_6.l T5_11.l suffix3896 = some suffix4141 := by decide +kernel

private theorem ok_root_7_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.r T4_6.l T5_11.r suffix4141 = some suffix4186 := by decide +kernel

private theorem ok_root_7_6_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.l suffix4187 = some suffix4216 := by decide +kernel

private theorem ok_root_7_6_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.r suffix4216 = some suffix4245 := by decide +kernel

private theorem ok_root_7_6_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.l suffix4245 = some suffix4246 := by decide +kernel

private theorem ok_root_7_6_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.r suffix4246 = some suffix4265 := by decide +kernel

private theorem ok_root_7_6_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.l suffix4265 = some suffix4266 := by decide +kernel

private theorem ok_root_7_6_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.r suffix4266 = some suffix4281 := by decide +kernel

private theorem ok_root_7_6_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.l suffix4281 = some suffix4282 := by decide +kernel

private theorem ok_root_7_6_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.r suffix4282 = some suffix4292 := by decide +kernel

private theorem ok_root_7_6_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.l suffix4292 = some suffix4293 := by decide +kernel

private theorem ok_root_7_6_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.r suffix4293 = some suffix4294 := by decide +kernel

private theorem ok_root_7_6_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.l suffix4294 = some suffix4295 := by decide +kernel

private theorem ok_root_7_6_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.r suffix4295 = some suffix4296 := by decide +kernel

private theorem ok_root_7_6_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.l suffix4296 = some suffix4297 := by decide +kernel

private theorem ok_root_7_6_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.r suffix4297 = some suffix4298 := by decide +kernel

private theorem ok_root_7_6_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.r T5_11.l.l suffix4298 = some suffix4298 := by decide +kernel

private theorem ok_root_7_6_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_1.l.r T3_7.r.r T4_6.r.r T5_11.l.r suffix4298 = some suffix4299 := by decide +kernel

private theorem ok_root_7_6_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.l suffix4299 = some suffix4332 := by decide +kernel

private theorem ok_root_7_6_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.l T3_7.r.l T4_6.r.l T5_11.l.r suffix4332 = some suffix4365 := by decide +kernel

private theorem ok_root_7_6_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.l suffix4365 = some suffix4366 := by decide +kernel

private theorem ok_root_7_6_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.l T3_7.r.l T4_6.r.r T5_11.l.r suffix4366 = some suffix4399 := by decide +kernel

private theorem ok_root_7_6_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.l suffix4399 = some suffix4400 := by decide +kernel

private theorem ok_root_7_6_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.l T3_7.r.r T4_6.r.l T5_11.l.r suffix4400 = some suffix4433 := by decide +kernel

private theorem ok_root_7_6_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.l suffix4433 = some suffix4434 := by decide +kernel

private theorem ok_root_7_6_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.l T3_7.r.r T4_6.r.r T5_11.l.r suffix4434 = some suffix4467 := by decide +kernel

private theorem ok_root_7_6_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.l suffix4467 = some suffix4468 := by decide +kernel

private theorem ok_root_7_6_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.r T3_7.r.l T4_6.r.l T5_11.l.r suffix4468 = some suffix4469 := by decide +kernel

private theorem ok_root_7_6_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.l suffix4469 = some suffix4470 := by decide +kernel

private theorem ok_root_7_6_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.r T3_7.r.l T4_6.r.r T5_11.l.r suffix4470 = some suffix4471 := by decide +kernel

private theorem ok_root_7_6_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.l suffix4471 = some suffix4472 := by decide +kernel

private theorem ok_root_7_6_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.r T3_7.r.r T4_6.r.l T5_11.l.r suffix4472 = some suffix4487 := by decide +kernel

private theorem ok_root_7_6_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_1.l.r T3_7.r.r T4_6.r.r T5_11.l.l suffix4487 = some suffix4488 := by decide +kernel

private theorem ok_root_7_6_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_1.l.r T3_7.r.r T4_6.r.r T5_11.l.r suffix4488 = some suffix4489 := by decide +kernel

private theorem ok_root_7_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_1.l T3_7.r T4_6.r T5_11.l suffix4186 = some suffix4489 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_1.l T3_7.r T4_6.r T5_11.l suffix4187 = some suffix4489
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4299)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4216)
            · exact ok_root_7_6_11_b6_b0
            · exact ok_root_7_6_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
            · exact ok_root_7_6_11_b6_b2
            · exact ok_root_7_6_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
            · exact ok_root_7_6_11_b6_b4
            · exact ok_root_7_6_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_7_6_11_b6_b6
            · exact ok_root_7_6_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
            · exact ok_root_7_6_11_b6_b8
            · exact ok_root_7_6_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
            · exact ok_root_7_6_11_b6_b10
            · exact ok_root_7_6_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
            · exact ok_root_7_6_11_b6_b12
            · exact ok_root_7_6_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4298)
            · exact ok_root_7_6_11_b6_b14
            · exact ok_root_7_6_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_7_6_11_b6_b16
            · exact ok_root_7_6_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4366)
            · exact ok_root_7_6_11_b6_b18
            · exact ok_root_7_6_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_7_6_11_b6_b20
            · exact ok_root_7_6_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
            · exact ok_root_7_6_11_b6_b22
            · exact ok_root_7_6_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
            · exact ok_root_7_6_11_b6_b24
            · exact ok_root_7_6_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4470)
            · exact ok_root_7_6_11_b6_b26
            · exact ok_root_7_6_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4472)
            · exact ok_root_7_6_11_b6_b28
            · exact ok_root_7_6_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4488)
            · exact ok_root_7_6_11_b6_b30
            · exact ok_root_7_6_11_b6_b31

private theorem ok_root_7_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_1.l T3_7.r T4_6.r T5_11.r suffix4489 = some suffix4634 := by decide +kernel

private theorem ok_root_7_6_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_7.l T4_6.l T5_11.l suffix4634 = some suffix4635 := by decide +kernel

private theorem ok_root_7_6_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_7.l T4_6.l T5_11.r suffix4635 = some suffix4635 := by decide +kernel

private theorem ok_root_7_6_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_7.l T4_6.r T5_11.l suffix4635 = some suffix4636 := by decide +kernel

private theorem ok_root_7_6_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_7.l T4_6.r T5_11.r suffix4636 = some suffix4637 := by decide +kernel

private theorem ok_root_7_6_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_1.r T3_7.r T4_6.l T5_11.l suffix4637 = some suffix4638 := by decide +kernel

private theorem ok_root_7_6_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_1.r T3_7.r T4_6.l T5_11.r suffix4638 = some suffix4639 := by decide +kernel

private theorem ok_root_7_6_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_1.r T3_7.r T4_6.r T5_11.l suffix4639 = some suffix4640 := by decide +kernel

private theorem ok_root_7_6_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_1.r T3_7.r T4_6.r T5_11.r suffix4640 = some suffix4645 := by decide +kernel

private theorem ok_root_7_6_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_7.l T4_6.l T5_11.l suffix4645 = some suffix4710 := by decide +kernel

private theorem ok_root_7_6_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_7.l T4_6.l T5_11.r suffix4710 = some suffix4717 := by decide +kernel

private theorem ok_root_7_6_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_7.l T4_6.r T5_11.l suffix4717 = some suffix4751 := by decide +kernel

private theorem ok_root_7_6_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_7.l T4_6.r T5_11.r suffix4751 = some suffix4760 := by decide +kernel

private theorem ok_root_7_6_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.l.l T5_11.l.l suffix4761 = some suffix4781 := by decide +kernel

private theorem ok_root_7_6_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.l.l T5_11.l.r suffix4781 = some suffix4806 := by decide +kernel

private theorem ok_root_7_6_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.l.r T5_11.l.l suffix4806 = some suffix4837 := by decide +kernel

private theorem ok_root_7_6_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.l.r T5_11.l.r suffix4837 = some suffix4870 := by decide +kernel

private theorem ok_root_7_6_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.l.l T5_11.l.l suffix4870 = some suffix4871 := by decide +kernel

private theorem ok_root_7_6_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.l.l T5_11.l.r suffix4871 = some suffix4895 := by decide +kernel

private theorem ok_root_7_6_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.l.r T5_11.l.l suffix4895 = some suffix4896 := by decide +kernel

private theorem ok_root_7_6_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.l.r T5_11.l.r suffix4896 = some suffix4929 := by decide +kernel

private theorem ok_root_7_6_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.l.l T5_11.l.l suffix4929 = some suffix4929 := by decide +kernel

private theorem ok_root_7_6_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.l.l T5_11.l.r suffix4929 = some suffix4930 := by decide +kernel

private theorem ok_root_7_6_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.l.r T5_11.l.l suffix4930 = some suffix4931 := by decide +kernel

private theorem ok_root_7_6_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.l.r T5_11.l.r suffix4931 = some suffix4947 := by decide +kernel

private theorem ok_root_7_6_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.l.l T5_11.l.l suffix4947 = some suffix4947 := by decide +kernel

private theorem ok_root_7_6_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.l.l T5_11.l.r suffix4947 = some suffix4948 := by decide +kernel

private theorem ok_root_7_6_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.l.r T5_11.l.l suffix4948 = some suffix4949 := by decide +kernel

private theorem ok_root_7_6_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.l.r T5_11.l.r suffix4949 = some suffix4950 := by decide +kernel

private theorem ok_root_7_6_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.l.l T5_11.l.l suffix4950 = some suffix4955 := by decide +kernel

private theorem ok_root_7_6_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.l.l T5_11.l.r suffix4955 = some suffix4971 := by decide +kernel

private theorem ok_root_7_6_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.l.r T5_11.l.l suffix4971 = some suffix4982 := by decide +kernel

private theorem ok_root_7_6_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.l.r T5_11.l.r suffix4982 = some suffix5012 := by decide +kernel

private theorem ok_root_7_6_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.l.l T5_11.l.l suffix5012 = some suffix5013 := by decide +kernel

private theorem ok_root_7_6_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.l.l T5_11.l.r suffix5013 = some suffix5014 := by decide +kernel

private theorem ok_root_7_6_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.l.r T5_11.l.l suffix5014 = some suffix5015 := by decide +kernel

private theorem ok_root_7_6_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.l.r T5_11.l.r suffix5015 = some suffix5047 := by decide +kernel

private theorem ok_root_7_6_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.l.l T5_11.l.l suffix5047 = some suffix5047 := by decide +kernel

private theorem ok_root_7_6_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.l.l T5_11.l.r suffix5047 = some suffix5048 := by decide +kernel

private theorem ok_root_7_6_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.l.r T5_11.l.l suffix5048 = some suffix5048 := by decide +kernel

private theorem ok_root_7_6_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.l.r T5_11.l.r suffix5048 = some suffix5054 := by decide +kernel

private theorem ok_root_7_6_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.l.l T5_11.l.l suffix5054 = some suffix5054 := by decide +kernel

private theorem ok_root_7_6_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.l.l T5_11.l.r suffix5054 = some suffix5055 := by decide +kernel

private theorem ok_root_7_6_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.l.r T5_11.l.l suffix5055 = some suffix5056 := by decide +kernel

private theorem ok_root_7_6_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.l.r T5_11.l.r suffix5056 = some suffix5057 := by decide +kernel

private theorem ok_root_7_6_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_1.l T3_7.r T4_6.l T5_11.l suffix4760 = some suffix5057 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_1.l T3_7.r T4_6.l T5_11.l suffix4761 = some suffix5057
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4950)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4870)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_7_6_11_b20_b0
            · exact ok_root_7_6_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
            · exact ok_root_7_6_11_b20_b2
            · exact ok_root_7_6_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4871)
            · exact ok_root_7_6_11_b20_b4
            · exact ok_root_7_6_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
            · exact ok_root_7_6_11_b20_b6
            · exact ok_root_7_6_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
            · exact ok_root_7_6_11_b20_b8
            · exact ok_root_7_6_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
            · exact ok_root_7_6_11_b20_b10
            · exact ok_root_7_6_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
            · exact ok_root_7_6_11_b20_b12
            · exact ok_root_7_6_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_7_6_11_b20_b14
            · exact ok_root_7_6_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_7_6_11_b20_b16
            · exact ok_root_7_6_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4982)
            · exact ok_root_7_6_11_b20_b18
            · exact ok_root_7_6_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_7_6_11_b20_b20
            · exact ok_root_7_6_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5015)
            · exact ok_root_7_6_11_b20_b22
            · exact ok_root_7_6_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_7_6_11_b20_b24
            · exact ok_root_7_6_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5048)
            · exact ok_root_7_6_11_b20_b26
            · exact ok_root_7_6_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5054)
            · exact ok_root_7_6_11_b20_b28
            · exact ok_root_7_6_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5056)
            · exact ok_root_7_6_11_b20_b30
            · exact ok_root_7_6_11_b20_b31

private theorem ok_root_7_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_1.l T3_7.r T4_6.l T5_11.r suffix5057 = some suffix5215 := by decide +kernel

private theorem ok_root_7_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_1.l T3_7.r T4_6.r T5_11.l suffix5215 = some suffix5457 := by decide +kernel

private theorem ok_root_7_6_11_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.r.l suffix5458 = some suffix5491 := by decide +kernel

private theorem ok_root_7_6_11_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.r.l T5_11.r.r suffix5491 = some suffix5492 := by decide +kernel

private theorem ok_root_7_6_11_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.r.l suffix5492 = some suffix5517 := by decide +kernel

private theorem ok_root_7_6_11_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.l T3_7.r.l T4_6.r.r T5_11.r.r suffix5517 = some suffix5518 := by decide +kernel

private theorem ok_root_7_6_11_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.r.l suffix5518 = some suffix5551 := by decide +kernel

private theorem ok_root_7_6_11_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.r.l T5_11.r.r suffix5551 = some suffix5552 := by decide +kernel

private theorem ok_root_7_6_11_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.r.l suffix5552 = some suffix5585 := by decide +kernel

private theorem ok_root_7_6_11_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.l T3_7.r.r T4_6.r.r T5_11.r.r suffix5585 = some suffix5586 := by decide +kernel

private theorem ok_root_7_6_11_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.r.l suffix5586 = some suffix5610 := by decide +kernel

private theorem ok_root_7_6_11_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.r.l T5_11.r.r suffix5610 = some suffix5611 := by decide +kernel

private theorem ok_root_7_6_11_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.r.l suffix5611 = some suffix5612 := by decide +kernel

private theorem ok_root_7_6_11_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.r T3_7.r.l T4_6.r.r T5_11.r.r suffix5612 = some suffix5613 := by decide +kernel

private theorem ok_root_7_6_11_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.r.l suffix5613 = some suffix5642 := by decide +kernel

private theorem ok_root_7_6_11_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.r.l T5_11.r.r suffix5642 = some suffix5647 := by decide +kernel

private theorem ok_root_7_6_11_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.r.r T5_11.r.l suffix5647 = some suffix5648 := by decide +kernel

private theorem ok_root_7_6_11_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.l T2_1.l.r T3_7.r.r T4_6.r.r T5_11.r.r suffix5648 = some suffix5649 := by decide +kernel

private theorem ok_root_7_6_11_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.r.l T5_11.r.l suffix5649 = some suffix5677 := by decide +kernel

private theorem ok_root_7_6_11_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.r.l T5_11.r.r suffix5677 = some suffix5678 := by decide +kernel

private theorem ok_root_7_6_11_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.r.r T5_11.r.l suffix5678 = some suffix5679 := by decide +kernel

private theorem ok_root_7_6_11_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.l T3_7.r.l T4_6.r.r T5_11.r.r suffix5679 = some suffix5680 := by decide +kernel

private theorem ok_root_7_6_11_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.r.l T5_11.r.l suffix5680 = some suffix5713 := by decide +kernel

private theorem ok_root_7_6_11_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.r.l T5_11.r.r suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_7_6_11_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.r.r T5_11.r.l suffix5714 = some suffix5715 := by decide +kernel

private theorem ok_root_7_6_11_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.l.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.l T3_7.r.r T4_6.r.r T5_11.r.r suffix5715 = some suffix5716 := by decide +kernel

private theorem ok_root_7_6_11_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.r.l T5_11.r.l suffix5716 = some suffix5717 := by decide +kernel

private theorem ok_root_7_6_11_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.r.l T5_11.r.r suffix5717 = some suffix5718 := by decide +kernel

private theorem ok_root_7_6_11_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.r.r T5_11.r.l suffix5718 = some suffix5719 := by decide +kernel

private theorem ok_root_7_6_11_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.l.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.r T3_7.r.l T4_6.r.r T5_11.r.r suffix5719 = some suffix5720 := by decide +kernel

private theorem ok_root_7_6_11_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.r.l T5_11.r.l suffix5720 = some suffix5721 := by decide +kernel

private theorem ok_root_7_6_11_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.l.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.r.l T5_11.r.r suffix5721 = some suffix5722 := by decide +kernel

private theorem ok_root_7_6_11_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.l.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.r.r T5_11.r.l suffix5722 = some suffix5723 := by decide +kernel

private theorem ok_root_7_6_11_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_1.l.r.v).add T3_7.r.r.v).add T4_6.r.r.v).add T5_11.r.r.v) T1_9.r.r T2_1.l.r T3_7.r.r T4_6.r.r T5_11.r.r suffix5723 = some suffix5724 := by decide +kernel

private theorem ok_root_7_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_1.l T3_7.r T4_6.r T5_11.r suffix5457 = some suffix5724 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_1.l T3_7.r T4_6.r T5_11.r suffix5458 = some suffix5724
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
            · exact ok_root_7_6_11_b23_b0
            · exact ok_root_7_6_11_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
            · exact ok_root_7_6_11_b23_b2
            · exact ok_root_7_6_11_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5551)
            · exact ok_root_7_6_11_b23_b4
            · exact ok_root_7_6_11_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5585)
            · exact ok_root_7_6_11_b23_b6
            · exact ok_root_7_6_11_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
            · exact ok_root_7_6_11_b23_b8
            · exact ok_root_7_6_11_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
            · exact ok_root_7_6_11_b23_b10
            · exact ok_root_7_6_11_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5642)
            · exact ok_root_7_6_11_b23_b12
            · exact ok_root_7_6_11_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5648)
            · exact ok_root_7_6_11_b23_b14
            · exact ok_root_7_6_11_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_7_6_11_b23_b16
            · exact ok_root_7_6_11_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5679)
            · exact ok_root_7_6_11_b23_b18
            · exact ok_root_7_6_11_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
            · exact ok_root_7_6_11_b23_b20
            · exact ok_root_7_6_11_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
            · exact ok_root_7_6_11_b23_b22
            · exact ok_root_7_6_11_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5720)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5717)
            · exact ok_root_7_6_11_b23_b24
            · exact ok_root_7_6_11_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5719)
            · exact ok_root_7_6_11_b23_b26
            · exact ok_root_7_6_11_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5721)
            · exact ok_root_7_6_11_b23_b28
            · exact ok_root_7_6_11_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5723)
            · exact ok_root_7_6_11_b23_b30
            · exact ok_root_7_6_11_b23_b31

private theorem ok_root_7_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_7.l T4_6.l T5_11.l suffix5724 = some suffix5724 := by decide +kernel

private theorem ok_root_7_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_7.l T4_6.l T5_11.r suffix5724 = some suffix5725 := by decide +kernel

private theorem ok_root_7_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_7.l T4_6.r T5_11.l suffix5725 = some suffix5726 := by decide +kernel

private theorem ok_root_7_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_7.l T4_6.r T5_11.r suffix5726 = some suffix5727 := by decide +kernel

private theorem ok_root_7_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_1.r T3_7.r T4_6.l T5_11.l suffix5727 = some suffix5728 := by decide +kernel

private theorem ok_root_7_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.r T2_1.r T3_7.r T4_6.l T5_11.r suffix5728 = some suffix5729 := by decide +kernel

private theorem ok_root_7_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.r T2_1.r T3_7.r T4_6.r T5_11.l suffix5729 = some suffix5736 := by decide +kernel

private theorem ok_root_7_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.r T2_1.r T3_7.r T4_6.r T5_11.r suffix5736 = some suffix5752 := by decide +kernel

private theorem ok_root_7_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_7.v).add T4_6.v).add T5_11.v) T1_9 T2_1 T3_7 T4_6 T5_11 suffix3678 = some suffix5752 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_7 T4_6 T5_11 suffix3679 = some suffix5752
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4645)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3792)
            · exact ok_root_7_6_11_b0
            · exact ok_root_7_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
            · exact ok_root_7_6_11_b2
            · exact ok_root_7_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_7_6_11_b4
            · exact ok_root_7_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
            · exact ok_root_7_6_11_b6
            · exact ok_root_7_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
            · exact ok_root_7_6_11_b8
            · exact ok_root_7_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4636)
            · exact ok_root_7_6_11_b10
            · exact ok_root_7_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
            · exact ok_root_7_6_11_b12
            · exact ok_root_7_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4640)
            · exact ok_root_7_6_11_b14
            · exact ok_root_7_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
            · exact ok_root_7_6_11_b16
            · exact ok_root_7_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4751)
            · exact ok_root_7_6_11_b18
            · exact ok_root_7_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5057)
            · exact ok_root_7_6_11_b20
            · exact ok_root_7_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5457)
            · exact ok_root_7_6_11_b22
            · exact ok_root_7_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5724)
            · exact ok_root_7_6_11_b24
            · exact ok_root_7_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5726)
            · exact ok_root_7_6_11_b26
            · exact ok_root_7_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5728)
            · exact ok_root_7_6_11_b28
            · exact ok_root_7_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5736)
            · exact ok_root_7_6_11_b30
            · exact ok_root_7_6_11_b31

private theorem ok_root_7_6 : run_root_7 T4_6 suffix3626 = some suffix5752 := by
  have h12 : allH [] run_root_7_6 suffix5752 = some suffix5752 := rfl
  have h11 := prepend (f := run_root_7_6) ok_root_7_6_11 h12
  have h10 := prepend (f := run_root_7_6) ok_root_7_6_10 h11
  have h9 := prepend (f := run_root_7_6) ok_root_7_6_9 h10
  have h8 := prepend (f := run_root_7_6) ok_root_7_6_8 h9
  have h7 := prepend (f := run_root_7_6) ok_root_7_6_7 h8
  have h6 := prepend (f := run_root_7_6) ok_root_7_6_6 h7
  have h5 := prepend (f := run_root_7_6) ok_root_7_6_5 h6
  have h4 := prepend (f := run_root_7_6) ok_root_7_6_4 h5
  have h3 := prepend (f := run_root_7_6) ok_root_7_6_3 h4
  have h2 := prepend (f := run_root_7_6) ok_root_7_6_2 h3
  have h1 := prepend (f := run_root_7_6) ok_root_7_6_1 h2
  have h0 := prepend (f := run_root_7_6) ok_root_7_6_0 h1
  exact h0

private theorem ok_root_7_7 : run_root_7 T4_7 suffix5752 = some suffix5826 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix5826 = some suffix5843 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix5843 = some suffix5848 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix5848 = some suffix5850 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix5850 = some suffix5850 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3600 = some suffix5850 := by
  have h12 : allH [] run_root_7 suffix5850 = some suffix5850 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix5850 = some suffix6005 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix6005 = some suffix6032 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix6032 = some suffix6054 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix6054 = some suffix6059 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_1.v) T1_9 T2_1 L3 L4 L5 suffix0 = some suffix6059 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_1 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_01

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_1 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_1 L3 L4 L5 hs_9_1 = true := by
  rw [Replay09_01.original]
  exact Replay09_01.checked
#print axioms sub2_9_1
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_1 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
