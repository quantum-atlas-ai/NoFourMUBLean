import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_0.v).add v.v) T1_8 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix15 = some suffix63 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix63 = some suffix215 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix215 = some suffix278 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix278 = some suffix297 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix297 = some suffix304 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix304 = some suffix353 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add v.v) T1_8 T2_0 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix353 = some suffix354 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix354 = some suffix354 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix354 = some suffix354 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix354 = some suffix354 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix354 = some suffix355 := by decide +kernel

private noncomputable def run_root_7_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_5.v).add v.v) T1_8 T2_0 T3_7 T4_5 v

private theorem ok_root_7_5_0 : run_root_7_5 T5_0 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_1 : run_root_7_5 T5_1 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_2 : run_root_7_5 T5_2 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_3 : run_root_7_5 T5_3 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_4 : run_root_7_5 T5_4 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_5 : run_root_7_5 T5_5 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_6 : run_root_7_5 T5_6 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_7 : run_root_7_5 T5_7 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_8 : run_root_7_5 T5_8 suffix355 = some suffix355 := by decide +kernel

private theorem ok_root_7_5_9 : run_root_7_5 T5_9 suffix355 = some suffix359 := by decide +kernel

private theorem ok_root_7_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_5.l T5_10.l suffix360 = some suffix361 := by decide +kernel

private theorem ok_root_7_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_5.l T5_10.r suffix361 = some suffix361 := by decide +kernel

private theorem ok_root_7_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_5.r T5_10.l suffix361 = some suffix369 := by decide +kernel

private theorem ok_root_7_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_5.r T5_10.r suffix369 = some suffix377 := by decide +kernel

private theorem ok_root_7_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_5.l T5_10.l suffix377 = some suffix377 := by decide +kernel

private theorem ok_root_7_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_5.l T5_10.r suffix377 = some suffix377 := by decide +kernel

private theorem ok_root_7_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_5.r T5_10.l suffix377 = some suffix378 := by decide +kernel

private theorem ok_root_7_5_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_5.r T5_10.r suffix378 = some suffix380 := by decide +kernel

private theorem ok_root_7_5_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_5.l T5_10.l suffix380 = some suffix380 := by decide +kernel

private theorem ok_root_7_5_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_5.l T5_10.r suffix380 = some suffix380 := by decide +kernel

private theorem ok_root_7_5_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_5.r T5_10.l suffix380 = some suffix380 := by decide +kernel

private theorem ok_root_7_5_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_5.r T5_10.r suffix380 = some suffix381 := by decide +kernel

private theorem ok_root_7_5_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_5.l T5_10.l suffix381 = some suffix381 := by decide +kernel

private theorem ok_root_7_5_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_5.l T5_10.r suffix381 = some suffix381 := by decide +kernel

private theorem ok_root_7_5_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_5.r T5_10.l suffix381 = some suffix381 := by decide +kernel

private theorem ok_root_7_5_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_5.r T5_10.r suffix381 = some suffix381 := by decide +kernel

private theorem ok_root_7_5_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_5.l T5_10.l suffix381 = some suffix384 := by decide +kernel

private theorem ok_root_7_5_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_5.l T5_10.r suffix384 = some suffix385 := by decide +kernel

private theorem ok_root_7_5_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_5.r T5_10.l suffix385 = some suffix493 := by decide +kernel

private theorem ok_root_7_5_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_5.r T5_10.r suffix493 = some suffix734 := by decide +kernel

private theorem ok_root_7_5_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_5.l T5_10.l suffix734 = some suffix735 := by decide +kernel

private theorem ok_root_7_5_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_5.l T5_10.r suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_7_5_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_5.r T5_10.l suffix736 = some suffix789 := by decide +kernel

private theorem ok_root_7_5_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_5.r T5_10.r suffix789 = some suffix916 := by decide +kernel

private theorem ok_root_7_5_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_5.l T5_10.l suffix916 = some suffix916 := by decide +kernel

private theorem ok_root_7_5_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_5.l T5_10.r suffix916 = some suffix917 := by decide +kernel

private theorem ok_root_7_5_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_5.r T5_10.l suffix917 = some suffix920 := by decide +kernel

private theorem ok_root_7_5_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_5.r T5_10.r suffix920 = some suffix980 := by decide +kernel

private theorem ok_root_7_5_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_5.l T5_10.l suffix980 = some suffix980 := by decide +kernel

private theorem ok_root_7_5_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_5.l T5_10.r suffix980 = some suffix980 := by decide +kernel

private theorem ok_root_7_5_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_5.r T5_10.l suffix980 = some suffix982 := by decide +kernel

private theorem ok_root_7_5_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_5.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_5.r T5_10.r suffix982 = some suffix1019 := by decide +kernel

private theorem ok_root_7_5_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_5.v).add T5_10.v) T1_8 T2_0 T3_7 T4_5 T5_10 suffix359 = some suffix1019 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_0 T3_7 T4_5 T5_10 suffix360 = some suffix1019
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
            · exact ok_root_7_5_10_b0
            · exact ok_root_7_5_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_7_5_10_b2
            · exact ok_root_7_5_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
            · exact ok_root_7_5_10_b4
            · exact ok_root_7_5_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
            · exact ok_root_7_5_10_b6
            · exact ok_root_7_5_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
            · exact ok_root_7_5_10_b8
            · exact ok_root_7_5_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
            · exact ok_root_7_5_10_b10
            · exact ok_root_7_5_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_7_5_10_b12
            · exact ok_root_7_5_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_7_5_10_b14
            · exact ok_root_7_5_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_7_5_10_b16
            · exact ok_root_7_5_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_7_5_10_b18
            · exact ok_root_7_5_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
            · exact ok_root_7_5_10_b20
            · exact ok_root_7_5_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
            · exact ok_root_7_5_10_b22
            · exact ok_root_7_5_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_7_5_10_b24
            · exact ok_root_7_5_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_7_5_10_b26
            · exact ok_root_7_5_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_7_5_10_b28
            · exact ok_root_7_5_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_7_5_10_b30
            · exact ok_root_7_5_10_b31

private theorem ok_root_7_5_11 : run_root_7_5 T5_11 suffix1019 = some suffix1085 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix355 = some suffix1085 := by
  have h12 : allH [] run_root_7_5 suffix1085 = some suffix1085 := rfl
  have h11 := prepend (f := run_root_7_5) ok_root_7_5_11 h12
  have h10 := prepend (f := run_root_7_5) ok_root_7_5_10 h11
  have h9 := prepend (f := run_root_7_5) ok_root_7_5_9 h10
  have h8 := prepend (f := run_root_7_5) ok_root_7_5_8 h9
  have h7 := prepend (f := run_root_7_5) ok_root_7_5_7 h8
  have h6 := prepend (f := run_root_7_5) ok_root_7_5_6 h7
  have h5 := prepend (f := run_root_7_5) ok_root_7_5_5 h6
  have h4 := prepend (f := run_root_7_5) ok_root_7_5_4 h5
  have h3 := prepend (f := run_root_7_5) ok_root_7_5_3 h4
  have h2 := prepend (f := run_root_7_5) ok_root_7_5_2 h3
  have h1 := prepend (f := run_root_7_5) ok_root_7_5_1 h2
  have h0 := prepend (f := run_root_7_5) ok_root_7_5_0 h1
  exact h0

private noncomputable def run_root_7_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_6.v).add v.v) T1_8 T2_0 T3_7 T4_6 v

private theorem ok_root_7_6_0 : run_root_7_6 T5_0 suffix1085 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_1 : run_root_7_6 T5_1 suffix1086 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_2 : run_root_7_6 T5_2 suffix1086 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_3 : run_root_7_6 T5_3 suffix1086 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_4 : run_root_7_6 T5_4 suffix1086 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_5 : run_root_7_6 T5_5 suffix1086 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_6 : run_root_7_6 T5_6 suffix1086 = some suffix1086 := by decide +kernel

private theorem ok_root_7_6_7 : run_root_7_6 T5_7 suffix1086 = some suffix1087 := by decide +kernel

private theorem ok_root_7_6_8 : run_root_7_6 T5_8 suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_7_6_9 : run_root_7_6 T5_9 suffix1088 = some suffix1094 := by decide +kernel

private theorem ok_root_7_6_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_10.l suffix1095 = some suffix1106 := by decide +kernel

private theorem ok_root_7_6_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_10.r suffix1106 = some suffix1123 := by decide +kernel

private theorem ok_root_7_6_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_10.l suffix1123 = some suffix1124 := by decide +kernel

private theorem ok_root_7_6_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_10.r suffix1124 = some suffix1131 := by decide +kernel

private theorem ok_root_7_6_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_10.l suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_7_6_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_10.r suffix1132 = some suffix1139 := by decide +kernel

private theorem ok_root_7_6_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_10.l suffix1139 = some suffix1140 := by decide +kernel

private theorem ok_root_7_6_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_10.r suffix1140 = some suffix1141 := by decide +kernel

private theorem ok_root_7_6_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_10.l suffix1141 = some suffix1142 := by decide +kernel

private theorem ok_root_7_6_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_10.r suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_7_6_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_10.l suffix1143 = some suffix1143 := by decide +kernel

private theorem ok_root_7_6_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_10.r suffix1143 = some suffix1144 := by decide +kernel

private theorem ok_root_7_6_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_10.l suffix1144 = some suffix1144 := by decide +kernel

private theorem ok_root_7_6_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_10.r suffix1144 = some suffix1145 := by decide +kernel

private theorem ok_root_7_6_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_10.l suffix1145 = some suffix1145 := by decide +kernel

private theorem ok_root_7_6_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_10.r suffix1145 = some suffix1146 := by decide +kernel

private theorem ok_root_7_6_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_10.l suffix1146 = some suffix1267 := by decide +kernel

private theorem ok_root_7_6_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix1268 = some suffix1269 := by decide +kernel

private theorem ok_root_7_6_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r suffix1269 = some suffix1270 := by decide +kernel

private theorem ok_root_7_6_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l suffix1270 = some suffix1271 := by decide +kernel

private theorem ok_root_7_6_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r suffix1271 = some suffix1272 := by decide +kernel

private theorem ok_root_7_6_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l suffix1272 = some suffix1305 := by decide +kernel

private theorem ok_root_7_6_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r suffix1305 = some suffix1331 := by decide +kernel

private theorem ok_root_7_6_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l suffix1331 = some suffix1364 := by decide +kernel

private theorem ok_root_7_6_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r suffix1364 = some suffix1388 := by decide +kernel

private theorem ok_root_7_6_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l suffix1388 = some suffix1389 := by decide +kernel

private theorem ok_root_7_6_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r suffix1389 = some suffix1390 := by decide +kernel

private theorem ok_root_7_6_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l suffix1390 = some suffix1391 := by decide +kernel

private theorem ok_root_7_6_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r suffix1391 = some suffix1392 := by decide +kernel

private theorem ok_root_7_6_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l suffix1392 = some suffix1425 := by decide +kernel

private theorem ok_root_7_6_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r suffix1425 = some suffix1457 := by decide +kernel

private theorem ok_root_7_6_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l suffix1457 = some suffix1489 := by decide +kernel

private theorem ok_root_7_6_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r suffix1489 = some suffix1522 := by decide +kernel

private theorem ok_root_7_6_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.l suffix1522 = some suffix1523 := by decide +kernel

private theorem ok_root_7_6_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.l.l T4_6.l.l T5_10.r.r suffix1523 = some suffix1524 := by decide +kernel

private theorem ok_root_7_6_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.l suffix1524 = some suffix1525 := by decide +kernel

private theorem ok_root_7_6_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.l.l T4_6.l.r T5_10.r.r suffix1525 = some suffix1526 := by decide +kernel

private theorem ok_root_7_6_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.l suffix1526 = some suffix1559 := by decide +kernel

private theorem ok_root_7_6_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.l.r T4_6.l.l T5_10.r.r suffix1559 = some suffix1592 := by decide +kernel

private theorem ok_root_7_6_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.l suffix1592 = some suffix1625 := by decide +kernel

private theorem ok_root_7_6_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.l.r T4_6.l.r T5_10.r.r suffix1625 = some suffix1658 := by decide +kernel

private theorem ok_root_7_6_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.l suffix1658 = some suffix1659 := by decide +kernel

private theorem ok_root_7_6_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.l.l T4_6.l.l T5_10.r.r suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_7_6_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.l suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_7_6_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.l.l T4_6.l.r T5_10.r.r suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_7_6_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.l suffix1662 = some suffix1695 := by decide +kernel

private theorem ok_root_7_6_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.l.r T4_6.l.l T5_10.r.r suffix1695 = some suffix1728 := by decide +kernel

private theorem ok_root_7_6_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.l suffix1728 = some suffix1761 := by decide +kernel

private theorem ok_root_7_6_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.l.r T4_6.l.r T5_10.r.r suffix1761 = some suffix1794 := by decide +kernel

private theorem ok_root_7_6_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_10.r suffix1267 = some suffix1794 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_0.l T3_7.l T4_6.l T5_10.r suffix1268 = some suffix1794
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
            · exact ok_root_7_6_10_b17_b0
            · exact ok_root_7_6_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1271)
            · exact ok_root_7_6_10_b17_b2
            · exact ok_root_7_6_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
            · exact ok_root_7_6_10_b17_b4
            · exact ok_root_7_6_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
            · exact ok_root_7_6_10_b17_b6
            · exact ok_root_7_6_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_7_6_10_b17_b8
            · exact ok_root_7_6_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
            · exact ok_root_7_6_10_b17_b10
            · exact ok_root_7_6_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
            · exact ok_root_7_6_10_b17_b12
            · exact ok_root_7_6_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_7_6_10_b17_b14
            · exact ok_root_7_6_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_7_6_10_b17_b16
            · exact ok_root_7_6_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_7_6_10_b17_b18
            · exact ok_root_7_6_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
            · exact ok_root_7_6_10_b17_b20
            · exact ok_root_7_6_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_7_6_10_b17_b22
            · exact ok_root_7_6_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_7_6_10_b17_b24
            · exact ok_root_7_6_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_7_6_10_b17_b26
            · exact ok_root_7_6_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_7_6_10_b17_b28
            · exact ok_root_7_6_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_7_6_10_b17_b30
            · exact ok_root_7_6_10_b17_b31

private theorem ok_root_7_6_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_10.l suffix1794 = some suffix1803 := by decide +kernel

private theorem ok_root_7_6_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_10.r suffix1803 = some suffix1934 := by decide +kernel

private theorem ok_root_7_6_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_10.l suffix1934 = some suffix2069 := by decide +kernel

private theorem ok_root_7_6_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix2070 = some suffix2092 := by decide +kernel

private theorem ok_root_7_6_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix2092 = some suffix2099 := by decide +kernel

private theorem ok_root_7_6_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix2099 = some suffix2120 := by decide +kernel

private theorem ok_root_7_6_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix2120 = some suffix2131 := by decide +kernel

private theorem ok_root_7_6_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix2131 = some suffix2132 := by decide +kernel

private theorem ok_root_7_6_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix2132 = some suffix2132 := by decide +kernel

private theorem ok_root_7_6_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix2132 = some suffix2133 := by decide +kernel

private theorem ok_root_7_6_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix2133 = some suffix2134 := by decide +kernel

private theorem ok_root_7_6_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix2134 = some suffix2157 := by decide +kernel

private theorem ok_root_7_6_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix2157 = some suffix2175 := by decide +kernel

private theorem ok_root_7_6_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix2175 = some suffix2199 := by decide +kernel

private theorem ok_root_7_6_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix2199 = some suffix2223 := by decide +kernel

private theorem ok_root_7_6_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_7_6_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_7_6_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix2225 = some suffix2226 := by decide +kernel

private theorem ok_root_7_6_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_7_6_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix2227 = some suffix2260 := by decide +kernel

private theorem ok_root_7_6_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix2260 = some suffix2285 := by decide +kernel

private theorem ok_root_7_6_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix2285 = some suffix2318 := by decide +kernel

private theorem ok_root_7_6_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix2318 = some suffix2349 := by decide +kernel

private theorem ok_root_7_6_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix2349 = some suffix2368 := by decide +kernel

private theorem ok_root_7_6_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix2368 = some suffix2369 := by decide +kernel

private theorem ok_root_7_6_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix2369 = some suffix2380 := by decide +kernel

private theorem ok_root_7_6_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix2380 = some suffix2381 := by decide +kernel

private theorem ok_root_7_6_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix2381 = some suffix2414 := by decide +kernel

private theorem ok_root_7_6_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix2414 = some suffix2447 := by decide +kernel

private theorem ok_root_7_6_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix2447 = some suffix2480 := by decide +kernel

private theorem ok_root_7_6_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix2480 = some suffix2513 := by decide +kernel

private theorem ok_root_7_6_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix2513 = some suffix2537 := by decide +kernel

private theorem ok_root_7_6_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix2537 = some suffix2559 := by decide +kernel

private theorem ok_root_7_6_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix2559 = some suffix2582 := by decide +kernel

private theorem ok_root_7_6_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix2582 = some suffix2607 := by decide +kernel

private theorem ok_root_7_6_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_10.r suffix2069 = some suffix2607 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_0.l T3_7.r T4_6.l T5_10.r suffix2070 = some suffix2607
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2134)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_7_6_10_b21_b0
            · exact ok_root_7_6_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_7_6_10_b21_b2
            · exact ok_root_7_6_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_7_6_10_b21_b4
            · exact ok_root_7_6_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
            · exact ok_root_7_6_10_b21_b6
            · exact ok_root_7_6_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2157)
            · exact ok_root_7_6_10_b21_b8
            · exact ok_root_7_6_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
            · exact ok_root_7_6_10_b21_b10
            · exact ok_root_7_6_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_7_6_10_b21_b12
            · exact ok_root_7_6_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_7_6_10_b21_b14
            · exact ok_root_7_6_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2381)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
            · exact ok_root_7_6_10_b21_b16
            · exact ok_root_7_6_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
            · exact ok_root_7_6_10_b21_b18
            · exact ok_root_7_6_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_7_6_10_b21_b20
            · exact ok_root_7_6_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2380)
            · exact ok_root_7_6_10_b21_b22
            · exact ok_root_7_6_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_7_6_10_b21_b24
            · exact ok_root_7_6_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
            · exact ok_root_7_6_10_b21_b26
            · exact ok_root_7_6_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_7_6_10_b21_b28
            · exact ok_root_7_6_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_7_6_10_b21_b30
            · exact ok_root_7_6_10_b21_b31

private theorem ok_root_7_6_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_10.l suffix2607 = some suffix2613 := by decide +kernel

private theorem ok_root_7_6_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_10.r suffix2613 = some suffix2736 := by decide +kernel

private theorem ok_root_7_6_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_10.l suffix2736 = some suffix2737 := by decide +kernel

private theorem ok_root_7_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_10.r suffix2737 = some suffix2954 := by decide +kernel

private theorem ok_root_7_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_10.l suffix2954 = some suffix2955 := by decide +kernel

private theorem ok_root_7_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_10.r suffix2955 = some suffix3004 := by decide +kernel

private theorem ok_root_7_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_10.l suffix3004 = some suffix3011 := by decide +kernel

private theorem ok_root_7_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_10.r suffix3011 = some suffix3251 := by decide +kernel

private theorem ok_root_7_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_10.l suffix3251 = some suffix3252 := by decide +kernel

private theorem ok_root_7_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_10.r suffix3252 = some suffix3326 := by decide +kernel

private theorem ok_root_7_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_10.v) T1_8 T2_0 T3_7 T4_6 T5_10 suffix1094 = some suffix3326 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_0 T3_7 T4_6 T5_10 suffix1095 = some suffix3326
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1146)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_7_6_10_b0
            · exact ok_root_7_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1124)
            · exact ok_root_7_6_10_b2
            · exact ok_root_7_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_7_6_10_b4
            · exact ok_root_7_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_7_6_10_b6
            · exact ok_root_7_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_7_6_10_b8
            · exact ok_root_7_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
            · exact ok_root_7_6_10_b10
            · exact ok_root_7_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
            · exact ok_root_7_6_10_b12
            · exact ok_root_7_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_7_6_10_b14
            · exact ok_root_7_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_7_6_10_b16
            · exact ok_root_7_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_7_6_10_b18
            · exact ok_root_7_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_7_6_10_b20
            · exact ok_root_7_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2613)
            · exact ok_root_7_6_10_b22
            · exact ok_root_7_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_7_6_10_b24
            · exact ok_root_7_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
            · exact ok_root_7_6_10_b26
            · exact ok_root_7_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_7_6_10_b28
            · exact ok_root_7_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_7_6_10_b30
            · exact ok_root_7_6_10_b31

private theorem ok_root_7_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_11.l suffix3327 = some suffix3328 := by decide +kernel

private theorem ok_root_7_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.l T4_6.l T5_11.r suffix3328 = some suffix3328 := by decide +kernel

private theorem ok_root_7_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_11.l suffix3328 = some suffix3329 := by decide +kernel

private theorem ok_root_7_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.l T4_6.r T5_11.r suffix3329 = some suffix3329 := by decide +kernel

private theorem ok_root_7_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_11.l suffix3329 = some suffix3330 := by decide +kernel

private theorem ok_root_7_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.r T4_6.l T5_11.r suffix3330 = some suffix3330 := by decide +kernel

private theorem ok_root_7_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_11.l suffix3330 = some suffix3331 := by decide +kernel

private theorem ok_root_7_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.l T3_7.r T4_6.r T5_11.r suffix3331 = some suffix3331 := by decide +kernel

private theorem ok_root_7_6_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_11.l suffix3331 = some suffix3332 := by decide +kernel

private theorem ok_root_7_6_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.l T4_6.l T5_11.r suffix3332 = some suffix3332 := by decide +kernel

private theorem ok_root_7_6_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_11.l suffix3332 = some suffix3333 := by decide +kernel

private theorem ok_root_7_6_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.l T4_6.r T5_11.r suffix3333 = some suffix3333 := by decide +kernel

private theorem ok_root_7_6_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_11.l suffix3333 = some suffix3334 := by decide +kernel

private theorem ok_root_7_6_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.r T4_6.l T5_11.r suffix3334 = some suffix3334 := by decide +kernel

private theorem ok_root_7_6_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_11.l suffix3334 = some suffix3335 := by decide +kernel

private theorem ok_root_7_6_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.l T2_0.r T3_7.r T4_6.r T5_11.r suffix3335 = some suffix3335 := by decide +kernel

private theorem ok_root_7_6_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_11.l suffix3335 = some suffix3432 := by decide +kernel

private theorem ok_root_7_6_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.l T4_6.l T5_11.r suffix3432 = some suffix3432 := by decide +kernel

private theorem ok_root_7_6_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_11.l suffix3432 = some suffix3480 := by decide +kernel

private theorem ok_root_7_6_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.l T4_6.r T5_11.r suffix3480 = some suffix3481 := by decide +kernel

private theorem ok_root_7_6_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_11.l suffix3481 = some suffix3560 := by decide +kernel

private theorem ok_root_7_6_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.r T4_6.l T5_11.r suffix3560 = some suffix3560 := by decide +kernel

private theorem ok_root_7_6_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_11.l suffix3560 = some suffix3597 := by decide +kernel

private theorem ok_root_7_6_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.l T3_7.r T4_6.r T5_11.r suffix3597 = some suffix3598 := by decide +kernel

private theorem ok_root_7_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_11.l suffix3598 = some suffix3771 := by decide +kernel

private theorem ok_root_7_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.l T4_6.l T5_11.r suffix3771 = some suffix3772 := by decide +kernel

private theorem ok_root_7_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_11.l suffix3772 = some suffix3891 := by decide +kernel

private theorem ok_root_7_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.l T4_6.r T5_11.r suffix3891 = some suffix3892 := by decide +kernel

private theorem ok_root_7_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_11.l suffix3892 = some suffix4075 := by decide +kernel

private theorem ok_root_7_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.r T4_6.l T5_11.r suffix4075 = some suffix4076 := by decide +kernel

private theorem ok_root_7_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_11.l suffix4076 = some suffix4205 := by decide +kernel

private theorem ok_root_7_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_8.r T2_0.r T3_7.r T4_6.r T5_11.r suffix4205 = some suffix4207 := by decide +kernel

private theorem ok_root_7_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_11.v) T1_8 T2_0 T3_7 T4_6 T5_11 suffix3326 = some suffix4207 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_0 T3_7 T4_6 T5_11 suffix3327 = some suffix4207
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
            · exact ok_root_7_6_11_b0
            · exact ok_root_7_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3329)
            · exact ok_root_7_6_11_b2
            · exact ok_root_7_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3330)
            · exact ok_root_7_6_11_b4
            · exact ok_root_7_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
            · exact ok_root_7_6_11_b6
            · exact ok_root_7_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3332)
            · exact ok_root_7_6_11_b8
            · exact ok_root_7_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3333)
            · exact ok_root_7_6_11_b10
            · exact ok_root_7_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
            · exact ok_root_7_6_11_b12
            · exact ok_root_7_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
            · exact ok_root_7_6_11_b14
            · exact ok_root_7_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_7_6_11_b16
            · exact ok_root_7_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_7_6_11_b18
            · exact ok_root_7_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_7_6_11_b20
            · exact ok_root_7_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
            · exact ok_root_7_6_11_b22
            · exact ok_root_7_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
            · exact ok_root_7_6_11_b24
            · exact ok_root_7_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_7_6_11_b26
            · exact ok_root_7_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4075)
            · exact ok_root_7_6_11_b28
            · exact ok_root_7_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
            · exact ok_root_7_6_11_b30
            · exact ok_root_7_6_11_b31

private theorem ok_root_7_6 : run_root_7 T4_6 suffix1085 = some suffix4207 := by
  have h12 : allH [] run_root_7_6 suffix4207 = some suffix4207 := rfl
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

private theorem ok_root_7_7 : run_root_7 T4_7 suffix4207 = some suffix4228 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix4228 = some suffix4231 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix4231 = some suffix4234 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix4234 = some suffix4237 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix4237 = some suffix4238 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix353 = some suffix4238 := by
  have h12 : allH [] run_root_7 suffix4238 = some suffix4238 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix4238 = some suffix4277 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4277 = some suffix4303 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_0.v).add T3_10.v).add v.v) T1_8 T2_0 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix4303 = some suffix4303 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix4303 = some suffix4303 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix4303 = some suffix4303 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix4303 = some suffix4303 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix4303 = some suffix4304 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix4304 = some suffix4412 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix4412 = some suffix4615 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix4615 = some suffix4618 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix4618 = some suffix4618 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix4618 = some suffix4618 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix4618 = some suffix4618 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix4618 = some suffix4618 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4303 = some suffix4618 := by
  have h12 : allH [] run_root_10 suffix4618 = some suffix4618 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private theorem ok_root_11 : run_root T3_11 suffix4618 = some suffix4644 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_0.v) T1_8 T2_0 L3 L4 L5 suffix0 = some suffix4644 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_0 L3 L4 L5 hs_8_0 = true := by
  rw [Replay08_00.original]
  exact Replay08_00.checked
#print axioms sub2_8_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
