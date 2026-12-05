import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_11.v).add v.v) T1_3 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_11.v).add T3_1.v).add v.v) T1_3 T2_11 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix26 = some suffix29 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix29 = some suffix232 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix232 = some suffix340 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix340 = some suffix341 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix26 = some suffix341 := by
  have h12 : allH [] run_root_1 suffix341 = some suffix341 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix341 = some suffix367 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix367 = some suffix406 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add v.v) T1_3 T2_11 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix407 = some suffix410 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix410 = some suffix413 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix413 = some suffix416 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix416 = some suffix437 := by decide +kernel

private noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_5.v).add v.v) T1_3 T2_11 T3_4 T4_5 v

private theorem ok_root_4_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_0.l suffix438 = some suffix440 := by decide +kernel

private theorem ok_root_4_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_0.r suffix440 = some suffix569 := by decide +kernel

private theorem ok_root_4_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_0.l suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_4_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_0.r suffix570 = some suffix753 := by decide +kernel

private theorem ok_root_4_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_0.l suffix753 = some suffix754 := by decide +kernel

private theorem ok_root_4_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_0.r suffix754 = some suffix873 := by decide +kernel

private theorem ok_root_4_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_0.l suffix873 = some suffix874 := by decide +kernel

private theorem ok_root_4_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_0.r suffix874 = some suffix1047 := by decide +kernel

private theorem ok_root_4_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_0.l suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_4_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_0.r suffix1048 = some suffix1085 := by decide +kernel

private theorem ok_root_4_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_0.l suffix1085 = some suffix1085 := by decide +kernel

private theorem ok_root_4_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_0.r suffix1085 = some suffix1164 := by decide +kernel

private theorem ok_root_4_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_0.l suffix1164 = some suffix1165 := by decide +kernel

private theorem ok_root_4_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_0.r suffix1165 = some suffix1213 := by decide +kernel

private theorem ok_root_4_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_0.l suffix1213 = some suffix1213 := by decide +kernel

private theorem ok_root_4_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_0.r suffix1213 = some suffix1310 := by decide +kernel

private theorem ok_root_4_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_0.l suffix1310 = some suffix1310 := by decide +kernel

private theorem ok_root_4_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_0.r suffix1310 = some suffix1311 := by decide +kernel

private theorem ok_root_4_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_0.l suffix1311 = some suffix1311 := by decide +kernel

private theorem ok_root_4_5_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_0.r suffix1311 = some suffix1312 := by decide +kernel

private theorem ok_root_4_5_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_0.l suffix1312 = some suffix1312 := by decide +kernel

private theorem ok_root_4_5_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_0.r suffix1312 = some suffix1313 := by decide +kernel

private theorem ok_root_4_5_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_0.l suffix1313 = some suffix1313 := by decide +kernel

private theorem ok_root_4_5_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_0.r suffix1313 = some suffix1314 := by decide +kernel

private theorem ok_root_4_5_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_0.l suffix1314 = some suffix1314 := by decide +kernel

private theorem ok_root_4_5_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_0.r suffix1314 = some suffix1315 := by decide +kernel

private theorem ok_root_4_5_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_0.l suffix1315 = some suffix1315 := by decide +kernel

private theorem ok_root_4_5_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_0.r suffix1315 = some suffix1316 := by decide +kernel

private theorem ok_root_4_5_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_0.l suffix1316 = some suffix1316 := by decide +kernel

private theorem ok_root_4_5_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_0.r suffix1316 = some suffix1317 := by decide +kernel

private theorem ok_root_4_5_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_0.l suffix1317 = some suffix1317 := by decide +kernel

private theorem ok_root_4_5_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_0.r suffix1317 = some suffix1318 := by decide +kernel

private theorem ok_root_4_5_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_0.v) T1_3 T2_11 T3_4 T4_5 T5_0 suffix437 = some suffix1318 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_11 T3_4 T4_5 T5_0 suffix438 = some suffix1318
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_4_5_0_b0
            · exact ok_root_4_5_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_4_5_0_b2
            · exact ok_root_4_5_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
            · exact ok_root_4_5_0_b4
            · exact ok_root_4_5_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_4_5_0_b6
            · exact ok_root_4_5_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_4_5_0_b8
            · exact ok_root_4_5_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_4_5_0_b10
            · exact ok_root_4_5_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_4_5_0_b12
            · exact ok_root_4_5_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
            · exact ok_root_4_5_0_b14
            · exact ok_root_4_5_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
            · exact ok_root_4_5_0_b16
            · exact ok_root_4_5_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_4_5_0_b18
            · exact ok_root_4_5_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_4_5_0_b20
            · exact ok_root_4_5_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_4_5_0_b22
            · exact ok_root_4_5_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
            · exact ok_root_4_5_0_b24
            · exact ok_root_4_5_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
            · exact ok_root_4_5_0_b26
            · exact ok_root_4_5_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
            · exact ok_root_4_5_0_b28
            · exact ok_root_4_5_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
            · exact ok_root_4_5_0_b30
            · exact ok_root_4_5_0_b31

private theorem ok_root_4_5_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_1.l suffix1319 = some suffix1393 := by decide +kernel

private theorem ok_root_4_5_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_1.r suffix1393 = some suffix1394 := by decide +kernel

private theorem ok_root_4_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_1.l suffix1394 = some suffix1634 := by decide +kernel

private theorem ok_root_4_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_1.r suffix1634 = some suffix1641 := by decide +kernel

private theorem ok_root_4_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_1.l suffix1641 = some suffix1690 := by decide +kernel

private theorem ok_root_4_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_1.r suffix1690 = some suffix1691 := by decide +kernel

private theorem ok_root_4_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_1.l suffix1691 = some suffix1908 := by decide +kernel

private theorem ok_root_4_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_1.r suffix1908 = some suffix1909 := by decide +kernel

private theorem ok_root_4_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_1.l suffix1909 = some suffix2032 := by decide +kernel

private theorem ok_root_4_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_1.r suffix2032 = some suffix2038 := by decide +kernel

private theorem ok_root_4_5_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix2039 = some suffix2064 := by decide +kernel

private theorem ok_root_4_5_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix2064 = some suffix2087 := by decide +kernel

private theorem ok_root_4_5_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix2087 = some suffix2109 := by decide +kernel

private theorem ok_root_4_5_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix2109 = some suffix2133 := by decide +kernel

private theorem ok_root_4_5_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix2133 = some suffix2166 := by decide +kernel

private theorem ok_root_4_5_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix2166 = some suffix2199 := by decide +kernel

private theorem ok_root_4_5_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix2199 = some suffix2232 := by decide +kernel

private theorem ok_root_4_5_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix2232 = some suffix2265 := by decide +kernel

private theorem ok_root_4_5_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix2265 = some suffix2266 := by decide +kernel

private theorem ok_root_4_5_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix2266 = some suffix2277 := by decide +kernel

private theorem ok_root_4_5_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix2277 = some suffix2278 := by decide +kernel

private theorem ok_root_4_5_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix2278 = some suffix2297 := by decide +kernel

private theorem ok_root_4_5_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix2297 = some suffix2328 := by decide +kernel

private theorem ok_root_4_5_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix2328 = some suffix2361 := by decide +kernel

private theorem ok_root_4_5_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix2361 = some suffix2386 := by decide +kernel

private theorem ok_root_4_5_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix2386 = some suffix2419 := by decide +kernel

private theorem ok_root_4_5_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix2419 = some suffix2420 := by decide +kernel

private theorem ok_root_4_5_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix2420 = some suffix2421 := by decide +kernel

private theorem ok_root_4_5_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix2421 = some suffix2422 := by decide +kernel

private theorem ok_root_4_5_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix2422 = some suffix2423 := by decide +kernel

private theorem ok_root_4_5_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix2423 = some suffix2447 := by decide +kernel

private theorem ok_root_4_5_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix2447 = some suffix2471 := by decide +kernel

private theorem ok_root_4_5_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix2471 = some suffix2489 := by decide +kernel

private theorem ok_root_4_5_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix2489 = some suffix2512 := by decide +kernel

private theorem ok_root_4_5_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix2512 = some suffix2513 := by decide +kernel

private theorem ok_root_4_5_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix2513 = some suffix2514 := by decide +kernel

private theorem ok_root_4_5_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix2514 = some suffix2514 := by decide +kernel

private theorem ok_root_4_5_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix2514 = some suffix2515 := by decide +kernel

private theorem ok_root_4_5_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix2515 = some suffix2526 := by decide +kernel

private theorem ok_root_4_5_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix2526 = some suffix2547 := by decide +kernel

private theorem ok_root_4_5_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix2547 = some suffix2554 := by decide +kernel

private theorem ok_root_4_5_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix2554 = some suffix2576 := by decide +kernel

private theorem ok_root_4_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_1.l suffix2038 = some suffix2576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_11.r T3_4.l T4_5.r T5_1.l suffix2039 = some suffix2576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
            · exact ok_root_4_5_1_b10_b0
            · exact ok_root_4_5_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_4_5_1_b10_b2
            · exact ok_root_4_5_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2166)
            · exact ok_root_4_5_1_b10_b4
            · exact ok_root_4_5_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_4_5_1_b10_b6
            · exact ok_root_4_5_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
            · exact ok_root_4_5_1_b10_b8
            · exact ok_root_4_5_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_4_5_1_b10_b10
            · exact ok_root_4_5_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_4_5_1_b10_b12
            · exact ok_root_4_5_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2386)
            · exact ok_root_4_5_1_b10_b14
            · exact ok_root_4_5_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2420)
            · exact ok_root_4_5_1_b10_b16
            · exact ok_root_4_5_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2422)
            · exact ok_root_4_5_1_b10_b18
            · exact ok_root_4_5_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
            · exact ok_root_4_5_1_b10_b20
            · exact ok_root_4_5_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
            · exact ok_root_4_5_1_b10_b22
            · exact ok_root_4_5_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
            · exact ok_root_4_5_1_b10_b24
            · exact ok_root_4_5_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
            · exact ok_root_4_5_1_b10_b26
            · exact ok_root_4_5_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2526)
            · exact ok_root_4_5_1_b10_b28
            · exact ok_root_4_5_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
            · exact ok_root_4_5_1_b10_b30
            · exact ok_root_4_5_1_b10_b31

private theorem ok_root_4_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_1.r suffix2576 = some suffix2711 := by decide +kernel

private theorem ok_root_4_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_1.l suffix2711 = some suffix2842 := by decide +kernel

private theorem ok_root_4_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_1.r suffix2842 = some suffix2851 := by decide +kernel

private theorem ok_root_4_5_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l suffix2852 = some suffix2885 := by decide +kernel

private theorem ok_root_4_5_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r suffix2885 = some suffix2918 := by decide +kernel

private theorem ok_root_4_5_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l suffix2918 = some suffix2951 := by decide +kernel

private theorem ok_root_4_5_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r suffix2951 = some suffix2984 := by decide +kernel

private theorem ok_root_4_5_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l suffix2984 = some suffix2985 := by decide +kernel

private theorem ok_root_4_5_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r suffix2985 = some suffix2986 := by decide +kernel

private theorem ok_root_4_5_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l suffix2986 = some suffix2987 := by decide +kernel

private theorem ok_root_4_5_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r suffix2987 = some suffix2988 := by decide +kernel

private theorem ok_root_4_5_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l suffix2988 = some suffix3021 := by decide +kernel

private theorem ok_root_4_5_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r suffix3021 = some suffix3054 := by decide +kernel

private theorem ok_root_4_5_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l suffix3054 = some suffix3087 := by decide +kernel

private theorem ok_root_4_5_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r suffix3087 = some suffix3120 := by decide +kernel

private theorem ok_root_4_5_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l suffix3120 = some suffix3121 := by decide +kernel

private theorem ok_root_4_5_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r suffix3121 = some suffix3122 := by decide +kernel

private theorem ok_root_4_5_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l suffix3122 = some suffix3123 := by decide +kernel

private theorem ok_root_4_5_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r suffix3123 = some suffix3124 := by decide +kernel

private theorem ok_root_4_5_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l suffix3124 = some suffix3157 := by decide +kernel

private theorem ok_root_4_5_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r suffix3157 = some suffix3189 := by decide +kernel

private theorem ok_root_4_5_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l suffix3189 = some suffix3221 := by decide +kernel

private theorem ok_root_4_5_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r suffix3221 = some suffix3254 := by decide +kernel

private theorem ok_root_4_5_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l suffix3254 = some suffix3255 := by decide +kernel

private theorem ok_root_4_5_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r suffix3255 = some suffix3256 := by decide +kernel

private theorem ok_root_4_5_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l suffix3256 = some suffix3257 := by decide +kernel

private theorem ok_root_4_5_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r suffix3257 = some suffix3258 := by decide +kernel

private theorem ok_root_4_5_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l suffix3258 = some suffix3282 := by decide +kernel

private theorem ok_root_4_5_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r suffix3282 = some suffix3315 := by decide +kernel

private theorem ok_root_4_5_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l suffix3315 = some suffix3341 := by decide +kernel

private theorem ok_root_4_5_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r suffix3341 = some suffix3374 := by decide +kernel

private theorem ok_root_4_5_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l suffix3374 = some suffix3375 := by decide +kernel

private theorem ok_root_4_5_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r suffix3375 = some suffix3376 := by decide +kernel

private theorem ok_root_4_5_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l suffix3376 = some suffix3377 := by decide +kernel

private theorem ok_root_4_5_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r suffix3377 = some suffix3378 := by decide +kernel

private theorem ok_root_4_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_1.l suffix2851 = some suffix3378 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_11.r T3_4.r T4_5.r T5_1.l suffix2852 = some suffix3378
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
            · exact ok_root_4_5_1_b14_b0
            · exact ok_root_4_5_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_4_5_1_b14_b2
            · exact ok_root_4_5_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
            · exact ok_root_4_5_1_b14_b4
            · exact ok_root_4_5_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_4_5_1_b14_b6
            · exact ok_root_4_5_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
            · exact ok_root_4_5_1_b14_b8
            · exact ok_root_4_5_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_4_5_1_b14_b10
            · exact ok_root_4_5_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_4_5_1_b14_b12
            · exact ok_root_4_5_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3123)
            · exact ok_root_4_5_1_b14_b14
            · exact ok_root_4_5_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_4_5_1_b14_b16
            · exact ok_root_4_5_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
            · exact ok_root_4_5_1_b14_b18
            · exact ok_root_4_5_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_4_5_1_b14_b20
            · exact ok_root_4_5_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3257)
            · exact ok_root_4_5_1_b14_b22
            · exact ok_root_4_5_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
            · exact ok_root_4_5_1_b14_b24
            · exact ok_root_4_5_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
            · exact ok_root_4_5_1_b14_b26
            · exact ok_root_4_5_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
            · exact ok_root_4_5_1_b14_b28
            · exact ok_root_4_5_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
            · exact ok_root_4_5_1_b14_b30
            · exact ok_root_4_5_1_b14_b31

private theorem ok_root_4_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_1.r suffix3378 = some suffix3499 := by decide +kernel

private theorem ok_root_4_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_1.l suffix3499 = some suffix3500 := by decide +kernel

private theorem ok_root_4_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_1.r suffix3500 = some suffix3500 := by decide +kernel

private theorem ok_root_4_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_1.l suffix3500 = some suffix3501 := by decide +kernel

private theorem ok_root_4_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_1.r suffix3501 = some suffix3501 := by decide +kernel

private theorem ok_root_4_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_1.l suffix3501 = some suffix3502 := by decide +kernel

private theorem ok_root_4_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_1.r suffix3502 = some suffix3502 := by decide +kernel

private theorem ok_root_4_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_1.l suffix3502 = some suffix3503 := by decide +kernel

private theorem ok_root_4_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_1.r suffix3503 = some suffix3504 := by decide +kernel

private theorem ok_root_4_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_1.l suffix3504 = some suffix3505 := by decide +kernel

private theorem ok_root_4_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_1.r suffix3505 = some suffix3506 := by decide +kernel

private theorem ok_root_4_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_1.l suffix3506 = some suffix3513 := by decide +kernel

private theorem ok_root_4_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_1.r suffix3513 = some suffix3514 := by decide +kernel

private theorem ok_root_4_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_1.l suffix3514 = some suffix3521 := by decide +kernel

private theorem ok_root_4_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_1.r suffix3521 = some suffix3522 := by decide +kernel

private theorem ok_root_4_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_1.l suffix3522 = some suffix3539 := by decide +kernel

private theorem ok_root_4_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_1.r suffix3539 = some suffix3550 := by decide +kernel

private theorem ok_root_4_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_1.v) T1_3 T2_11 T3_4 T4_5 T5_1 suffix1318 = some suffix3550 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_11 T3_4 T4_5 T5_1 suffix1319 = some suffix3550
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_4_5_1_b0
            · exact ok_root_4_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1634)
            · exact ok_root_4_5_1_b2
            · exact ok_root_4_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
            · exact ok_root_4_5_1_b4
            · exact ok_root_4_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_4_5_1_b6
            · exact ok_root_4_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
            · exact ok_root_4_5_1_b8
            · exact ok_root_4_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_4_5_1_b10
            · exact ok_root_4_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_4_5_1_b12
            · exact ok_root_4_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_4_5_1_b14
            · exact ok_root_4_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
            · exact ok_root_4_5_1_b16
            · exact ok_root_4_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3501)
            · exact ok_root_4_5_1_b18
            · exact ok_root_4_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
            · exact ok_root_4_5_1_b20
            · exact ok_root_4_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_4_5_1_b22
            · exact ok_root_4_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_4_5_1_b24
            · exact ok_root_4_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
            · exact ok_root_4_5_1_b26
            · exact ok_root_4_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
            · exact ok_root_4_5_1_b28
            · exact ok_root_4_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
            · exact ok_root_4_5_1_b30
            · exact ok_root_4_5_1_b31

private theorem ok_root_4_5_2 : run_root_4_5 T5_2 suffix3550 = some suffix3556 := by decide +kernel

private theorem ok_root_4_5_3 : run_root_4_5 T5_3 suffix3556 = some suffix3557 := by decide +kernel

private theorem ok_root_4_5_4 : run_root_4_5 T5_4 suffix3557 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_5 : run_root_4_5 T5_5 suffix3558 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_6 : run_root_4_5 T5_6 suffix3558 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_7 : run_root_4_5 T5_7 suffix3558 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_8 : run_root_4_5 T5_8 suffix3558 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_9 : run_root_4_5 T5_9 suffix3558 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_10 : run_root_4_5 T5_10 suffix3558 = some suffix3558 := by decide +kernel

private theorem ok_root_4_5_11 : run_root_4_5 T5_11 suffix3558 = some suffix3559 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix437 = some suffix3559 := by
  have h12 : allH [] run_root_4_5 suffix3559 = some suffix3559 := rfl
  have h11 := prepend (f := run_root_4_5) ok_root_4_5_11 h12
  have h10 := prepend (f := run_root_4_5) ok_root_4_5_10 h11
  have h9 := prepend (f := run_root_4_5) ok_root_4_5_9 h10
  have h8 := prepend (f := run_root_4_5) ok_root_4_5_8 h9
  have h7 := prepend (f := run_root_4_5) ok_root_4_5_7 h8
  have h6 := prepend (f := run_root_4_5) ok_root_4_5_6 h7
  have h5 := prepend (f := run_root_4_5) ok_root_4_5_5 h6
  have h4 := prepend (f := run_root_4_5) ok_root_4_5_4 h5
  have h3 := prepend (f := run_root_4_5) ok_root_4_5_3 h4
  have h2 := prepend (f := run_root_4_5) ok_root_4_5_2 h3
  have h1 := prepend (f := run_root_4_5) ok_root_4_5_1 h2
  have h0 := prepend (f := run_root_4_5) ok_root_4_5_0 h1
  exact h0

private noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_6.v).add v.v) T1_3 T2_11 T3_4 T4_6 v

private theorem ok_root_4_6_0 : run_root_4_6 T5_0 suffix3559 = some suffix3625 := by decide +kernel

private theorem ok_root_4_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_6.l T5_1.l suffix3626 = some suffix3663 := by decide +kernel

private theorem ok_root_4_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_6.l T5_1.r suffix3663 = some suffix3665 := by decide +kernel

private theorem ok_root_4_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_6.r T5_1.l suffix3665 = some suffix3665 := by decide +kernel

private theorem ok_root_4_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_6.r T5_1.r suffix3665 = some suffix3665 := by decide +kernel

private theorem ok_root_4_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_6.l T5_1.l suffix3665 = some suffix3725 := by decide +kernel

private theorem ok_root_4_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_6.l T5_1.r suffix3725 = some suffix3728 := by decide +kernel

private theorem ok_root_4_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_6.r T5_1.l suffix3728 = some suffix3729 := by decide +kernel

private theorem ok_root_4_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_6.r T5_1.r suffix3729 = some suffix3729 := by decide +kernel

private theorem ok_root_4_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_6.l T5_1.l suffix3729 = some suffix3856 := by decide +kernel

private theorem ok_root_4_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_6.l T5_1.r suffix3856 = some suffix3909 := by decide +kernel

private theorem ok_root_4_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_6.r T5_1.l suffix3909 = some suffix3910 := by decide +kernel

private theorem ok_root_4_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_6.r T5_1.r suffix3910 = some suffix3911 := by decide +kernel

private theorem ok_root_4_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_6.l T5_1.l suffix3911 = some suffix4152 := by decide +kernel

private theorem ok_root_4_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_6.l T5_1.r suffix4152 = some suffix4260 := by decide +kernel

private theorem ok_root_4_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.r T4_6.r T5_1.l suffix4260 = some suffix4261 := by decide +kernel

private theorem ok_root_4_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.r T4_6.r T5_1.r suffix4261 = some suffix4264 := by decide +kernel

private theorem ok_root_4_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_6.l T5_1.l suffix4264 = some suffix4264 := by decide +kernel

private theorem ok_root_4_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_6.l T5_1.r suffix4264 = some suffix4264 := by decide +kernel

private theorem ok_root_4_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.l T4_6.r T5_1.l suffix4264 = some suffix4264 := by decide +kernel

private theorem ok_root_4_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.l T4_6.r T5_1.r suffix4264 = some suffix4264 := by decide +kernel

private theorem ok_root_4_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_6.l T5_1.l suffix4264 = some suffix4265 := by decide +kernel

private theorem ok_root_4_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_6.l T5_1.r suffix4265 = some suffix4265 := by decide +kernel

private theorem ok_root_4_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.l T3_4.r T4_6.r T5_1.l suffix4265 = some suffix4265 := by decide +kernel

private theorem ok_root_4_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.l T3_4.r T4_6.r T5_1.r suffix4265 = some suffix4265 := by decide +kernel

private theorem ok_root_4_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_6.l T5_1.l suffix4265 = some suffix4267 := by decide +kernel

private theorem ok_root_4_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_6.l T5_1.r suffix4267 = some suffix4268 := by decide +kernel

private theorem ok_root_4_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.l T4_6.r T5_1.l suffix4268 = some suffix4268 := by decide +kernel

private theorem ok_root_4_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.l T4_6.r T5_1.r suffix4268 = some suffix4268 := by decide +kernel

private theorem ok_root_4_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_6.l T5_1.l suffix4268 = some suffix4276 := by decide +kernel

private theorem ok_root_4_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_6.l T5_1.r suffix4276 = some suffix4284 := by decide +kernel

private theorem ok_root_4_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_3.r T2_11.r T3_4.r T4_6.r T5_1.l suffix4284 = some suffix4284 := by decide +kernel

private theorem ok_root_4_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_3.r T2_11.r T3_4.r T4_6.r T5_1.r suffix4284 = some suffix4285 := by decide +kernel

private theorem ok_root_4_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_6.v).add T5_1.v) T1_3 T2_11 T3_4 T4_6 T5_1 suffix3625 = some suffix4285 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_11 T3_4 T4_6 T5_1 suffix3626 = some suffix4285
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
            · exact ok_root_4_6_1_b0
            · exact ok_root_4_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3665)
            · exact ok_root_4_6_1_b2
            · exact ok_root_4_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_4_6_1_b4
            · exact ok_root_4_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_4_6_1_b6
            · exact ok_root_4_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_4_6_1_b8
            · exact ok_root_4_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3910)
            · exact ok_root_4_6_1_b10
            · exact ok_root_4_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
            · exact ok_root_4_6_1_b12
            · exact ok_root_4_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_4_6_1_b14
            · exact ok_root_4_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_4_6_1_b16
            · exact ok_root_4_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_4_6_1_b18
            · exact ok_root_4_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_4_6_1_b20
            · exact ok_root_4_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_4_6_1_b22
            · exact ok_root_4_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4267)
            · exact ok_root_4_6_1_b24
            · exact ok_root_4_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_4_6_1_b26
            · exact ok_root_4_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_4_6_1_b28
            · exact ok_root_4_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
            · exact ok_root_4_6_1_b30
            · exact ok_root_4_6_1_b31

private theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix4285 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_8 : run_root_4_6 T5_8 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix4289 = some suffix4289 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix3559 = some suffix4289 := by
  have h12 : allH [] run_root_4_6 suffix4289 = some suffix4289 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

private theorem ok_root_4_7 : run_root_4 T4_7 suffix4289 = some suffix4290 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix4290 = some suffix4290 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix4290 = some suffix4290 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix4290 = some suffix4290 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix4290 = some suffix4291 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix406 = some suffix4291 := by
  have h12 : allH [] run_root_4 suffix4291 = some suffix4291 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix4291 = some suffix4340 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix4340 = some suffix4347 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix4347 = some suffix4366 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix4366 = some suffix4429 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4429 = some suffix4581 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4581 = some suffix4629 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4629 = some suffix4644 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_11.v) T1_3 T2_11 L3 L4 L5 suffix0 = some suffix4644 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_11 L3 L4 L5 hs_3_11 = true := by
  rw [Replay03_11.original]
  exact Replay03_11.checked
#print axioms sub2_3_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
