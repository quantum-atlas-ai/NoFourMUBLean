import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_7.v).add v.v) T1_7 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_7.v).add T3_1.v).add v.v) T1_7 T2_7 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix26 = some suffix26 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix26 = some suffix29 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix29 = some suffix235 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix235 = some suffix343 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix343 = some suffix344 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix26 = some suffix344 := by
  have h12 : allH [] run_root_1 suffix344 = some suffix344 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix344 = some suffix370 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix370 = some suffix409 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add v.v) T1_7 T2_7 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix409 = some suffix409 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix409 = some suffix409 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix409 = some suffix409 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix409 = some suffix410 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix410 = some suffix411 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix411 = some suffix414 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix414 = some suffix417 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix417 = some suffix420 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix420 = some suffix441 := by decide +kernel

private noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_9.v).add v.v) T1_7 T2_7 T3_4 T4_9 v

private theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix441 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix442 = some suffix442 := by decide +kernel

private theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix442 = some suffix443 := by decide +kernel

private theorem ok_root_4_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_8.l suffix444 = some suffix446 := by decide +kernel

private theorem ok_root_4_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_8.r suffix446 = some suffix538 := by decide +kernel

private theorem ok_root_4_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_8.l suffix538 = some suffix539 := by decide +kernel

private theorem ok_root_4_9_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_8.r suffix539 = some suffix713 := by decide +kernel

private theorem ok_root_4_9_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_8.l suffix713 = some suffix714 := by decide +kernel

private theorem ok_root_4_9_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_8.r suffix714 = some suffix793 := by decide +kernel

private theorem ok_root_4_9_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_8.l suffix793 = some suffix794 := by decide +kernel

private theorem ok_root_4_9_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_8.r suffix794 = some suffix954 := by decide +kernel

private theorem ok_root_4_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_8.l suffix954 = some suffix955 := by decide +kernel

private theorem ok_root_4_9_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_8.r suffix955 = some suffix992 := by decide +kernel

private theorem ok_root_4_9_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_8.l suffix992 = some suffix992 := by decide +kernel

private theorem ok_root_4_9_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_8.r suffix992 = some suffix1063 := by decide +kernel

private theorem ok_root_4_9_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_8.l suffix1063 = some suffix1064 := by decide +kernel

private theorem ok_root_4_9_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_8.r suffix1064 = some suffix1107 := by decide +kernel

private theorem ok_root_4_9_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_8.l suffix1107 = some suffix1107 := by decide +kernel

private theorem ok_root_4_9_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_8.r suffix1107 = some suffix1192 := by decide +kernel

private theorem ok_root_4_9_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_8.l suffix1192 = some suffix1192 := by decide +kernel

private theorem ok_root_4_9_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_8.r suffix1192 = some suffix1193 := by decide +kernel

private theorem ok_root_4_9_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_8.l suffix1193 = some suffix1193 := by decide +kernel

private theorem ok_root_4_9_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_8.r suffix1193 = some suffix1194 := by decide +kernel

private theorem ok_root_4_9_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_8.l suffix1194 = some suffix1194 := by decide +kernel

private theorem ok_root_4_9_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_8.r suffix1194 = some suffix1195 := by decide +kernel

private theorem ok_root_4_9_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_8.l suffix1195 = some suffix1195 := by decide +kernel

private theorem ok_root_4_9_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_8.r suffix1195 = some suffix1196 := by decide +kernel

private theorem ok_root_4_9_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_8.l suffix1196 = some suffix1196 := by decide +kernel

private theorem ok_root_4_9_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_8.r suffix1196 = some suffix1197 := by decide +kernel

private theorem ok_root_4_9_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_8.l suffix1197 = some suffix1197 := by decide +kernel

private theorem ok_root_4_9_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_8.r suffix1197 = some suffix1198 := by decide +kernel

private theorem ok_root_4_9_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_8.l suffix1198 = some suffix1198 := by decide +kernel

private theorem ok_root_4_9_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_8.r suffix1198 = some suffix1199 := by decide +kernel

private theorem ok_root_4_9_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_8.l suffix1199 = some suffix1199 := by decide +kernel

private theorem ok_root_4_9_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_8.r suffix1199 = some suffix1200 := by decide +kernel

private theorem ok_root_4_9_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_8.v) T1_7 T2_7 T3_4 T4_9 T5_8 suffix443 = some suffix1200 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_7 T3_4 T4_9 T5_8 suffix444 = some suffix1200
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_4_9_8_b0
            · exact ok_root_4_9_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix539)
            · exact ok_root_4_9_8_b2
            · exact ok_root_4_9_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
            · exact ok_root_4_9_8_b4
            · exact ok_root_4_9_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_4_9_8_b6
            · exact ok_root_4_9_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_4_9_8_b8
            · exact ok_root_4_9_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
            · exact ok_root_4_9_8_b10
            · exact ok_root_4_9_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
            · exact ok_root_4_9_8_b12
            · exact ok_root_4_9_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_4_9_8_b14
            · exact ok_root_4_9_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
            · exact ok_root_4_9_8_b16
            · exact ok_root_4_9_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_4_9_8_b18
            · exact ok_root_4_9_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_4_9_8_b20
            · exact ok_root_4_9_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
            · exact ok_root_4_9_8_b22
            · exact ok_root_4_9_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_4_9_8_b24
            · exact ok_root_4_9_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
            · exact ok_root_4_9_8_b26
            · exact ok_root_4_9_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
            · exact ok_root_4_9_8_b28
            · exact ok_root_4_9_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
            · exact ok_root_4_9_8_b30
            · exact ok_root_4_9_8_b31

private theorem ok_root_4_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_9.l suffix1201 = some suffix1247 := by decide +kernel

private theorem ok_root_4_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_9.r suffix1247 = some suffix1248 := by decide +kernel

private theorem ok_root_4_9_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_9.l suffix1248 = some suffix1488 := by decide +kernel

private theorem ok_root_4_9_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_9.r suffix1488 = some suffix1495 := by decide +kernel

private theorem ok_root_4_9_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_9.l suffix1495 = some suffix1544 := by decide +kernel

private theorem ok_root_4_9_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_9.r suffix1544 = some suffix1545 := by decide +kernel

private theorem ok_root_4_9_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_9.l suffix1545 = some suffix1720 := by decide +kernel

private theorem ok_root_4_9_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_9.r suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_4_9_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_9.l suffix1721 = some suffix1807 := by decide +kernel

private theorem ok_root_4_9_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_9.r suffix1807 = some suffix1813 := by decide +kernel

private theorem ok_root_4_9_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix1814 = some suffix1839 := by decide +kernel

private theorem ok_root_4_9_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix1839 = some suffix1862 := by decide +kernel

private theorem ok_root_4_9_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix1862 = some suffix1884 := by decide +kernel

private theorem ok_root_4_9_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix1884 = some suffix1908 := by decide +kernel

private theorem ok_root_4_9_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix1908 = some suffix1941 := by decide +kernel

private theorem ok_root_4_9_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix1941 = some suffix1974 := by decide +kernel

private theorem ok_root_4_9_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix1974 = some suffix2007 := by decide +kernel

private theorem ok_root_4_9_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix2007 = some suffix2040 := by decide +kernel

private theorem ok_root_4_9_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix2040 = some suffix2041 := by decide +kernel

private theorem ok_root_4_9_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix2041 = some suffix2052 := by decide +kernel

private theorem ok_root_4_9_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix2052 = some suffix2053 := by decide +kernel

private theorem ok_root_4_9_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix2053 = some suffix2072 := by decide +kernel

private theorem ok_root_4_9_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix2072 = some suffix2103 := by decide +kernel

private theorem ok_root_4_9_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix2103 = some suffix2136 := by decide +kernel

private theorem ok_root_4_9_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix2136 = some suffix2161 := by decide +kernel

private theorem ok_root_4_9_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix2161 = some suffix2194 := by decide +kernel

private theorem ok_root_4_9_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix2194 = some suffix2195 := by decide +kernel

private theorem ok_root_4_9_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix2195 = some suffix2196 := by decide +kernel

private theorem ok_root_4_9_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix2196 = some suffix2197 := by decide +kernel

private theorem ok_root_4_9_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix2197 = some suffix2198 := by decide +kernel

private theorem ok_root_4_9_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix2198 = some suffix2199 := by decide +kernel

private theorem ok_root_4_9_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix2199 = some suffix2200 := by decide +kernel

private theorem ok_root_4_9_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix2200 = some suffix2218 := by decide +kernel

private theorem ok_root_4_9_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix2218 = some suffix2241 := by decide +kernel

private theorem ok_root_4_9_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix2241 = some suffix2242 := by decide +kernel

private theorem ok_root_4_9_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix2242 = some suffix2243 := by decide +kernel

private theorem ok_root_4_9_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix2243 = some suffix2243 := by decide +kernel

private theorem ok_root_4_9_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix2243 = some suffix2244 := by decide +kernel

private theorem ok_root_4_9_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix2244 = some suffix2245 := by decide +kernel

private theorem ok_root_4_9_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_4_9_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix2246 = some suffix2247 := by decide +kernel

private theorem ok_root_4_9_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix2247 = some suffix2248 := by decide +kernel

private theorem ok_root_4_9_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_9.l suffix1813 = some suffix2248 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_7.r T3_4.l T4_9.r T5_9.l suffix1814 = some suffix2248
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2040)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
            · exact ok_root_4_9_9_b10_b0
            · exact ok_root_4_9_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_4_9_9_b10_b2
            · exact ok_root_4_9_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_4_9_9_b10_b4
            · exact ok_root_4_9_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2007)
            · exact ok_root_4_9_9_b10_b6
            · exact ok_root_4_9_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
            · exact ok_root_4_9_9_b10_b8
            · exact ok_root_4_9_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2053)
            · exact ok_root_4_9_9_b10_b10
            · exact ok_root_4_9_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_4_9_9_b10_b12
            · exact ok_root_4_9_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
            · exact ok_root_4_9_9_b10_b14
            · exact ok_root_4_9_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2195)
            · exact ok_root_4_9_9_b10_b16
            · exact ok_root_4_9_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2197)
            · exact ok_root_4_9_9_b10_b18
            · exact ok_root_4_9_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
            · exact ok_root_4_9_9_b10_b20
            · exact ok_root_4_9_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
            · exact ok_root_4_9_9_b10_b22
            · exact ok_root_4_9_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2242)
            · exact ok_root_4_9_9_b10_b24
            · exact ok_root_4_9_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
            · exact ok_root_4_9_9_b10_b26
            · exact ok_root_4_9_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_4_9_9_b10_b28
            · exact ok_root_4_9_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
            · exact ok_root_4_9_9_b10_b30
            · exact ok_root_4_9_9_b10_b31

private theorem ok_root_4_9_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_9.r suffix2248 = some suffix2383 := by decide +kernel

private theorem ok_root_4_9_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_9.l suffix2383 = some suffix2464 := by decide +kernel

private theorem ok_root_4_9_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_9.r suffix2464 = some suffix2473 := by decide +kernel

private theorem ok_root_4_9_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l suffix2474 = some suffix2507 := by decide +kernel

private theorem ok_root_4_9_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r suffix2507 = some suffix2540 := by decide +kernel

private theorem ok_root_4_9_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l suffix2540 = some suffix2573 := by decide +kernel

private theorem ok_root_4_9_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r suffix2573 = some suffix2606 := by decide +kernel

private theorem ok_root_4_9_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l suffix2606 = some suffix2607 := by decide +kernel

private theorem ok_root_4_9_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r suffix2607 = some suffix2608 := by decide +kernel

private theorem ok_root_4_9_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l suffix2608 = some suffix2609 := by decide +kernel

private theorem ok_root_4_9_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r suffix2609 = some suffix2610 := by decide +kernel

private theorem ok_root_4_9_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l suffix2610 = some suffix2643 := by decide +kernel

private theorem ok_root_4_9_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r suffix2643 = some suffix2676 := by decide +kernel

private theorem ok_root_4_9_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l suffix2676 = some suffix2709 := by decide +kernel

private theorem ok_root_4_9_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r suffix2709 = some suffix2742 := by decide +kernel

private theorem ok_root_4_9_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_4_9_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_4_9_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l suffix2744 = some suffix2745 := by decide +kernel

private theorem ok_root_4_9_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r suffix2745 = some suffix2746 := by decide +kernel

private theorem ok_root_4_9_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l suffix2746 = some suffix2779 := by decide +kernel

private theorem ok_root_4_9_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r suffix2779 = some suffix2780 := by decide +kernel

private theorem ok_root_4_9_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l suffix2780 = some suffix2812 := by decide +kernel

private theorem ok_root_4_9_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r suffix2812 = some suffix2845 := by decide +kernel

private theorem ok_root_4_9_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l suffix2845 = some suffix2846 := by decide +kernel

private theorem ok_root_4_9_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r suffix2846 = some suffix2847 := by decide +kernel

private theorem ok_root_4_9_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l suffix2847 = some suffix2848 := by decide +kernel

private theorem ok_root_4_9_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r suffix2848 = some suffix2849 := by decide +kernel

private theorem ok_root_4_9_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l suffix2849 = some suffix2850 := by decide +kernel

private theorem ok_root_4_9_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r suffix2850 = some suffix2883 := by decide +kernel

private theorem ok_root_4_9_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l suffix2883 = some suffix2884 := by decide +kernel

private theorem ok_root_4_9_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r suffix2884 = some suffix2885 := by decide +kernel

private theorem ok_root_4_9_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l suffix2885 = some suffix2886 := by decide +kernel

private theorem ok_root_4_9_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r suffix2886 = some suffix2887 := by decide +kernel

private theorem ok_root_4_9_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l suffix2887 = some suffix2888 := by decide +kernel

private theorem ok_root_4_9_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r suffix2888 = some suffix2889 := by decide +kernel

private theorem ok_root_4_9_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_9.l suffix2473 = some suffix2889 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_7.r T3_4.r T4_9.r T5_9.l suffix2474 = some suffix2889
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_4_9_9_b14_b0
            · exact ok_root_4_9_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2573)
            · exact ok_root_4_9_9_b14_b2
            · exact ok_root_4_9_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_4_9_9_b14_b4
            · exact ok_root_4_9_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
            · exact ok_root_4_9_9_b14_b6
            · exact ok_root_4_9_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
            · exact ok_root_4_9_9_b14_b8
            · exact ok_root_4_9_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
            · exact ok_root_4_9_9_b14_b10
            · exact ok_root_4_9_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_4_9_9_b14_b12
            · exact ok_root_4_9_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
            · exact ok_root_4_9_9_b14_b14
            · exact ok_root_4_9_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
            · exact ok_root_4_9_9_b14_b16
            · exact ok_root_4_9_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
            · exact ok_root_4_9_9_b14_b18
            · exact ok_root_4_9_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2846)
            · exact ok_root_4_9_9_b14_b20
            · exact ok_root_4_9_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
            · exact ok_root_4_9_9_b14_b22
            · exact ok_root_4_9_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
            · exact ok_root_4_9_9_b14_b24
            · exact ok_root_4_9_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
            · exact ok_root_4_9_9_b14_b26
            · exact ok_root_4_9_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
            · exact ok_root_4_9_9_b14_b28
            · exact ok_root_4_9_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2888)
            · exact ok_root_4_9_9_b14_b30
            · exact ok_root_4_9_9_b14_b31

private theorem ok_root_4_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_9.r suffix2889 = some suffix3010 := by decide +kernel

private theorem ok_root_4_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_9.l suffix3010 = some suffix3011 := by decide +kernel

private theorem ok_root_4_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_9.r suffix3011 = some suffix3011 := by decide +kernel

private theorem ok_root_4_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_9.l suffix3011 = some suffix3012 := by decide +kernel

private theorem ok_root_4_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_9.r suffix3012 = some suffix3012 := by decide +kernel

private theorem ok_root_4_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_9.l suffix3012 = some suffix3013 := by decide +kernel

private theorem ok_root_4_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_9.r suffix3013 = some suffix3013 := by decide +kernel

private theorem ok_root_4_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_9.l suffix3013 = some suffix3014 := by decide +kernel

private theorem ok_root_4_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_9.r suffix3014 = some suffix3015 := by decide +kernel

private theorem ok_root_4_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_9.l suffix3015 = some suffix3016 := by decide +kernel

private theorem ok_root_4_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_9.r suffix3016 = some suffix3017 := by decide +kernel

private theorem ok_root_4_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_9.l suffix3017 = some suffix3018 := by decide +kernel

private theorem ok_root_4_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_9.r suffix3018 = some suffix3019 := by decide +kernel

private theorem ok_root_4_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_9.l suffix3019 = some suffix3020 := by decide +kernel

private theorem ok_root_4_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_9.r suffix3020 = some suffix3021 := by decide +kernel

private theorem ok_root_4_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_9.l suffix3021 = some suffix3038 := by decide +kernel

private theorem ok_root_4_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_9.r suffix3038 = some suffix3039 := by decide +kernel

private theorem ok_root_4_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_9.v) T1_7 T2_7 T3_4 T4_9 T5_9 suffix1200 = some suffix3039 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_7 T3_4 T4_9 T5_9 suffix1201 = some suffix3039
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
            · exact ok_root_4_9_9_b0
            · exact ok_root_4_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_4_9_9_b2
            · exact ok_root_4_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_4_9_9_b4
            · exact ok_root_4_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_4_9_9_b6
            · exact ok_root_4_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
            · exact ok_root_4_9_9_b8
            · exact ok_root_4_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_4_9_9_b10
            · exact ok_root_4_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_4_9_9_b12
            · exact ok_root_4_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
            · exact ok_root_4_9_9_b14
            · exact ok_root_4_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_4_9_9_b16
            · exact ok_root_4_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_4_9_9_b18
            · exact ok_root_4_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
            · exact ok_root_4_9_9_b20
            · exact ok_root_4_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_4_9_9_b22
            · exact ok_root_4_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_4_9_9_b24
            · exact ok_root_4_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
            · exact ok_root_4_9_9_b26
            · exact ok_root_4_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_4_9_9_b28
            · exact ok_root_4_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
            · exact ok_root_4_9_9_b30
            · exact ok_root_4_9_9_b31

private theorem ok_root_4_9_10 : run_root_4_9 T5_10 suffix3039 = some suffix3045 := by decide +kernel

private theorem ok_root_4_9_11 : run_root_4_9 T5_11 suffix3045 = some suffix3046 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix441 = some suffix3046 := by
  have h12 : allH [] run_root_4_9 suffix3046 = some suffix3046 := rfl
  have h11 := prepend (f := run_root_4_9) ok_root_4_9_11 h12
  have h10 := prepend (f := run_root_4_9) ok_root_4_9_10 h11
  have h9 := prepend (f := run_root_4_9) ok_root_4_9_9 h10
  have h8 := prepend (f := run_root_4_9) ok_root_4_9_8 h9
  have h7 := prepend (f := run_root_4_9) ok_root_4_9_7 h8
  have h6 := prepend (f := run_root_4_9) ok_root_4_9_6 h7
  have h5 := prepend (f := run_root_4_9) ok_root_4_9_5 h6
  have h4 := prepend (f := run_root_4_9) ok_root_4_9_4 h5
  have h3 := prepend (f := run_root_4_9) ok_root_4_9_3 h4
  have h2 := prepend (f := run_root_4_9) ok_root_4_9_2 h3
  have h1 := prepend (f := run_root_4_9) ok_root_4_9_1 h2
  have h0 := prepend (f := run_root_4_9) ok_root_4_9_0 h1
  exact h0

private noncomputable def run_root_4_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_10.v).add v.v) T1_7 T2_7 T3_4 T4_10 v

private theorem ok_root_4_10_0 : run_root_4_10 T5_0 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_1 : run_root_4_10 T5_1 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_2 : run_root_4_10 T5_2 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_3 : run_root_4_10 T5_3 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_4 : run_root_4_10 T5_4 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_5 : run_root_4_10 T5_5 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_6 : run_root_4_10 T5_6 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_7 : run_root_4_10 T5_7 suffix3046 = some suffix3046 := by decide +kernel

private theorem ok_root_4_10_8 : run_root_4_10 T5_8 suffix3046 = some suffix3120 := by decide +kernel

private theorem ok_root_4_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_10.l T5_9.l suffix3121 = some suffix3158 := by decide +kernel

private theorem ok_root_4_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_10.l T5_9.r suffix3158 = some suffix3160 := by decide +kernel

private theorem ok_root_4_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_10.r T5_9.l suffix3160 = some suffix3160 := by decide +kernel

private theorem ok_root_4_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_10.r T5_9.r suffix3160 = some suffix3160 := by decide +kernel

private theorem ok_root_4_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_10.l T5_9.l suffix3160 = some suffix3220 := by decide +kernel

private theorem ok_root_4_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_10.l T5_9.r suffix3220 = some suffix3223 := by decide +kernel

private theorem ok_root_4_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_10.r T5_9.l suffix3223 = some suffix3224 := by decide +kernel

private theorem ok_root_4_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_10.r T5_9.r suffix3224 = some suffix3224 := by decide +kernel

private theorem ok_root_4_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_10.l T5_9.l suffix3224 = some suffix3391 := by decide +kernel

private theorem ok_root_4_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_10.l T5_9.r suffix3391 = some suffix3444 := by decide +kernel

private theorem ok_root_4_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_10.r T5_9.l suffix3444 = some suffix3445 := by decide +kernel

private theorem ok_root_4_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_10.r T5_9.r suffix3445 = some suffix3446 := by decide +kernel

private theorem ok_root_4_10_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l suffix3447 = some suffix3480 := by decide +kernel

private theorem ok_root_4_10_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r suffix3480 = some suffix3513 := by decide +kernel

private theorem ok_root_4_10_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l suffix3513 = some suffix3526 := by decide +kernel

private theorem ok_root_4_10_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r suffix3526 = some suffix3543 := by decide +kernel

private theorem ok_root_4_10_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l suffix3543 = some suffix3544 := by decide +kernel

private theorem ok_root_4_10_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r suffix3544 = some suffix3545 := by decide +kernel

private theorem ok_root_4_10_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l suffix3545 = some suffix3546 := by decide +kernel

private theorem ok_root_4_10_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r suffix3546 = some suffix3547 := by decide +kernel

private theorem ok_root_4_10_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l suffix3547 = some suffix3579 := by decide +kernel

private theorem ok_root_4_10_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r suffix3579 = some suffix3612 := by decide +kernel

private theorem ok_root_4_10_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l suffix3612 = some suffix3613 := by decide +kernel

private theorem ok_root_4_10_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r suffix3613 = some suffix3642 := by decide +kernel

private theorem ok_root_4_10_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l suffix3642 = some suffix3643 := by decide +kernel

private theorem ok_root_4_10_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r suffix3643 = some suffix3644 := by decide +kernel

private theorem ok_root_4_10_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l suffix3644 = some suffix3645 := by decide +kernel

private theorem ok_root_4_10_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r suffix3645 = some suffix3646 := by decide +kernel

private theorem ok_root_4_10_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l suffix3646 = some suffix3661 := by decide +kernel

private theorem ok_root_4_10_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r suffix3661 = some suffix3683 := by decide +kernel

private theorem ok_root_4_10_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l suffix3683 = some suffix3684 := by decide +kernel

private theorem ok_root_4_10_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r suffix3684 = some suffix3685 := by decide +kernel

private theorem ok_root_4_10_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l suffix3685 = some suffix3686 := by decide +kernel

private theorem ok_root_4_10_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r suffix3686 = some suffix3687 := by decide +kernel

private theorem ok_root_4_10_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l suffix3687 = some suffix3688 := by decide +kernel

private theorem ok_root_4_10_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r suffix3688 = some suffix3689 := by decide +kernel

private theorem ok_root_4_10_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l suffix3689 = some suffix3703 := by decide +kernel

private theorem ok_root_4_10_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r suffix3703 = some suffix3734 := by decide +kernel

private theorem ok_root_4_10_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l suffix3734 = some suffix3735 := by decide +kernel

private theorem ok_root_4_10_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r suffix3735 = some suffix3736 := by decide +kernel

private theorem ok_root_4_10_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l suffix3736 = some suffix3737 := by decide +kernel

private theorem ok_root_4_10_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r suffix3737 = some suffix3738 := by decide +kernel

private theorem ok_root_4_10_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l suffix3738 = some suffix3739 := by decide +kernel

private theorem ok_root_4_10_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r suffix3739 = some suffix3740 := by decide +kernel

private theorem ok_root_4_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.l suffix3446 = some suffix3740 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.l suffix3447 = some suffix3740
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3547)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_4_10_9_b12_b0
            · exact ok_root_4_10_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_4_10_9_b12_b2
            · exact ok_root_4_10_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
            · exact ok_root_4_10_9_b12_b4
            · exact ok_root_4_10_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3546)
            · exact ok_root_4_10_9_b12_b6
            · exact ok_root_4_10_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3579)
            · exact ok_root_4_10_9_b12_b8
            · exact ok_root_4_10_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3613)
            · exact ok_root_4_10_9_b12_b10
            · exact ok_root_4_10_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
            · exact ok_root_4_10_9_b12_b12
            · exact ok_root_4_10_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
            · exact ok_root_4_10_9_b12_b14
            · exact ok_root_4_10_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3685)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
            · exact ok_root_4_10_9_b12_b16
            · exact ok_root_4_10_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
            · exact ok_root_4_10_9_b12_b18
            · exact ok_root_4_10_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3686)
            · exact ok_root_4_10_9_b12_b20
            · exact ok_root_4_10_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3688)
            · exact ok_root_4_10_9_b12_b22
            · exact ok_root_4_10_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_4_10_9_b12_b24
            · exact ok_root_4_10_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
            · exact ok_root_4_10_9_b12_b26
            · exact ok_root_4_10_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
            · exact ok_root_4_10_9_b12_b28
            · exact ok_root_4_10_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
            · exact ok_root_4_10_9_b12_b30
            · exact ok_root_4_10_9_b12_b31

private theorem ok_root_4_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.r suffix3740 = some suffix3865 := by decide +kernel

private theorem ok_root_4_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_10.r T5_9.l suffix3865 = some suffix3869 := by decide +kernel

private theorem ok_root_4_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_10.r T5_9.r suffix3869 = some suffix3872 := by decide +kernel

private theorem ok_root_4_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_10.l T5_9.l suffix3872 = some suffix3872 := by decide +kernel

private theorem ok_root_4_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_10.l T5_9.r suffix3872 = some suffix3872 := by decide +kernel

private theorem ok_root_4_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_10.r T5_9.l suffix3872 = some suffix3872 := by decide +kernel

private theorem ok_root_4_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_10.r T5_9.r suffix3872 = some suffix3872 := by decide +kernel

private theorem ok_root_4_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_10.l T5_9.l suffix3872 = some suffix3873 := by decide +kernel

private theorem ok_root_4_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_10.l T5_9.r suffix3873 = some suffix3873 := by decide +kernel

private theorem ok_root_4_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_10.r T5_9.l suffix3873 = some suffix3873 := by decide +kernel

private theorem ok_root_4_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_10.r T5_9.r suffix3873 = some suffix3873 := by decide +kernel

private theorem ok_root_4_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_10.l T5_9.l suffix3873 = some suffix3874 := by decide +kernel

private theorem ok_root_4_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_10.l T5_9.r suffix3874 = some suffix3875 := by decide +kernel

private theorem ok_root_4_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_10.r T5_9.l suffix3875 = some suffix3875 := by decide +kernel

private theorem ok_root_4_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_10.r T5_9.r suffix3875 = some suffix3875 := by decide +kernel

private theorem ok_root_4_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_10.l T5_9.l suffix3875 = some suffix3883 := by decide +kernel

private theorem ok_root_4_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_10.l T5_9.r suffix3883 = some suffix3891 := by decide +kernel

private theorem ok_root_4_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_10.r T5_9.l suffix3891 = some suffix3891 := by decide +kernel

private theorem ok_root_4_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_10.r T5_9.r suffix3891 = some suffix3892 := by decide +kernel

private theorem ok_root_4_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_10.v).add T5_9.v) T1_7 T2_7 T3_4 T4_10 T5_9 suffix3120 = some suffix3892 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_7 T3_4 T4_10 T5_9 suffix3121 = some suffix3892
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_4_10_9_b0
            · exact ok_root_4_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
            · exact ok_root_4_10_9_b2
            · exact ok_root_4_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_4_10_9_b4
            · exact ok_root_4_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
            · exact ok_root_4_10_9_b6
            · exact ok_root_4_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3446)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
            · exact ok_root_4_10_9_b8
            · exact ok_root_4_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3445)
            · exact ok_root_4_10_9_b10
            · exact ok_root_4_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
            · exact ok_root_4_10_9_b12
            · exact ok_root_4_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_4_10_9_b14
            · exact ok_root_4_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
            · exact ok_root_4_10_9_b16
            · exact ok_root_4_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
            · exact ok_root_4_10_9_b18
            · exact ok_root_4_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_4_10_9_b20
            · exact ok_root_4_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3873)
            · exact ok_root_4_10_9_b22
            · exact ok_root_4_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
            · exact ok_root_4_10_9_b24
            · exact ok_root_4_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3875)
            · exact ok_root_4_10_9_b26
            · exact ok_root_4_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
            · exact ok_root_4_10_9_b28
            · exact ok_root_4_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_4_10_9_b30
            · exact ok_root_4_10_9_b31

private theorem ok_root_4_10_10 : run_root_4_10 T5_10 suffix3892 = some suffix3896 := by decide +kernel

private theorem ok_root_4_10_11 : run_root_4_10 T5_11 suffix3896 = some suffix3896 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix3046 = some suffix3896 := by
  have h12 : allH [] run_root_4_10 suffix3896 = some suffix3896 := rfl
  have h11 := prepend (f := run_root_4_10) ok_root_4_10_11 h12
  have h10 := prepend (f := run_root_4_10) ok_root_4_10_10 h11
  have h9 := prepend (f := run_root_4_10) ok_root_4_10_9 h10
  have h8 := prepend (f := run_root_4_10) ok_root_4_10_8 h9
  have h7 := prepend (f := run_root_4_10) ok_root_4_10_7 h8
  have h6 := prepend (f := run_root_4_10) ok_root_4_10_6 h7
  have h5 := prepend (f := run_root_4_10) ok_root_4_10_5 h6
  have h4 := prepend (f := run_root_4_10) ok_root_4_10_4 h5
  have h3 := prepend (f := run_root_4_10) ok_root_4_10_3 h4
  have h2 := prepend (f := run_root_4_10) ok_root_4_10_2 h3
  have h1 := prepend (f := run_root_4_10) ok_root_4_10_1 h2
  have h0 := prepend (f := run_root_4_10) ok_root_4_10_0 h1
  exact h0

private theorem ok_root_4_11 : run_root_4 T4_11 suffix3896 = some suffix3897 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix409 = some suffix3897 := by
  have h12 : allH [] run_root_4 suffix3897 = some suffix3897 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix3897 = some suffix3946 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3946 = some suffix3953 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3953 = some suffix3972 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3972 = some suffix4034 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix4034 = some suffix4175 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix4175 = some suffix4215 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4215 = some suffix4230 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_7.v) T1_7 T2_7 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_7 L3 L4 L5 hs_7_7 = true := by
  rw [Replay07_07.original]
  exact Replay07_07.checked
#print axioms sub2_7_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
