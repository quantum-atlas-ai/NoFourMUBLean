import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_3.v).add v.v) T1_9 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix24 = some suffix185 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix185 = some suffix232 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix232 = some suffix261 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix261 = some suffix351 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix351 = some suffix370 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix370 = some suffix392 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix392 = some suffix453 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add v.v) T1_9 T2_3 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_3 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix453 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_0.l T5_1.l suffix605 = some suffix606 := by decide +kernel

private theorem ok_root_8_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_0.l T5_1.r suffix606 = some suffix607 := by decide +kernel

private theorem ok_root_8_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_0.r T5_1.l suffix607 = some suffix607 := by decide +kernel

private theorem ok_root_8_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_0.r T5_1.r suffix607 = some suffix607 := by decide +kernel

private theorem ok_root_8_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_0.l T5_1.l suffix607 = some suffix619 := by decide +kernel

private theorem ok_root_8_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_0.l T5_1.r suffix619 = some suffix620 := by decide +kernel

private theorem ok_root_8_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_0.r T5_1.l suffix620 = some suffix621 := by decide +kernel

private theorem ok_root_8_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_0.r T5_1.r suffix621 = some suffix622 := by decide +kernel

private theorem ok_root_8_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_0.l T5_1.l suffix622 = some suffix634 := by decide +kernel

private theorem ok_root_8_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_0.l T5_1.r suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_8_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_0.r T5_1.l suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_8_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_0.r T5_1.r suffix636 = some suffix636 := by decide +kernel

private theorem ok_root_8_0_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix637 = some suffix670 := by decide +kernel

private theorem ok_root_8_0_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix670 = some suffix671 := by decide +kernel

private theorem ok_root_8_0_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix671 = some suffix672 := by decide +kernel

private theorem ok_root_8_0_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix672 = some suffix673 := by decide +kernel

private theorem ok_root_8_0_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix673 = some suffix706 := by decide +kernel

private theorem ok_root_8_0_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix706 = some suffix738 := by decide +kernel

private theorem ok_root_8_0_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix738 = some suffix739 := by decide +kernel

private theorem ok_root_8_0_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix739 = some suffix740 := by decide +kernel

private theorem ok_root_8_0_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix740 = some suffix773 := by decide +kernel

private theorem ok_root_8_0_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix773 = some suffix804 := by decide +kernel

private theorem ok_root_8_0_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix804 = some suffix805 := by decide +kernel

private theorem ok_root_8_0_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix805 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix806 = some suffix839 := by decide +kernel

private theorem ok_root_8_0_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix839 = some suffix872 := by decide +kernel

private theorem ok_root_8_0_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix872 = some suffix905 := by decide +kernel

private theorem ok_root_8_0_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix905 = some suffix938 := by decide +kernel

private theorem ok_root_8_0_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix938 = some suffix939 := by decide +kernel

private theorem ok_root_8_0_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix939 = some suffix940 := by decide +kernel

private theorem ok_root_8_0_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix940 = some suffix941 := by decide +kernel

private theorem ok_root_8_0_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix941 = some suffix942 := by decide +kernel

private theorem ok_root_8_0_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix942 = some suffix943 := by decide +kernel

private theorem ok_root_8_0_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix943 = some suffix944 := by decide +kernel

private theorem ok_root_8_0_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix944 = some suffix945 := by decide +kernel

private theorem ok_root_8_0_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix945 = some suffix946 := by decide +kernel

private theorem ok_root_8_0_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix946 = some suffix947 := by decide +kernel

private theorem ok_root_8_0_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix947 = some suffix948 := by decide +kernel

private theorem ok_root_8_0_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix948 = some suffix949 := by decide +kernel

private theorem ok_root_8_0_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix949 = some suffix950 := by decide +kernel

private theorem ok_root_8_0_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix950 = some suffix983 := by decide +kernel

private theorem ok_root_8_0_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_8_0_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_8_0_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix985 = some suffix986 := by decide +kernel

private theorem ok_root_8_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.l suffix636 = some suffix986 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.l suffix637 = some suffix986
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
            · exact ok_root_8_0_1_b12_b0
            · exact ok_root_8_0_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_8_0_1_b12_b2
            · exact ok_root_8_0_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_8_0_1_b12_b4
            · exact ok_root_8_0_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_1_b12_b6
            · exact ok_root_8_0_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
            · exact ok_root_8_0_1_b12_b8
            · exact ok_root_8_0_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_8_0_1_b12_b10
            · exact ok_root_8_0_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
            · exact ok_root_8_0_1_b12_b12
            · exact ok_root_8_0_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_8_0_1_b12_b14
            · exact ok_root_8_0_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix946)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_8_0_1_b12_b16
            · exact ok_root_8_0_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
            · exact ok_root_8_0_1_b12_b18
            · exact ok_root_8_0_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_8_0_1_b12_b20
            · exact ok_root_8_0_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_8_0_1_b12_b22
            · exact ok_root_8_0_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_8_0_1_b12_b24
            · exact ok_root_8_0_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
            · exact ok_root_8_0_1_b12_b26
            · exact ok_root_8_0_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_8_0_1_b12_b28
            · exact ok_root_8_0_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
            · exact ok_root_8_0_1_b12_b30
            · exact ok_root_8_0_1_b12_b31

private theorem ok_root_8_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.r suffix986 = some suffix1002 := by decide +kernel

private theorem ok_root_8_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_0.r T5_1.l suffix1002 = some suffix1016 := by decide +kernel

private theorem ok_root_8_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_0.r T5_1.r suffix1016 = some suffix1020 := by decide +kernel

private theorem ok_root_8_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_0.l T5_1.l suffix1020 = some suffix1020 := by decide +kernel

private theorem ok_root_8_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_0.l T5_1.r suffix1020 = some suffix1020 := by decide +kernel

private theorem ok_root_8_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_0.r T5_1.l suffix1020 = some suffix1020 := by decide +kernel

private theorem ok_root_8_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_0.r T5_1.r suffix1020 = some suffix1020 := by decide +kernel

private theorem ok_root_8_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_0.l T5_1.l suffix1020 = some suffix1021 := by decide +kernel

private theorem ok_root_8_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_0.l T5_1.r suffix1021 = some suffix1021 := by decide +kernel

private theorem ok_root_8_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_0.r T5_1.l suffix1021 = some suffix1021 := by decide +kernel

private theorem ok_root_8_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_0.r T5_1.r suffix1021 = some suffix1021 := by decide +kernel

private theorem ok_root_8_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_0.l T5_1.l suffix1021 = some suffix1022 := by decide +kernel

private theorem ok_root_8_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_0.l T5_1.r suffix1022 = some suffix1022 := by decide +kernel

private theorem ok_root_8_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_0.r T5_1.l suffix1022 = some suffix1022 := by decide +kernel

private theorem ok_root_8_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_0.r T5_1.r suffix1022 = some suffix1022 := by decide +kernel

private theorem ok_root_8_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_0.l T5_1.l suffix1022 = some suffix1030 := by decide +kernel

private theorem ok_root_8_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_0.l T5_1.r suffix1030 = some suffix1031 := by decide +kernel

private theorem ok_root_8_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_0.r T5_1.l suffix1031 = some suffix1032 := by decide +kernel

private theorem ok_root_8_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_0.r T5_1.r suffix1032 = some suffix1033 := by decide +kernel

private theorem ok_root_8_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_0.v).add T5_1.v) T1_9 T2_3 T3_8 T4_0 T5_1 suffix604 = some suffix1033 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_3 T3_8 T4_0 T5_1 suffix605 = some suffix1033
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
            · exact ok_root_8_0_1_b0
            · exact ok_root_8_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_8_0_1_b2
            · exact ok_root_8_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_8_0_1_b4
            · exact ok_root_8_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_8_0_1_b6
            · exact ok_root_8_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_8_0_1_b8
            · exact ok_root_8_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_8_0_1_b10
            · exact ok_root_8_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_8_0_1_b12
            · exact ok_root_8_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_8_0_1_b14
            · exact ok_root_8_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_8_0_1_b16
            · exact ok_root_8_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_8_0_1_b18
            · exact ok_root_8_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_8_0_1_b20
            · exact ok_root_8_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_8_0_1_b22
            · exact ok_root_8_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_8_0_1_b24
            · exact ok_root_8_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_8_0_1_b26
            · exact ok_root_8_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_8_0_1_b28
            · exact ok_root_8_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_8_0_1_b30
            · exact ok_root_8_0_1_b31

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix1033 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix1035 = some suffix1035 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix1035 = some suffix1036 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix453 = some suffix1036 := by
  have h12 : allH [] run_root_8_0 suffix1036 = some suffix1036 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

private theorem ok_root_8_1 : run_root_8 T4_1 suffix1036 = some suffix1039 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix1039 = some suffix1039 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix1039 = some suffix1039 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix1039 = some suffix1039 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix1039 = some suffix1040 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix1040 = some suffix1041 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix1041 = some suffix1043 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix1043 = some suffix1046 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix1046 = some suffix1048 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1048 = some suffix1080 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_3 T3_8 T4_11 v

private theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_0.l suffix1081 = some suffix1088 := by decide +kernel

private theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_0.r suffix1088 = some suffix1178 := by decide +kernel

private theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_0.l suffix1178 = some suffix1182 := by decide +kernel

private theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_0.r suffix1182 = some suffix1246 := by decide +kernel

private theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_0.l suffix1246 = some suffix1249 := by decide +kernel

private theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_0.r suffix1249 = some suffix1258 := by decide +kernel

private theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_0.l suffix1258 = some suffix1262 := by decide +kernel

private theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_0.r suffix1262 = some suffix1299 := by decide +kernel

private theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.l suffix1299 = some suffix1406 := by decide +kernel

private theorem ok_root_8_11_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l suffix1407 = some suffix1422 := by decide +kernel

private theorem ok_root_8_11_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r suffix1422 = some suffix1423 := by decide +kernel

private theorem ok_root_8_11_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l suffix1423 = some suffix1448 := by decide +kernel

private theorem ok_root_8_11_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r suffix1448 = some suffix1467 := by decide +kernel

private theorem ok_root_8_11_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l suffix1467 = some suffix1491 := by decide +kernel

private theorem ok_root_8_11_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r suffix1491 = some suffix1492 := by decide +kernel

private theorem ok_root_8_11_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l suffix1492 = some suffix1525 := by decide +kernel

private theorem ok_root_8_11_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r suffix1525 = some suffix1558 := by decide +kernel

private theorem ok_root_8_11_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l suffix1558 = some suffix1559 := by decide +kernel

private theorem ok_root_8_11_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r suffix1559 = some suffix1560 := by decide +kernel

private theorem ok_root_8_11_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l suffix1560 = some suffix1574 := by decide +kernel

private theorem ok_root_8_11_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r suffix1574 = some suffix1575 := by decide +kernel

private theorem ok_root_8_11_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l suffix1575 = some suffix1599 := by decide +kernel

private theorem ok_root_8_11_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r suffix1599 = some suffix1600 := by decide +kernel

private theorem ok_root_8_11_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l suffix1600 = some suffix1633 := by decide +kernel

private theorem ok_root_8_11_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r suffix1633 = some suffix1666 := by decide +kernel

private theorem ok_root_8_11_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.l suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_8_11_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.l T5_0.r.r suffix1667 = some suffix1668 := by decide +kernel

private theorem ok_root_8_11_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.l suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_8_11_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.l.r T5_0.r.r suffix1669 = some suffix1670 := by decide +kernel

private theorem ok_root_8_11_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.l suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_8_11_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.l T5_0.r.r suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_8_11_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.l suffix1672 = some suffix1684 := by decide +kernel

private theorem ok_root_8_11_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.l.r T5_0.r.r suffix1684 = some suffix1693 := by decide +kernel

private theorem ok_root_8_11_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.l suffix1693 = some suffix1694 := by decide +kernel

private theorem ok_root_8_11_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.l T5_0.r.r suffix1694 = some suffix1694 := by decide +kernel

private theorem ok_root_8_11_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.l suffix1694 = some suffix1695 := by decide +kernel

private theorem ok_root_8_11_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.l.r T5_0.r.r suffix1695 = some suffix1696 := by decide +kernel

private theorem ok_root_8_11_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.l suffix1696 = some suffix1697 := by decide +kernel

private theorem ok_root_8_11_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.l T5_0.r.r suffix1697 = some suffix1698 := by decide +kernel

private theorem ok_root_8_11_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.l suffix1698 = some suffix1716 := by decide +kernel

private theorem ok_root_8_11_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.l.r T5_0.r.r suffix1716 = some suffix1732 := by decide +kernel

private theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.r suffix1406 = some suffix1732 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.l T4_11.l T5_0.r suffix1407 = some suffix1732
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_8_11_0_b9_b0
            · exact ok_root_8_11_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_11_0_b9_b2
            · exact ok_root_8_11_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
            · exact ok_root_8_11_0_b9_b4
            · exact ok_root_8_11_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_8_11_0_b9_b6
            · exact ok_root_8_11_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
            · exact ok_root_8_11_0_b9_b8
            · exact ok_root_8_11_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
            · exact ok_root_8_11_0_b9_b10
            · exact ok_root_8_11_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_8_11_0_b9_b12
            · exact ok_root_8_11_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_8_11_0_b9_b14
            · exact ok_root_8_11_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1693)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_8_11_0_b9_b16
            · exact ok_root_8_11_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_8_11_0_b9_b18
            · exact ok_root_8_11_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_8_11_0_b9_b20
            · exact ok_root_8_11_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_8_11_0_b9_b22
            · exact ok_root_8_11_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_8_11_0_b9_b24
            · exact ok_root_8_11_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_8_11_0_b9_b26
            · exact ok_root_8_11_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_8_11_0_b9_b28
            · exact ok_root_8_11_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_8_11_0_b9_b30
            · exact ok_root_8_11_0_b9_b31

private theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.l T4_11.r T5_0.l suffix1732 = some suffix1756 := by decide +kernel

private theorem ok_root_8_11_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.l suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_8_11_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.r suffix1758 = some suffix1759 := by decide +kernel

private theorem ok_root_8_11_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.l suffix1759 = some suffix1760 := by decide +kernel

private theorem ok_root_8_11_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.r suffix1760 = some suffix1761 := by decide +kernel

private theorem ok_root_8_11_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.l suffix1761 = some suffix1792 := by decide +kernel

private theorem ok_root_8_11_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.r suffix1792 = some suffix1825 := by decide +kernel

private theorem ok_root_8_11_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.l suffix1825 = some suffix1826 := by decide +kernel

private theorem ok_root_8_11_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.r suffix1826 = some suffix1859 := by decide +kernel

private theorem ok_root_8_11_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.l suffix1859 = some suffix1860 := by decide +kernel

private theorem ok_root_8_11_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.r suffix1860 = some suffix1861 := by decide +kernel

private theorem ok_root_8_11_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.l suffix1861 = some suffix1862 := by decide +kernel

private theorem ok_root_8_11_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.r suffix1862 = some suffix1863 := by decide +kernel

private theorem ok_root_8_11_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.l suffix1863 = some suffix1893 := by decide +kernel

private theorem ok_root_8_11_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.r suffix1893 = some suffix1926 := by decide +kernel

private theorem ok_root_8_11_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.l suffix1926 = some suffix1927 := by decide +kernel

private theorem ok_root_8_11_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.r suffix1927 = some suffix1957 := by decide +kernel

private theorem ok_root_8_11_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.l suffix1957 = some suffix1958 := by decide +kernel

private theorem ok_root_8_11_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.r.l T5_0.r.r suffix1958 = some suffix1959 := by decide +kernel

private theorem ok_root_8_11_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.l suffix1959 = some suffix1959 := by decide +kernel

private theorem ok_root_8_11_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.l T4_11.r.r T5_0.r.r suffix1959 = some suffix1960 := by decide +kernel

private theorem ok_root_8_11_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.l suffix1960 = some suffix1969 := by decide +kernel

private theorem ok_root_8_11_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.r.l T5_0.r.r suffix1969 = some suffix1986 := by decide +kernel

private theorem ok_root_8_11_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.l suffix1986 = some suffix1987 := by decide +kernel

private theorem ok_root_8_11_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.l.r T4_11.r.r T5_0.r.r suffix1987 = some suffix1988 := by decide +kernel

private theorem ok_root_8_11_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.l suffix1988 = some suffix1989 := by decide +kernel

private theorem ok_root_8_11_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.r.l T5_0.r.r suffix1989 = some suffix1990 := by decide +kernel

private theorem ok_root_8_11_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.l suffix1990 = some suffix1990 := by decide +kernel

private theorem ok_root_8_11_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.l T4_11.r.r T5_0.r.r suffix1990 = some suffix1990 := by decide +kernel

private theorem ok_root_8_11_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.l suffix1990 = some suffix2001 := by decide +kernel

private theorem ok_root_8_11_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.r.l T5_0.r.r suffix2001 = some suffix2026 := by decide +kernel

private theorem ok_root_8_11_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.l suffix2026 = some suffix2027 := by decide +kernel

private theorem ok_root_8_11_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.l.r T4_11.r.r T5_0.r.r suffix2027 = some suffix2028 := by decide +kernel

private theorem ok_root_8_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.r T3_8.l T4_11.r T5_0.r suffix1756 = some suffix2028 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.l T4_11.r T5_0.r suffix1757 = some suffix2028
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1957)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_8_11_0_b11_b0
            · exact ok_root_8_11_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_8_11_0_b11_b2
            · exact ok_root_8_11_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
            · exact ok_root_8_11_0_b11_b4
            · exact ok_root_8_11_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
            · exact ok_root_8_11_0_b11_b6
            · exact ok_root_8_11_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
            · exact ok_root_8_11_0_b11_b8
            · exact ok_root_8_11_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
            · exact ok_root_8_11_0_b11_b10
            · exact ok_root_8_11_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1893)
            · exact ok_root_8_11_0_b11_b12
            · exact ok_root_8_11_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
            · exact ok_root_8_11_0_b11_b14
            · exact ok_root_8_11_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1958)
            · exact ok_root_8_11_0_b11_b16
            · exact ok_root_8_11_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1959)
            · exact ok_root_8_11_0_b11_b18
            · exact ok_root_8_11_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
            · exact ok_root_8_11_0_b11_b20
            · exact ok_root_8_11_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
            · exact ok_root_8_11_0_b11_b22
            · exact ok_root_8_11_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_8_11_0_b11_b24
            · exact ok_root_8_11_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
            · exact ok_root_8_11_0_b11_b26
            · exact ok_root_8_11_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
            · exact ok_root_8_11_0_b11_b28
            · exact ok_root_8_11_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2027)
            · exact ok_root_8_11_0_b11_b30
            · exact ok_root_8_11_0_b11_b31

private theorem ok_root_8_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.r T4_11.l T5_0.l suffix2028 = some suffix2169 := by decide +kernel

private theorem ok_root_8_11_0_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.l suffix2170 = some suffix2182 := by decide +kernel

private theorem ok_root_8_11_0_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.r suffix2182 = some suffix2183 := by decide +kernel

private theorem ok_root_8_11_0_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.l suffix2183 = some suffix2216 := by decide +kernel

private theorem ok_root_8_11_0_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.r suffix2216 = some suffix2248 := by decide +kernel

private theorem ok_root_8_11_0_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.l suffix2248 = some suffix2249 := by decide +kernel

private theorem ok_root_8_11_0_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.r suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_8_11_0_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.l suffix2250 = some suffix2251 := by decide +kernel

private theorem ok_root_8_11_0_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.r suffix2251 = some suffix2252 := by decide +kernel

private theorem ok_root_8_11_0_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.l suffix2252 = some suffix2273 := by decide +kernel

private theorem ok_root_8_11_0_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.r suffix2273 = some suffix2274 := by decide +kernel

private theorem ok_root_8_11_0_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.l suffix2274 = some suffix2307 := by decide +kernel

private theorem ok_root_8_11_0_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.r suffix2307 = some suffix2340 := by decide +kernel

private theorem ok_root_8_11_0_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.l suffix2340 = some suffix2341 := by decide +kernel

private theorem ok_root_8_11_0_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.r suffix2341 = some suffix2342 := by decide +kernel

private theorem ok_root_8_11_0_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.l suffix2342 = some suffix2375 := by decide +kernel

private theorem ok_root_8_11_0_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.r suffix2375 = some suffix2407 := by decide +kernel

private theorem ok_root_8_11_0_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.l suffix2407 = some suffix2408 := by decide +kernel

private theorem ok_root_8_11_0_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.l.l T5_0.r.r suffix2408 = some suffix2409 := by decide +kernel

private theorem ok_root_8_11_0_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.l suffix2409 = some suffix2419 := by decide +kernel

private theorem ok_root_8_11_0_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.l.r T5_0.r.r suffix2419 = some suffix2427 := by decide +kernel

private theorem ok_root_8_11_0_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.l suffix2427 = some suffix2427 := by decide +kernel

private theorem ok_root_8_11_0_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.l.l T5_0.r.r suffix2427 = some suffix2427 := by decide +kernel

private theorem ok_root_8_11_0_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.l suffix2427 = some suffix2428 := by decide +kernel

private theorem ok_root_8_11_0_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.l.r T5_0.r.r suffix2428 = some suffix2429 := by decide +kernel

private theorem ok_root_8_11_0_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.l suffix2429 = some suffix2430 := by decide +kernel

private theorem ok_root_8_11_0_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.l.l T5_0.r.r suffix2430 = some suffix2431 := by decide +kernel

private theorem ok_root_8_11_0_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.l suffix2431 = some suffix2458 := by decide +kernel

private theorem ok_root_8_11_0_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.l.r T5_0.r.r suffix2458 = some suffix2483 := by decide +kernel

private theorem ok_root_8_11_0_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.l suffix2483 = some suffix2484 := by decide +kernel

private theorem ok_root_8_11_0_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.l.l T5_0.r.r suffix2484 = some suffix2484 := by decide +kernel

private theorem ok_root_8_11_0_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.l suffix2484 = some suffix2504 := by decide +kernel

private theorem ok_root_8_11_0_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.l.r T5_0.r.r suffix2504 = some suffix2520 := by decide +kernel

private theorem ok_root_8_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.r T3_8.r T4_11.l T5_0.r suffix2169 = some suffix2520 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.r T4_11.l T5_0.r suffix2170 = some suffix2520
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2407)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
            · exact ok_root_8_11_0_b13_b0
            · exact ok_root_8_11_0_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
            · exact ok_root_8_11_0_b13_b2
            · exact ok_root_8_11_0_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
            · exact ok_root_8_11_0_b13_b4
            · exact ok_root_8_11_0_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_8_11_0_b13_b6
            · exact ok_root_8_11_0_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_8_11_0_b13_b8
            · exact ok_root_8_11_0_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
            · exact ok_root_8_11_0_b13_b10
            · exact ok_root_8_11_0_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
            · exact ok_root_8_11_0_b13_b12
            · exact ok_root_8_11_0_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_8_11_0_b13_b14
            · exact ok_root_8_11_0_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
            · exact ok_root_8_11_0_b13_b16
            · exact ok_root_8_11_0_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
            · exact ok_root_8_11_0_b13_b18
            · exact ok_root_8_11_0_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2427)
            · exact ok_root_8_11_0_b13_b20
            · exact ok_root_8_11_0_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2428)
            · exact ok_root_8_11_0_b13_b22
            · exact ok_root_8_11_0_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2483)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
            · exact ok_root_8_11_0_b13_b24
            · exact ok_root_8_11_0_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
            · exact ok_root_8_11_0_b13_b26
            · exact ok_root_8_11_0_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
            · exact ok_root_8_11_0_b13_b28
            · exact ok_root_8_11_0_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_8_11_0_b13_b30
            · exact ok_root_8_11_0_b13_b31

private theorem ok_root_8_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.r T3_8.r T4_11.r T5_0.l suffix2520 = some suffix2603 := by decide +kernel

private theorem ok_root_8_11_0_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.l suffix2604 = some suffix2637 := by decide +kernel

private theorem ok_root_8_11_0_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.r suffix2637 = some suffix2670 := by decide +kernel

private theorem ok_root_8_11_0_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.l suffix2670 = some suffix2702 := by decide +kernel

private theorem ok_root_8_11_0_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.r suffix2702 = some suffix2735 := by decide +kernel

private theorem ok_root_8_11_0_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.l suffix2735 = some suffix2767 := by decide +kernel

private theorem ok_root_8_11_0_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.r suffix2767 = some suffix2800 := by decide +kernel

private theorem ok_root_8_11_0_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.l suffix2800 = some suffix2832 := by decide +kernel

private theorem ok_root_8_11_0_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.r suffix2832 = some suffix2865 := by decide +kernel

private theorem ok_root_8_11_0_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.l suffix2865 = some suffix2898 := by decide +kernel

private theorem ok_root_8_11_0_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.r suffix2898 = some suffix2931 := by decide +kernel

private theorem ok_root_8_11_0_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.l suffix2931 = some suffix2962 := by decide +kernel

private theorem ok_root_8_11_0_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.r suffix2962 = some suffix2995 := by decide +kernel

private theorem ok_root_8_11_0_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.l suffix2995 = some suffix3028 := by decide +kernel

private theorem ok_root_8_11_0_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.r suffix3028 = some suffix3061 := by decide +kernel

private theorem ok_root_8_11_0_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.l suffix3061 = some suffix3094 := by decide +kernel

private theorem ok_root_8_11_0_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.r suffix3094 = some suffix3127 := by decide +kernel

private theorem ok_root_8_11_0_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.l suffix3127 = some suffix3146 := by decide +kernel

private theorem ok_root_8_11_0_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.l T5_0.r.r suffix3146 = some suffix3171 := by decide +kernel

private theorem ok_root_8_11_0_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.l suffix3171 = some suffix3172 := by decide +kernel

private theorem ok_root_8_11_0_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.r T5_0.r.r suffix3172 = some suffix3173 := by decide +kernel

private theorem ok_root_8_11_0_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.l suffix3173 = some suffix3174 := by decide +kernel

private theorem ok_root_8_11_0_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.l T5_0.r.r suffix3174 = some suffix3175 := by decide +kernel

private theorem ok_root_8_11_0_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.l suffix3175 = some suffix3176 := by decide +kernel

private theorem ok_root_8_11_0_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.r T5_0.r.r suffix3176 = some suffix3177 := by decide +kernel

private theorem ok_root_8_11_0_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.l suffix3177 = some suffix3208 := by decide +kernel

private theorem ok_root_8_11_0_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.l T5_0.r.r suffix3208 = some suffix3241 := by decide +kernel

private theorem ok_root_8_11_0_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.l suffix3241 = some suffix3258 := by decide +kernel

private theorem ok_root_8_11_0_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.r T5_0.r.r suffix3258 = some suffix3291 := by decide +kernel

private theorem ok_root_8_11_0_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.l suffix3291 = some suffix3323 := by decide +kernel

private theorem ok_root_8_11_0_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.l T5_0.r.r suffix3323 = some suffix3356 := by decide +kernel

private theorem ok_root_8_11_0_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.l suffix3356 = some suffix3387 := by decide +kernel

private theorem ok_root_8_11_0_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.r T5_0.r.r suffix3387 = some suffix3420 := by decide +kernel

private theorem ok_root_8_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.r T3_8.r T4_11.r T5_0.r suffix2603 = some suffix3420 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.r T4_11.r T5_0.r suffix2604 = some suffix3420
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_8_11_0_b15_b0
            · exact ok_root_8_11_0_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
            · exact ok_root_8_11_0_b15_b2
            · exact ok_root_8_11_0_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_8_11_0_b15_b4
            · exact ok_root_8_11_0_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_8_11_0_b15_b6
            · exact ok_root_8_11_0_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
            · exact ok_root_8_11_0_b15_b8
            · exact ok_root_8_11_0_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_8_11_0_b15_b10
            · exact ok_root_8_11_0_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_8_11_0_b15_b12
            · exact ok_root_8_11_0_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
            · exact ok_root_8_11_0_b15_b14
            · exact ok_root_8_11_0_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3177)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3146)
            · exact ok_root_8_11_0_b15_b16
            · exact ok_root_8_11_0_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_8_11_0_b15_b18
            · exact ok_root_8_11_0_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3174)
            · exact ok_root_8_11_0_b15_b20
            · exact ok_root_8_11_0_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
            · exact ok_root_8_11_0_b15_b22
            · exact ok_root_8_11_0_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3208)
            · exact ok_root_8_11_0_b15_b24
            · exact ok_root_8_11_0_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
            · exact ok_root_8_11_0_b15_b26
            · exact ok_root_8_11_0_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
            · exact ok_root_8_11_0_b15_b28
            · exact ok_root_8_11_0_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
            · exact ok_root_8_11_0_b15_b30
            · exact ok_root_8_11_0_b15_b31

private theorem ok_root_8_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.l T3_8.l T4_11.l T5_0.l suffix3420 = some suffix3420 := by decide +kernel

private theorem ok_root_8_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.l T3_8.l T4_11.l T5_0.r suffix3420 = some suffix3421 := by decide +kernel

private theorem ok_root_8_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.l T3_8.l T4_11.r T5_0.l suffix3421 = some suffix3421 := by decide +kernel

private theorem ok_root_8_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.l T3_8.l T4_11.r T5_0.r suffix3421 = some suffix3422 := by decide +kernel

private theorem ok_root_8_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.l T3_8.r T4_11.l T5_0.l suffix3422 = some suffix3422 := by decide +kernel

private theorem ok_root_8_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.l T3_8.r T4_11.l T5_0.r suffix3422 = some suffix3422 := by decide +kernel

private theorem ok_root_8_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.l T3_8.r T4_11.r T5_0.l suffix3422 = some suffix3422 := by decide +kernel

private theorem ok_root_8_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.l T3_8.r T4_11.r T5_0.r suffix3422 = some suffix3423 := by decide +kernel

private theorem ok_root_8_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.r T3_8.l T4_11.l T5_0.l suffix3423 = some suffix3424 := by decide +kernel

private theorem ok_root_8_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.r T3_8.l T4_11.l T5_0.r suffix3424 = some suffix3427 := by decide +kernel

private theorem ok_root_8_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.r T3_8.l T4_11.r T5_0.l suffix3427 = some suffix3427 := by decide +kernel

private theorem ok_root_8_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.r T3_8.l T4_11.r T5_0.r suffix3427 = some suffix3432 := by decide +kernel

private theorem ok_root_8_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.r T3_8.r T4_11.l T5_0.l suffix3432 = some suffix3434 := by decide +kernel

private theorem ok_root_8_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.r T3_8.r T4_11.l T5_0.r suffix3434 = some suffix3439 := by decide +kernel

private theorem ok_root_8_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.r T3_8.r T4_11.r T5_0.l suffix3439 = some suffix3442 := by decide +kernel

private theorem ok_root_8_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.r T3_8.r T4_11.r T5_0.r suffix3442 = some suffix3455 := by decide +kernel

private theorem ok_root_8_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_11.v).add T5_0.v) T1_9 T2_3 T3_8 T4_11 T5_0 suffix1080 = some suffix3455 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_3 T3_8 T4_11 T5_0 suffix1081 = some suffix3455
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1299)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
            · exact ok_root_8_11_0_b0
            · exact ok_root_8_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1182)
            · exact ok_root_8_11_0_b2
            · exact ok_root_8_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
            · exact ok_root_8_11_0_b4
            · exact ok_root_8_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
            · exact ok_root_8_11_0_b6
            · exact ok_root_8_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1406)
            · exact ok_root_8_11_0_b8
            · exact ok_root_8_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
            · exact ok_root_8_11_0_b10
            · exact ok_root_8_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2169)
            · exact ok_root_8_11_0_b12
            · exact ok_root_8_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
            · exact ok_root_8_11_0_b14
            · exact ok_root_8_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
            · exact ok_root_8_11_0_b16
            · exact ok_root_8_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3421)
            · exact ok_root_8_11_0_b18
            · exact ok_root_8_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
            · exact ok_root_8_11_0_b20
            · exact ok_root_8_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
            · exact ok_root_8_11_0_b22
            · exact ok_root_8_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3424)
            · exact ok_root_8_11_0_b24
            · exact ok_root_8_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3427)
            · exact ok_root_8_11_0_b26
            · exact ok_root_8_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
            · exact ok_root_8_11_0_b28
            · exact ok_root_8_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_8_11_0_b30
            · exact ok_root_8_11_0_b31

private theorem ok_root_8_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_1.l suffix3456 = some suffix3459 := by decide +kernel

private theorem ok_root_8_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_11.l T5_1.r suffix3459 = some suffix3459 := by decide +kernel

private theorem ok_root_8_11_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_1.l suffix3459 = some suffix3471 := by decide +kernel

private theorem ok_root_8_11_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_11.r T5_1.r suffix3471 = some suffix3472 := by decide +kernel

private theorem ok_root_8_11_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_1.l suffix3472 = some suffix3473 := by decide +kernel

private theorem ok_root_8_11_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_11.l T5_1.r suffix3473 = some suffix3473 := by decide +kernel

private theorem ok_root_8_11_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_1.l suffix3473 = some suffix3486 := by decide +kernel

private theorem ok_root_8_11_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_11.r T5_1.r suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_8_11_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_1.l suffix3487 = some suffix3499 := by decide +kernel

private theorem ok_root_8_11_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_11.l T5_1.r suffix3499 = some suffix3500 := by decide +kernel

private theorem ok_root_8_11_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_11.r T5_1.l suffix3500 = some suffix3603 := by decide +kernel

private theorem ok_root_8_11_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_11.r T5_1.r suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_8_11_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_11.l T5_1.l suffix3604 = some suffix3617 := by decide +kernel

private theorem ok_root_8_11_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_11.l T5_1.r suffix3617 = some suffix3618 := by decide +kernel

private theorem ok_root_8_11_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l suffix3619 = some suffix3652 := by decide +kernel

private theorem ok_root_8_11_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_8_11_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l suffix3653 = some suffix3686 := by decide +kernel

private theorem ok_root_8_11_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r suffix3686 = some suffix3687 := by decide +kernel

private theorem ok_root_8_11_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l suffix3687 = some suffix3714 := by decide +kernel

private theorem ok_root_8_11_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r suffix3714 = some suffix3715 := by decide +kernel

private theorem ok_root_8_11_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l suffix3715 = some suffix3748 := by decide +kernel

private theorem ok_root_8_11_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r suffix3748 = some suffix3749 := by decide +kernel

private theorem ok_root_8_11_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l suffix3749 = some suffix3782 := by decide +kernel

private theorem ok_root_8_11_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r suffix3782 = some suffix3783 := by decide +kernel

private theorem ok_root_8_11_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l suffix3783 = some suffix3816 := by decide +kernel

private theorem ok_root_8_11_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r suffix3816 = some suffix3846 := by decide +kernel

private theorem ok_root_8_11_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l suffix3846 = some suffix3879 := by decide +kernel

private theorem ok_root_8_11_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r suffix3879 = some suffix3880 := by decide +kernel

private theorem ok_root_8_11_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l suffix3880 = some suffix3913 := by decide +kernel

private theorem ok_root_8_11_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r suffix3913 = some suffix3946 := by decide +kernel

private theorem ok_root_8_11_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l suffix3946 = some suffix3947 := by decide +kernel

private theorem ok_root_8_11_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r suffix3947 = some suffix3948 := by decide +kernel

private theorem ok_root_8_11_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l suffix3948 = some suffix3949 := by decide +kernel

private theorem ok_root_8_11_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r suffix3949 = some suffix3950 := by decide +kernel

private theorem ok_root_8_11_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l suffix3950 = some suffix3951 := by decide +kernel

private theorem ok_root_8_11_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r suffix3951 = some suffix3952 := by decide +kernel

private theorem ok_root_8_11_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l suffix3952 = some suffix3953 := by decide +kernel

private theorem ok_root_8_11_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r suffix3953 = some suffix3954 := by decide +kernel

private theorem ok_root_8_11_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l suffix3954 = some suffix3955 := by decide +kernel

private theorem ok_root_8_11_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r suffix3955 = some suffix3956 := by decide +kernel

private theorem ok_root_8_11_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l suffix3956 = some suffix3986 := by decide +kernel

private theorem ok_root_8_11_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r suffix3986 = some suffix3987 := by decide +kernel

private theorem ok_root_8_11_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l suffix3987 = some suffix3988 := by decide +kernel

private theorem ok_root_8_11_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r suffix3988 = some suffix3989 := by decide +kernel

private theorem ok_root_8_11_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l suffix3989 = some suffix4022 := by decide +kernel

private theorem ok_root_8_11_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r suffix4022 = some suffix4023 := by decide +kernel

private theorem ok_root_8_11_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_11.r T5_1.l suffix3618 = some suffix4023 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.r T4_11.r T5_1.l suffix3619 = some suffix4023
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3946)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
            · exact ok_root_8_11_1_b14_b0
            · exact ok_root_8_11_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3686)
            · exact ok_root_8_11_1_b14_b2
            · exact ok_root_8_11_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3714)
            · exact ok_root_8_11_1_b14_b4
            · exact ok_root_8_11_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
            · exact ok_root_8_11_1_b14_b6
            · exact ok_root_8_11_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
            · exact ok_root_8_11_1_b14_b8
            · exact ok_root_8_11_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
            · exact ok_root_8_11_1_b14_b10
            · exact ok_root_8_11_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3879)
            · exact ok_root_8_11_1_b14_b12
            · exact ok_root_8_11_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
            · exact ok_root_8_11_1_b14_b14
            · exact ok_root_8_11_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3947)
            · exact ok_root_8_11_1_b14_b16
            · exact ok_root_8_11_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3949)
            · exact ok_root_8_11_1_b14_b18
            · exact ok_root_8_11_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3951)
            · exact ok_root_8_11_1_b14_b20
            · exact ok_root_8_11_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3953)
            · exact ok_root_8_11_1_b14_b22
            · exact ok_root_8_11_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3955)
            · exact ok_root_8_11_1_b14_b24
            · exact ok_root_8_11_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3986)
            · exact ok_root_8_11_1_b14_b26
            · exact ok_root_8_11_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3988)
            · exact ok_root_8_11_1_b14_b28
            · exact ok_root_8_11_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
            · exact ok_root_8_11_1_b14_b30
            · exact ok_root_8_11_1_b14_b31

private theorem ok_root_8_11_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_11.r T5_1.r suffix4023 = some suffix4032 := by decide +kernel

private theorem ok_root_8_11_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_11.l T5_1.l suffix4032 = some suffix4032 := by decide +kernel

private theorem ok_root_8_11_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_11.l T5_1.r suffix4032 = some suffix4032 := by decide +kernel

private theorem ok_root_8_11_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_11.r T5_1.l suffix4032 = some suffix4033 := by decide +kernel

private theorem ok_root_8_11_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_11.r T5_1.r suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_8_11_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_11.l T5_1.l suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_8_11_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_11.l T5_1.r suffix4033 = some suffix4033 := by decide +kernel

private theorem ok_root_8_11_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_11.r T5_1.l suffix4033 = some suffix4034 := by decide +kernel

private theorem ok_root_8_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_11.r T5_1.r suffix4034 = some suffix4034 := by decide +kernel

private theorem ok_root_8_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_11.l T5_1.l suffix4034 = some suffix4035 := by decide +kernel

private theorem ok_root_8_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_11.l T5_1.r suffix4035 = some suffix4035 := by decide +kernel

private theorem ok_root_8_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_11.r T5_1.l suffix4035 = some suffix4038 := by decide +kernel

private theorem ok_root_8_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_11.r T5_1.r suffix4038 = some suffix4038 := by decide +kernel

private theorem ok_root_8_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_11.l T5_1.l suffix4038 = some suffix4039 := by decide +kernel

private theorem ok_root_8_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_11.l T5_1.r suffix4039 = some suffix4039 := by decide +kernel

private theorem ok_root_8_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_11.r T5_1.l suffix4039 = some suffix4048 := by decide +kernel

private theorem ok_root_8_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_11.r T5_1.r suffix4048 = some suffix4049 := by decide +kernel

private theorem ok_root_8_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_11.v).add T5_1.v) T1_9 T2_3 T3_8 T4_11 T5_1 suffix3455 = some suffix4049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_3 T3_8 T4_11 T5_1 suffix3456 = some suffix4049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3459)
            · exact ok_root_8_11_1_b0
            · exact ok_root_8_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
            · exact ok_root_8_11_1_b2
            · exact ok_root_8_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
            · exact ok_root_8_11_1_b4
            · exact ok_root_8_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
            · exact ok_root_8_11_1_b6
            · exact ok_root_8_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
            · exact ok_root_8_11_1_b8
            · exact ok_root_8_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
            · exact ok_root_8_11_1_b10
            · exact ok_root_8_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
            · exact ok_root_8_11_1_b12
            · exact ok_root_8_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_8_11_1_b14
            · exact ok_root_8_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
            · exact ok_root_8_11_1_b16
            · exact ok_root_8_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_8_11_1_b18
            · exact ok_root_8_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_8_11_1_b20
            · exact ok_root_8_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
            · exact ok_root_8_11_1_b22
            · exact ok_root_8_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_8_11_1_b24
            · exact ok_root_8_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_8_11_1_b26
            · exact ok_root_8_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
            · exact ok_root_8_11_1_b28
            · exact ok_root_8_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
            · exact ok_root_8_11_1_b30
            · exact ok_root_8_11_1_b31

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix4049 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_4 : run_root_8_11 T5_4 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix4050 = some suffix4050 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix4050 = some suffix4055 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1080 = some suffix4055 := by
  have h12 : allH [] run_root_8_11 suffix4055 = some suffix4055 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix453 = some suffix4055 := by
  have h12 : allH [] run_root_8 suffix4055 = some suffix4055 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_3.v).add T3_9.v).add v.v) T1_9 T2_3 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_9.v).add T4_0.v).add v.v) T1_9 T2_3 T3_9 T4_0 v

private theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix4055 = some suffix4263 := by decide +kernel

private theorem ok_root_9_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_9.l T4_0.l T5_1.l suffix4264 = some suffix4265 := by decide +kernel

private theorem ok_root_9_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_9.l T4_0.l T5_1.r suffix4265 = some suffix4266 := by decide +kernel

private theorem ok_root_9_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_9.l T4_0.r T5_1.l suffix4266 = some suffix4267 := by decide +kernel

private theorem ok_root_9_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_9.l T4_0.r T5_1.r suffix4267 = some suffix4268 := by decide +kernel

private theorem ok_root_9_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_9.r T4_0.l T5_1.l suffix4268 = some suffix4268 := by decide +kernel

private theorem ok_root_9_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_9.r T4_0.l T5_1.r suffix4268 = some suffix4268 := by decide +kernel

private theorem ok_root_9_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_9.r T4_0.r T5_1.l suffix4268 = some suffix4268 := by decide +kernel

private theorem ok_root_9_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_9.r T4_0.r T5_1.r suffix4268 = some suffix4268 := by decide +kernel

private theorem ok_root_9_0_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix4269 = some suffix4270 := by decide +kernel

private theorem ok_root_9_0_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix4270 = some suffix4271 := by decide +kernel

private theorem ok_root_9_0_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix4271 = some suffix4272 := by decide +kernel

private theorem ok_root_9_0_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix4272 = some suffix4273 := by decide +kernel

private theorem ok_root_9_0_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix4273 = some suffix4274 := by decide +kernel

private theorem ok_root_9_0_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix4274 = some suffix4275 := by decide +kernel

private theorem ok_root_9_0_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix4275 = some suffix4276 := by decide +kernel

private theorem ok_root_9_0_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix4276 = some suffix4277 := by decide +kernel

private theorem ok_root_9_0_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix4277 = some suffix4310 := by decide +kernel

private theorem ok_root_9_0_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix4310 = some suffix4343 := by decide +kernel

private theorem ok_root_9_0_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix4343 = some suffix4376 := by decide +kernel

private theorem ok_root_9_0_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix4376 = some suffix4409 := by decide +kernel

private theorem ok_root_9_0_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix4409 = some suffix4442 := by decide +kernel

private theorem ok_root_9_0_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix4442 = some suffix4473 := by decide +kernel

private theorem ok_root_9_0_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix4473 = some suffix4506 := by decide +kernel

private theorem ok_root_9_0_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix4506 = some suffix4539 := by decide +kernel

private theorem ok_root_9_0_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.l suffix4539 = some suffix4540 := by decide +kernel

private theorem ok_root_9_0_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_0.l.l T5_1.l.r suffix4540 = some suffix4541 := by decide +kernel

private theorem ok_root_9_0_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.l suffix4541 = some suffix4542 := by decide +kernel

private theorem ok_root_9_0_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_0.l.r T5_1.l.r suffix4542 = some suffix4543 := by decide +kernel

private theorem ok_root_9_0_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.l suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_9_0_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_0.l.l T5_1.l.r suffix4544 = some suffix4544 := by decide +kernel

private theorem ok_root_9_0_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.l suffix4544 = some suffix4545 := by decide +kernel

private theorem ok_root_9_0_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_0.l.r T5_1.l.r suffix4545 = some suffix4546 := by decide +kernel

private theorem ok_root_9_0_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.l suffix4546 = some suffix4579 := by decide +kernel

private theorem ok_root_9_0_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_0.l.l T5_1.l.r suffix4579 = some suffix4580 := by decide +kernel

private theorem ok_root_9_0_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.l suffix4580 = some suffix4581 := by decide +kernel

private theorem ok_root_9_0_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_0.l.r T5_1.l.r suffix4581 = some suffix4582 := by decide +kernel

private theorem ok_root_9_0_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.l suffix4582 = some suffix4583 := by decide +kernel

private theorem ok_root_9_0_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_0.l.l T5_1.l.r suffix4583 = some suffix4584 := by decide +kernel

private theorem ok_root_9_0_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.l suffix4584 = some suffix4585 := by decide +kernel

private theorem ok_root_9_0_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_0.l.r T5_1.l.r suffix4585 = some suffix4586 := by decide +kernel

private theorem ok_root_9_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_9.l T4_0.l T5_1.l suffix4268 = some suffix4586 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_9.l T4_0.l T5_1.l suffix4269 = some suffix4586
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4539)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
            · exact ok_root_9_0_1_b8_b0
            · exact ok_root_9_0_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
            · exact ok_root_9_0_1_b8_b2
            · exact ok_root_9_0_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4274)
            · exact ok_root_9_0_1_b8_b4
            · exact ok_root_9_0_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_9_0_1_b8_b6
            · exact ok_root_9_0_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4310)
            · exact ok_root_9_0_1_b8_b8
            · exact ok_root_9_0_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_9_0_1_b8_b10
            · exact ok_root_9_0_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4442)
            · exact ok_root_9_0_1_b8_b12
            · exact ok_root_9_0_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
            · exact ok_root_9_0_1_b8_b14
            · exact ok_root_9_0_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
            · exact ok_root_9_0_1_b8_b16
            · exact ok_root_9_0_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_9_0_1_b8_b18
            · exact ok_root_9_0_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
            · exact ok_root_9_0_1_b8_b20
            · exact ok_root_9_0_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_9_0_1_b8_b22
            · exact ok_root_9_0_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4579)
            · exact ok_root_9_0_1_b8_b24
            · exact ok_root_9_0_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
            · exact ok_root_9_0_1_b8_b26
            · exact ok_root_9_0_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4583)
            · exact ok_root_9_0_1_b8_b28
            · exact ok_root_9_0_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
            · exact ok_root_9_0_1_b8_b30
            · exact ok_root_9_0_1_b8_b31

private theorem ok_root_9_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_9.l T4_0.l T5_1.r suffix4586 = some suffix4630 := by decide +kernel

private theorem ok_root_9_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_9.l T4_0.r T5_1.l suffix4630 = some suffix4753 := by decide +kernel

private theorem ok_root_9_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_9.l T4_0.r T5_1.r suffix4753 = some suffix4796 := by decide +kernel

private theorem ok_root_9_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_9.r T4_0.l T5_1.l suffix4796 = some suffix4832 := by decide +kernel

private theorem ok_root_9_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_9.r T4_0.l T5_1.r suffix4832 = some suffix4836 := by decide +kernel

private theorem ok_root_9_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_9.r T4_0.r T5_1.l suffix4836 = some suffix4869 := by decide +kernel

private theorem ok_root_9_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_9.r T4_0.r T5_1.r suffix4869 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_9.l T4_0.l T5_1.l suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_9.l T4_0.l T5_1.r suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_9.l T4_0.r T5_1.l suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_9.l T4_0.r T5_1.r suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_9.r T4_0.l T5_1.l suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_9.r T4_0.l T5_1.r suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_9.r T4_0.r T5_1.l suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_9.r T4_0.r T5_1.r suffix4876 = some suffix4876 := by decide +kernel

private theorem ok_root_9_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_9.l T4_0.l T5_1.l suffix4876 = some suffix4885 := by decide +kernel

private theorem ok_root_9_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_9.l T4_0.l T5_1.r suffix4885 = some suffix4886 := by decide +kernel

private theorem ok_root_9_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_9.l T4_0.r T5_1.l suffix4886 = some suffix4887 := by decide +kernel

private theorem ok_root_9_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_9.l T4_0.r T5_1.r suffix4887 = some suffix4888 := by decide +kernel

private theorem ok_root_9_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_9.r T4_0.l T5_1.l suffix4888 = some suffix4889 := by decide +kernel

private theorem ok_root_9_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_9.r T4_0.l T5_1.r suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_9_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_9.r T4_0.r T5_1.l suffix4889 = some suffix4890 := by decide +kernel

private theorem ok_root_9_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_9.r T4_0.r T5_1.r suffix4890 = some suffix4891 := by decide +kernel

private theorem ok_root_9_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_9.v).add T4_0.v).add T5_1.v) T1_9 T2_3 T3_9 T4_0 T5_1 suffix4263 = some suffix4891 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_3 T3_9 T4_0 T5_1 suffix4264 = some suffix4891
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
            · exact ok_root_9_0_1_b0
            · exact ok_root_9_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4267)
            · exact ok_root_9_0_1_b2
            · exact ok_root_9_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_9_0_1_b4
            · exact ok_root_9_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_9_0_1_b6
            · exact ok_root_9_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_9_0_1_b8
            · exact ok_root_9_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
            · exact ok_root_9_0_1_b10
            · exact ok_root_9_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4832)
            · exact ok_root_9_0_1_b12
            · exact ok_root_9_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
            · exact ok_root_9_0_1_b14
            · exact ok_root_9_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
            · exact ok_root_9_0_1_b16
            · exact ok_root_9_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
            · exact ok_root_9_0_1_b18
            · exact ok_root_9_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
            · exact ok_root_9_0_1_b20
            · exact ok_root_9_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
            · exact ok_root_9_0_1_b22
            · exact ok_root_9_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_9_0_1_b24
            · exact ok_root_9_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4887)
            · exact ok_root_9_0_1_b26
            · exact ok_root_9_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
            · exact ok_root_9_0_1_b28
            · exact ok_root_9_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_9_0_1_b30
            · exact ok_root_9_0_1_b31

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix4891 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_4 : run_root_9_0 T5_4 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_5 : run_root_9_0 T5_5 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix4055 = some suffix4895 := by
  have h12 : allH [] run_root_9_0 suffix4895 = some suffix4895 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4895 = some suffix4903 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4903 = some suffix4903 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4903 = some suffix4905 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_9.v).add T4_11.v).add v.v) T1_9 T2_3 T3_9 T4_11 v

private theorem ok_root_9_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_9.l T4_11.l T5_0.l suffix4906 = some suffix4906 := by decide +kernel

private theorem ok_root_9_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_9.l T4_11.l T5_0.r suffix4906 = some suffix4906 := by decide +kernel

private theorem ok_root_9_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_9.l T4_11.r T5_0.l suffix4906 = some suffix4906 := by decide +kernel

private theorem ok_root_9_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_9.l T4_11.r T5_0.r suffix4906 = some suffix4909 := by decide +kernel

private theorem ok_root_9_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.l T3_9.r T4_11.l T5_0.l suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_9_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.l T3_9.r T4_11.l T5_0.r suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_9_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.l T3_9.r T4_11.r T5_0.l suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_9_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.l T3_9.r T4_11.r T5_0.r suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_9_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.r T3_9.l T4_11.l T5_0.l suffix4909 = some suffix4914 := by decide +kernel

private theorem ok_root_9_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.r T3_9.l T4_11.l T5_0.r suffix4914 = some suffix4923 := by decide +kernel

private theorem ok_root_9_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.r T3_9.l T4_11.r T5_0.l suffix4923 = some suffix4933 := by decide +kernel

private theorem ok_root_9_11_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix4934 = some suffix4935 := by decide +kernel

private theorem ok_root_9_11_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix4935 = some suffix4936 := by decide +kernel

private theorem ok_root_9_11_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix4936 = some suffix4937 := by decide +kernel

private theorem ok_root_9_11_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix4937 = some suffix4938 := by decide +kernel

private theorem ok_root_9_11_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix4938 = some suffix4939 := by decide +kernel

private theorem ok_root_9_11_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix4939 = some suffix4940 := by decide +kernel

private theorem ok_root_9_11_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix4940 = some suffix4941 := by decide +kernel

private theorem ok_root_9_11_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix4941 = some suffix4942 := by decide +kernel

private theorem ok_root_9_11_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix4942 = some suffix4975 := by decide +kernel

private theorem ok_root_9_11_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix4975 = some suffix5008 := by decide +kernel

private theorem ok_root_9_11_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix5008 = some suffix5041 := by decide +kernel

private theorem ok_root_9_11_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix5041 = some suffix5074 := by decide +kernel

private theorem ok_root_9_11_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix5074 = some suffix5075 := by decide +kernel

private theorem ok_root_9_11_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix5075 = some suffix5076 := by decide +kernel

private theorem ok_root_9_11_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix5076 = some suffix5077 := by decide +kernel

private theorem ok_root_9_11_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix5077 = some suffix5108 := by decide +kernel

private theorem ok_root_9_11_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix5108 = some suffix5109 := by decide +kernel

private theorem ok_root_9_11_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix5109 = some suffix5110 := by decide +kernel

private theorem ok_root_9_11_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix5110 = some suffix5111 := by decide +kernel

private theorem ok_root_9_11_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix5111 = some suffix5112 := by decide +kernel

private theorem ok_root_9_11_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix5112 = some suffix5112 := by decide +kernel

private theorem ok_root_9_11_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix5112 = some suffix5112 := by decide +kernel

private theorem ok_root_9_11_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix5112 = some suffix5112 := by decide +kernel

private theorem ok_root_9_11_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix5112 = some suffix5112 := by decide +kernel

private theorem ok_root_9_11_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix5112 = some suffix5132 := by decide +kernel

private theorem ok_root_9_11_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix5132 = some suffix5133 := by decide +kernel

private theorem ok_root_9_11_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix5133 = some suffix5156 := by decide +kernel

private theorem ok_root_9_11_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix5156 = some suffix5189 := by decide +kernel

private theorem ok_root_9_11_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix5189 = some suffix5190 := by decide +kernel

private theorem ok_root_9_11_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix5190 = some suffix5191 := by decide +kernel

private theorem ok_root_9_11_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix5191 = some suffix5192 := by decide +kernel

private theorem ok_root_9_11_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_3.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix5192 = some suffix5193 := by decide +kernel

private theorem ok_root_9_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.r T3_9.l T4_11.r T5_0.r suffix4933 = some suffix5193 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_9.l T4_11.r T5_0.r suffix4934 = some suffix5193
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
            · exact ok_root_9_11_0_b11_b0
            · exact ok_root_9_11_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
            · exact ok_root_9_11_0_b11_b2
            · exact ok_root_9_11_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
            · exact ok_root_9_11_0_b11_b4
            · exact ok_root_9_11_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4941)
            · exact ok_root_9_11_0_b11_b6
            · exact ok_root_9_11_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_9_11_0_b11_b8
            · exact ok_root_9_11_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
            · exact ok_root_9_11_0_b11_b10
            · exact ok_root_9_11_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
            · exact ok_root_9_11_0_b11_b12
            · exact ok_root_9_11_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_9_11_0_b11_b14
            · exact ok_root_9_11_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
            · exact ok_root_9_11_0_b11_b16
            · exact ok_root_9_11_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5111)
            · exact ok_root_9_11_0_b11_b18
            · exact ok_root_9_11_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
            · exact ok_root_9_11_0_b11_b20
            · exact ok_root_9_11_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
            · exact ok_root_9_11_0_b11_b22
            · exact ok_root_9_11_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5132)
            · exact ok_root_9_11_0_b11_b24
            · exact ok_root_9_11_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
            · exact ok_root_9_11_0_b11_b26
            · exact ok_root_9_11_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
            · exact ok_root_9_11_0_b11_b28
            · exact ok_root_9_11_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5192)
            · exact ok_root_9_11_0_b11_b30
            · exact ok_root_9_11_0_b11_b31

private theorem ok_root_9_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_3.r T3_9.r T4_11.l T5_0.l suffix5193 = some suffix5193 := by decide +kernel

private theorem ok_root_9_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_3.r T3_9.r T4_11.l T5_0.r suffix5193 = some suffix5193 := by decide +kernel

private theorem ok_root_9_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_3.r T3_9.r T4_11.r T5_0.l suffix5193 = some suffix5194 := by decide +kernel

private theorem ok_root_9_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_3.r T3_9.r T4_11.r T5_0.r suffix5194 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.l T3_9.l T4_11.l T5_0.l suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.l T3_9.l T4_11.l T5_0.r suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.l T3_9.l T4_11.r T5_0.l suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.l T3_9.l T4_11.r T5_0.r suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.l T3_9.r T4_11.l T5_0.l suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.l T3_9.r T4_11.l T5_0.r suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.l T3_9.r T4_11.r T5_0.l suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.l T3_9.r T4_11.r T5_0.r suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.r T3_9.l T4_11.l T5_0.l suffix5198 = some suffix5198 := by decide +kernel

private theorem ok_root_9_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.r T3_9.l T4_11.l T5_0.r suffix5198 = some suffix5199 := by decide +kernel

private theorem ok_root_9_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.r T3_9.l T4_11.r T5_0.l suffix5199 = some suffix5200 := by decide +kernel

private theorem ok_root_9_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.r T3_9.l T4_11.r T5_0.r suffix5200 = some suffix5206 := by decide +kernel

private theorem ok_root_9_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_3.r T3_9.r T4_11.l T5_0.l suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_9_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_3.r T3_9.r T4_11.l T5_0.r suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_9_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_3.r T3_9.r T4_11.r T5_0.l suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_9_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_3.r T3_9.r T4_11.r T5_0.r suffix5206 = some suffix5206 := by decide +kernel

private theorem ok_root_9_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_9.v).add T4_11.v).add T5_0.v) T1_9 T2_3 T3_9 T4_11 T5_0 suffix4905 = some suffix5206 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_3 T3_9 T4_11 T5_0 suffix4906 = some suffix5206
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4906)
            · exact ok_root_9_11_0_b0
            · exact ok_root_9_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4906)
            · exact ok_root_9_11_0_b2
            · exact ok_root_9_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_9_11_0_b4
            · exact ok_root_9_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_9_11_0_b6
            · exact ok_root_9_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
            · exact ok_root_9_11_0_b8
            · exact ok_root_9_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
            · exact ok_root_9_11_0_b10
            · exact ok_root_9_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
            · exact ok_root_9_11_0_b12
            · exact ok_root_9_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
            · exact ok_root_9_11_0_b14
            · exact ok_root_9_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_9_11_0_b16
            · exact ok_root_9_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_9_11_0_b18
            · exact ok_root_9_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_9_11_0_b20
            · exact ok_root_9_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_9_11_0_b22
            · exact ok_root_9_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_9_11_0_b24
            · exact ok_root_9_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
            · exact ok_root_9_11_0_b26
            · exact ok_root_9_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
            · exact ok_root_9_11_0_b28
            · exact ok_root_9_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
            · exact ok_root_9_11_0_b30
            · exact ok_root_9_11_0_b31

private theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix5206 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_4 : run_root_9_11 T5_4 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix5328 = some suffix5328 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix5328 = some suffix5329 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4905 = some suffix5329 := by
  have h12 : allH [] run_root_9_11 suffix5329 = some suffix5329 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

private theorem ok_root_9 : run_root T3_9 suffix4055 = some suffix5329 := by
  have h12 : allH [] run_root_9 suffix5329 = some suffix5329 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix5329 = some suffix5340 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5340 = some suffix5345 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_3.v) T1_9 T2_3 L3 L4 L5 suffix0 = some suffix5345 := by
  have h12 : allH [] run_root suffix5345 = some suffix5345 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_3 L3 L4 L5 hs_9_3 = true := by
  rw [Replay09_03.original]
  exact Replay09_03.checked
#print axioms sub2_9_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
