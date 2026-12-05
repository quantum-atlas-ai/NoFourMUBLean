import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_7.v).add T5_10.v) T1_10 T2_7 T3_2 T4_7 T5_10 suffix285 = some suffix4499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_7 T5_10 suffix286 = some suffix4499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix313)
            · exact ok_root_2_7_10_b0
            · exact ok_root_2_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_2_7_10_b2
            · exact ok_root_2_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_2_7_10_b4
            · exact ok_root_2_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
            · exact ok_root_2_7_10_b6
            · exact ok_root_2_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_7_10_b8
            · exact ok_root_2_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
            · exact ok_root_2_7_10_b10
            · exact ok_root_2_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
            · exact ok_root_2_7_10_b12
            · exact ok_root_2_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_2_7_10_b14
            · exact ok_root_2_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_7_10_b16
            · exact ok_root_2_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_2_7_10_b18
            · exact ok_root_2_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_2_7_10_b20
            · exact ok_root_2_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
            · exact ok_root_2_7_10_b22
            · exact ok_root_2_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
            · exact ok_root_2_7_10_b24
            · exact ok_root_2_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_2_7_10_b26
            · exact ok_root_2_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
            · exact ok_root_2_7_10_b28
            · exact ok_root_2_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_2_7_10_b30
            · exact ok_root_2_7_10_b31

theorem ok_root_2_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_11.l suffix4500 = some suffix4507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_11.l ([0, 2940126541146993006, 3291054952286978054, 2804259557751615494, 3227411782630924294, 2785057261532223362, 4005725433571569854] ++ tail) = some tail from by
      intro tail
      rfl) suffix4507
  | decide +kernel

theorem ok_root_2_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_11.r suffix4507 = some suffix4507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4507
  | decide +kernel

theorem ok_root_2_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_11.l suffix4507 = some suffix4614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_11.l ([0, 1941048213352559794, 17, 2823752937234817118, 2094169934511375358, 2985038391391269978, 5, 1229480914502546522, 1877226677554123646, 2107683227031778850, 891711053431174970, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3083622496354443270, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 2076156991068979654, 2430913451573384722, 5, 5, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3510259843946517562, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3237334706529768782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4614
  | decide +kernel

theorem ok_root_2_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_11.r suffix4614 = some suffix4615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_11.r ([2615605128668910582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4615
  | decide +kernel

theorem ok_root_2_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_11.l suffix4615 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_11.l ([0, 1, 3744999683598999558] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

theorem ok_root_2_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_11.r suffix4618 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

theorem ok_root_2_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_11.l suffix4618 = some suffix4757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_11.l ([0, 3147370115446833158, 2760666996908687606, 3129540031097069574, 3485095626794303686, 2841335966417265518, 3408780818297786862, 3502925409977253894, 3138327250984804846, 3656223616264855566, 3074873510735642630, 1, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 4408916846846873606, 1, 3057140093256720390, 3254890012368052230, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 4024012183784841222, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3466444318089519110, 3736054039467720710, 0, 179, 179, 179, 3129152925636034982, 179, 179, 179, 179, 179, 79, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 79, 179, 0, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix4757
  | decide +kernel

theorem ok_root_2_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_11.r suffix4757 = some suffix4759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_11.r ([0, 4294290292347711494] ++ tail) = some tail from by
      intro tail
      rfl) suffix4759
  | decide +kernel

theorem ok_root_2_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_11.l suffix4759 = some suffix4763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_11.l ([0, 5, 3536665217259804442, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4763
  | decide +kernel

theorem ok_root_2_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_11.r suffix4763 = some suffix4763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4763
  | decide +kernel

theorem ok_root_2_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_11.l suffix4763 = some suffix4770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_11.l ([0, 2875462500910897282, 5, 2128691408872151514, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4770
  | decide +kernel

theorem ok_root_2_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_11.r suffix4770 = some suffix4770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4770
  | decide +kernel

theorem ok_root_2_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_11.l suffix4770 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_11.l ([3915917306634883190] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_2_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_11.r suffix4771 = some suffix4771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4771
  | decide +kernel

theorem ok_root_2_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_11.l suffix4771 = some suffix4854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_11.l ([0, 3475310471597962418, 3021031445692503554, 3673767424007094758, 3210103370313868262, 3389935094508238338, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 4302026353818997994, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 39, 179, 39, 179, 39, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 4042684653584949254, 4608899104164233350, 3453244973793223238, 4348454928915558806, 3483069763666581538, 5, 2911789592208218450, 5, 3924843885058921578, 4526871697206441410, 3475081661510235626, 4077245744346568474] ++ tail) = some tail from by
      intro tail
      rfl) suffix4854
  | decide +kernel

theorem ok_root_2_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_11.r suffix4854 = some suffix4857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_11.r ([0, 5, 4608407227043836678] ++ tail) = some tail from by
      intro tail
      rfl) suffix4857
  | decide +kernel

theorem ok_root_2_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_11.l suffix4857 = some suffix4896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_11.l ([0, 3270712838961422870, 2556667997385998774, 3250015077722877958, 3396030776952354306, 2574211805589230418, 2864949067971762306, 4364277887953952774, 4076540342068871174, 3751788758774785098, 13, 13, 3019052218254770430, 13, 2123478008467629146, 13, 3778775171857375814, 0, 13, 13, 13, 1, 179, 13, 13, 2420843127428321918, 13, 1, 179, 3580370411145168442, 13, 13, 13, 13, 13, 13, 3216027527439361562, 13, 3198039517799769610] ++ tail) = some tail from by
      intro tail
      rfl) suffix4896
  | decide +kernel

theorem ok_root_2_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_11.r suffix4896 = some suffix4897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_11.r ([2947135363074876086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4897
  | decide +kernel

theorem ok_root_2_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_11.l suffix4897 = some suffix5135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_11.l ([0, 1999114446526104350, 1884743246796146354, 1598777271740261854, 458531529402550442, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3448807333290627146, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 1571149283706307014, 1949033797114664314, 2583619226300388686, 8082834061900902, 880748393717357630, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3511334361180033578, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 1299451216373557250, 13, 233003955794758122, 2056117526088209246, 2568762623833875626, 1142642698687125122, 1803915740687705722, 1619664188036044274, 13, 115444319293901942, 1163964995987835770, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 13, 13, 13, 13, 2586354809601791458, 13, 179, 179, 13, 13, 179, 13, 179, 13, 179, 179, 2749729044643816370, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 13, 430739757567011666, 13, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 13, 13, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5135
  | decide +kernel

theorem ok_root_2_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_11.r suffix5135 = some suffix5138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_11.r ([0, 3385642524881196110, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5138
  | decide +kernel

theorem ok_root_2_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_11.l suffix5138 = some suffix5147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_11.l ([0, 1, 3726370511377383430, 1, 1, 1, 3716739892377198598, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5147
  | decide +kernel

theorem ok_root_2_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_11.r suffix5147 = some suffix5147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5147
  | decide +kernel

theorem ok_root_2_7_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.l suffix5148 = some suffix5149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.l ([3002399037751943174] ++ tail) = some tail from by
      intro tail
      rfl) suffix5149
  | decide +kernel

theorem ok_root_2_7_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.r suffix5149 = some suffix5150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5150
  | decide +kernel

theorem ok_root_2_7_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.l suffix5150 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_2_7_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.r suffix5171 = some suffix5172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.r ([3805114246230269958] ++ tail) = some tail from by
      intro tail
      rfl) suffix5172
  | decide +kernel

theorem ok_root_2_7_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.l suffix5172 = some suffix5173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5173
  | decide +kernel

theorem ok_root_2_7_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.r suffix5173 = some suffix5173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5173
  | decide +kernel

theorem ok_root_2_7_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.l suffix5173 = some suffix5174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.l ([2966769818762547206] ++ tail) = some tail from by
      intro tail
      rfl) suffix5174
  | decide +kernel

theorem ok_root_2_7_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.r suffix5174 = some suffix5175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.r ([3236480630664454150] ++ tail) = some tail from by
      intro tail
      rfl) suffix5175
  | decide +kernel

theorem ok_root_2_7_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.l suffix5175 = some suffix5208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5208
  | decide +kernel

theorem ok_root_2_7_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.r suffix5208 = some suffix5218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5218
  | decide +kernel

theorem ok_root_2_7_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.l suffix5218 = some suffix5251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5251
  | decide +kernel

theorem ok_root_2_7_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.r suffix5251 = some suffix5278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5278
  | decide +kernel

theorem ok_root_2_7_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.l suffix5278 = some suffix5279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.l ([3434480101417951238] ++ tail) = some tail from by
      intro tail
      rfl) suffix5279
  | decide +kernel

theorem ok_root_2_7_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.r suffix5279 = some suffix5280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.r ([3780484015151661062] ++ tail) = some tail from by
      intro tail
      rfl) suffix5280
  | decide +kernel

theorem ok_root_2_7_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.l suffix5280 = some suffix5313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 79, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5313
  | decide +kernel

theorem ok_root_2_7_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.r suffix5313 = some suffix5333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5333
  | decide +kernel

theorem ok_root_2_7_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.l suffix5333 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.l ([2902907609482129414] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_2_7_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.r suffix5334 = some suffix5335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5335
  | decide +kernel

theorem ok_root_2_7_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.l suffix5335 = some suffix5336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.l ([2038981748930023934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5336
  | decide +kernel

theorem ok_root_2_7_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.r suffix5336 = some suffix5337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.r ([2587532996289843902] ++ tail) = some tail from by
      intro tail
      rfl) suffix5337
  | decide +kernel

theorem ok_root_2_7_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.l suffix5337 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_2_7_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.r suffix5338 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_2_7_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.l suffix5338 = some suffix5339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.l ([2849435339779002374] ++ tail) = some tail from by
      intro tail
      rfl) suffix5339
  | decide +kernel

theorem ok_root_2_7_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.r suffix5339 = some suffix5339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5339
  | decide +kernel

theorem ok_root_2_7_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.l suffix5339 = some suffix5371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 1, 179, 179, 1, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5371
  | decide +kernel

theorem ok_root_2_7_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.r suffix5371 = some suffix5372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.r ([3450601736206066486] ++ tail) = some tail from by
      intro tail
      rfl) suffix5372
  | decide +kernel

theorem ok_root_2_7_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.l suffix5372 = some suffix5405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5405
  | decide +kernel

theorem ok_root_2_7_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.r suffix5405 = some suffix5430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5430
  | decide +kernel

theorem ok_root_2_7_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.l suffix5430 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.l ([3388996457002446854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_2_7_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.r suffix5431 = some suffix5432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5432
  | decide +kernel

theorem ok_root_2_7_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.l suffix5432 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 1, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_2_7_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.r suffix5464 = some suffix5480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix5480
  | decide +kernel

theorem ok_root_2_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.l suffix5147 = some suffix5480 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.l suffix5148 = some suffix5480
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5333)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_2_7_11_b22_b0
            · exact ok_root_2_7_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_2_7_11_b22_b2
            · exact ok_root_2_7_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_2_7_11_b22_b4
            · exact ok_root_2_7_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_2_7_11_b22_b6
            · exact ok_root_2_7_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
            · exact ok_root_2_7_11_b22_b8
            · exact ok_root_2_7_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
            · exact ok_root_2_7_11_b22_b10
            · exact ok_root_2_7_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
            · exact ok_root_2_7_11_b22_b12
            · exact ok_root_2_7_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_2_7_11_b22_b14
            · exact ok_root_2_7_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5334)
            · exact ok_root_2_7_11_b22_b16
            · exact ok_root_2_7_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_2_7_11_b22_b18
            · exact ok_root_2_7_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_2_7_11_b22_b20
            · exact ok_root_2_7_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
            · exact ok_root_2_7_11_b22_b22
            · exact ok_root_2_7_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
            · exact ok_root_2_7_11_b22_b24
            · exact ok_root_2_7_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
            · exact ok_root_2_7_11_b22_b26
            · exact ok_root_2_7_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5431)
            · exact ok_root_2_7_11_b22_b28
            · exact ok_root_2_7_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
            · exact ok_root_2_7_11_b22_b30
            · exact ok_root_2_7_11_b22_b31

theorem ok_root_2_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.r suffix5480 = some suffix5485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.r ([0, 4610581980730470638, 4095296922588798982, 2991419291806869018, 3887442103456788902] ++ tail) = some tail from by
      intro tail
      rfl) suffix5485
  | decide +kernel

theorem ok_root_2_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_11.l suffix5485 = some suffix5527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_11.l ([0, 3350827260180437282, 2694066699602238066, 4012715333101630866, 3451621527072543406, 3553348539885525098, 5, 3306247866376264154, 3152528473437403386, 2486532350121884346, 13, 3634413307174323706, 0, 3377708136584644778, 3044442098998663722, 13, 3805549843562710602, 807, 3440758556886304778, 807, 807, 3080470587039849186, 807, 807, 3368700765640165714, 13, 807, 13, 807, 807, 13, 807, 807, 13, 807, 807, 13, 3251607630385416338, 2666596750034213842, 3517319365043935314, 3260614486914259482, 3215578473033316906] ++ tail) = some tail from by
      intro tail
      rfl) suffix5527
  | decide +kernel

theorem ok_root_2_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_11.r suffix5527 = some suffix5528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_11.r ([3171193843177576410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5528
  | decide +kernel

theorem ok_root_2_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_11.l suffix5528 = some suffix5776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_11.l ([0, 1938240192913611714, 5, 1015864097289280814, 5, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 3179857797252651530, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 39, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 39, 179, 39, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 5, 5, 2721443796335205106, 5, 2055588152940174350, 5, 1568558887857536142, 2198539468045736914, 376046168180293254, 1424602029087161638, 0, 179, 179, 179, 179, 179, 179, 179, 179, 807, 2765218887917640798, 179, 179, 179, 179, 179, 179, 2180516272789752634, 13, 1496492496700058758, 13, 807, 13, 179, 179, 807, 13, 807, 13, 807, 2927366143437179538, 179, 179, 2744781242825823578, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 39, 179, 179, 179, 179, 179, 179, 179, 179, 179, 807714432884825942, 1478262594284289542, 105838754191716350, 780728019375378238, 179, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 13, 13, 179, 179, 179, 179, 13, 13, 179, 13, 179, 179, 1973684453263809798, 5, 1114196205023272550, 0, 807, 5, 807, 5, 807, 3143520810309253994, 179, 179, 807, 5, 807, 5, 807, 5, 807, 5, 807, 13, 807, 2207106862749769206, 807, 807, 807, 807, 807, 5, 807, 5, 807, 807, 807, 807, 2927348457541008354, 0, 1415602802238955318, 5, 5, 5, 39, 179, 39, 179, 5, 5, 39, 5, 39, 5, 1077683940162322430, 1640093114201177870, 537911382474588158, 1014624852164165630, 807, 179, 39, 179, 807, 5, 888989654785908734, 807, 2162000489401556774, 39, 1550064990701043710, 2279340378865933694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5776
  | decide +kernel

theorem ok_root_2_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_11.r suffix5776 = some suffix5781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_11.r ([0, 5, 13, 2486646698492939010, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5781
  | decide +kernel

theorem ok_root_2_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_11.l suffix5781 = some suffix5798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_11.l ([0, 4607480098064842958, 4607796534284689694, 4147823295704679634, 4077501130788167686, 4382018556330514050, 3760513538889185378, 4607962861372891694, 4291938535128039854, 4237895648593830446, 3706470917914404298, 4085911105550385158, 3922643056688637346, 3805549620970321634, 3499305017604720730, 4607207418812326430, 3859592747343758850] ++ tail) = some tail from by
      intro tail
      rfl) suffix5798
  | decide +kernel

theorem ok_root_2_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_11.r suffix5798 = some suffix5799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_11.r ([3823652839260812330] ++ tail) = some tail from by
      intro tail
      rfl) suffix5799
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
