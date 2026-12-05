import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_09.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_7.r T4_8.r T5_1.r suffix3448 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.l T2_9.r T3_7.r T4_8.r T5_1.r ([0, 4414576246801062158, 9, 3544968716527286682, 9, 0, 1255, 1255, 1315, 1315, 1255, 1255, 1315, 1315, 963, 963, 963, 963, 1255, 1255, 1255, 963, 1255, 1315, 1315, 1315, 1255, 1255, 1315, 1315, 963, 963, 963, 963, 1255, 1255, 1255, 1255, 4446784301041948286, 0, 1315, 1315, 1315, 1315, 963, 963, 135, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 135, 963, 135, 1315, 1315, 1315, 135, 1315, 0, 963, 1315, 963, 1315, 1315, 1315, 0, 1255, 1255, 1315, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1315, 1315, 1255, 1255, 1255, 1255, 1255, 1255, 1315, 1255, 9, 0, 1315, 1315, 1315, 9, 1315, 1315, 1315, 1315, 1315, 1315, 9, 4609830786203659646, 4069830779705945110, 3699559269706780006, 0, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1255, 1255, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 0, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 0, 1315, 1315, 1315, 1315, 135, 1315, 135, 1315, 135, 1315, 135, 1315, 135, 1315, 135, 1315, 1315, 1315, 135, 1315, 4526943083868379562, 2949107107319074294, 2867946029449555174, 0, 1315, 1315, 135, 1315, 1315, 1315, 1315, 1315, 1315, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.l T4_8.l T5_1.l suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.l T4_8.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.l T4_8.l T5_1.r suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.l T4_8.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.l T4_8.r T5_1.l suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.l T4_8.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.l T4_8.r T5_1.r suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.l T4_8.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.r T4_8.l T5_1.l suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.r T4_8.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.r T4_8.l T5_1.r suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.r T4_8.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.r T4_8.r T5_1.l suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.l T3_7.r T4_8.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.r T4_8.r T5_1.r suffix3627 = some suffix3627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.l T3_7.r T4_8.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3627
  | decide +kernel

theorem ok_root_7_8_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.l T4_8.l T5_1.l suffix3627 = some suffix3628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.l T4_8.l T5_1.l ([4607574085010589930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3628
  | decide +kernel

theorem ok_root_7_8_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.l T4_8.l T5_1.r suffix3628 = some suffix3629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.l T4_8.l T5_1.r ([4608336410503444490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3629
  | decide +kernel

theorem ok_root_7_8_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.l T4_8.r T5_1.l suffix3629 = some suffix3632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.l T4_8.r T5_1.l ([0, 4607653876895811602, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3632
  | decide +kernel

theorem ok_root_7_8_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.l T4_8.r T5_1.r suffix3632 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.l T4_8.r T5_1.r ([0, 4608076582795327370, 4481087834644981578, 4607690396084061930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.r T4_8.l T5_1.l suffix3636 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.r T4_8.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.r T4_8.l T5_1.r suffix3636 = some suffix3637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.r T4_8.l T5_1.r ([4610252870221585910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3637
  | decide +kernel

theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.r T4_8.r T5_1.l suffix3637 = some suffix3640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.r T2_9.r T3_7.r T4_8.r T5_1.l ([0, 4483131125636414606, 4608251288186244614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3640
  | decide +kernel

theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.r T4_8.r T5_1.r suffix3640 = some suffix3647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_7.r T2_9.r T3_7.r T4_8.r T5_1.r ([0, 4609637118942665838, 21, 4608969010624454014, 4609576640279280926, 3219094146024460054, 3065919557661355438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3647
  | decide +kernel

theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_7 T2_9 T3_7 T4_8 T5_1 suffix2685 = some suffix3647 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_9 T3_7 T4_8 T5_1 suffix2686 = some suffix3647
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2695)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2688)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2690)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2694)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2976)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3628)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix3647 = some suffix3656 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_2 ([0, 4609146688620258198, 4608496137893291578, 4609270075039810238, 4608443675571922050, 0, 4041658306801026926, 4607963992580720794, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3656
  | decide +kernel

theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix3656 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_3 ([3736152365299033554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix3657 = some suffix3657 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3657
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix2619 = some suffix3657 := by
  have h12 : allH [] run_root_7_8 suffix3657 = some suffix3657 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

theorem ok_root_7_9 : run_root_7 T4_9 suffix3657 = some suffix3685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 0, 0, 17, 17, 0, 2161735705140941962, 17, 0, 672020567104158386, 2332871308489366798, 0, 2639363682365852130, 9, 2658358179526323406, 2740416991459429154, 2110835937610165414, 9, 17, 4206369346192034354, 0, 0, 4607610653653905230, 4302593680454413750, 0, 2938760007117679290, 4318959770487359986, 3343696919717882918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3685
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix3685 = some suffix3685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3685
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix3685 = some suffix3685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3685
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2607 = some suffix3685 := by
  have h12 : allH [] run_root_7 suffix3685 = some suffix3685 := rfl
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

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_8.v).add v.v) T1_7 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix3685 = some suffix3685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3685
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix3685 = some suffix3694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 3197563841607272690, 3008412198073706962, 2765218509089467338, 0, 3314656808813595186, 3108648671167023482, 3017938884566248394, 2893143314086496866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3694
  | decide +kernel

noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_8.v).add T4_2.v).add v.v) T1_7 T2_9 T3_8 T4_2 v

theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix3694 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix3695 = some suffix3695 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3695
  | decide +kernel

theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix3695 = some suffix3726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_10 ([0, 3535334011940865834, 4274039191018459910, 3098484384774285826, 0, 3580369110457534962, 17, 3170541968922692638, 3395722157036178178, 3044440917556268222, 2792240030767602910, 3233592214111210526, 0, 3868599152398117250, 3742614004925733050, 3598419179692104386, 3297851841018075146, 3481871847866710210, 0, 2828269170075987406, 2909659608593423422, 2603088914072850070, 2693196495456312926, 2226075577314450454, 1883190736670269238, 1919804277069454654, 0, 2811525456354875714, 2613331647944202906, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3726
  | decide +kernel

theorem ok_root_8_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.l T4_2.l T5_11.l suffix3727 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.l T4_2.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_8_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.l T4_2.l T5_11.r suffix3728 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_8_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.l T4_2.r T5_11.l suffix3728 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_8_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.l T4_2.r T5_11.r suffix3728 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_8_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.r T4_2.l T5_11.l suffix3728 = some suffix3760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.r T4_2.l T5_11.l ([0, 17, 4057749545543797370, 3580369066413779930, 3958671409934019122, 4607355833534900570, 3472282331990191246, 4057749484152507542, 0, 923, 923, 3670440543845969134, 599, 923, 923, 3607390046050659670, 4336972137478605910, 923, 599, 599, 599, 923, 923, 923, 599, 3125505727458324158, 599, 17, 3440756979472412310, 3080469636762455806, 3571361274361278030, 4607302387180014346] ++ tail) = some tail from by
      intro tail
      rfl) suffix3760
  | decide +kernel

theorem ok_root_8_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.r T4_2.l T5_11.r suffix3760 = some suffix3761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.r T4_2.l T5_11.r ([4608014496436517514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3761
  | decide +kernel

theorem ok_root_8_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.r T4_2.r T5_11.l suffix3761 = some suffix3774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.l T3_8.r T4_2.r T5_11.l ([0, 4607285062732204122, 4608032516624237986, 4607277735466735306, 4580167421017454930, 0, 599, 599, 599, 599, 4608165102716474786, 4608836615796516058, 3895620697784028182] ++ tail) = some tail from by
      intro tail
      rfl) suffix3774
  | decide +kernel

theorem ok_root_8_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.r T4_2.r T5_11.r suffix3774 = some suffix3775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.l T3_8.r T4_2.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3775
  | decide +kernel

theorem ok_root_8_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.l T4_2.l T5_11.l suffix3775 = some suffix3777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.l T4_2.l T5_11.l ([0, 3769706399203735994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3777
  | decide +kernel

theorem ok_root_8_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.l T4_2.l T5_11.r suffix3777 = some suffix3777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3777
  | decide +kernel

theorem ok_root_8_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.l T4_2.r T5_11.l suffix3777 = some suffix3778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.l T4_2.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3778
  | decide +kernel

theorem ok_root_8_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.l T4_2.r T5_11.r suffix3778 = some suffix3778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3778
  | decide +kernel

theorem ok_root_8_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.r T4_2.l T5_11.l suffix3778 = some suffix3934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.r T4_2.l T5_11.l ([0, 3287635876143492470, 3706716222820822214, 3652427738768128994, 0, 599, 599, 599, 599, 599, 599, 3080469915629342294, 3715476710673288806, 0, 599, 599, 599, 599, 923, 599, 599, 599, 923, 599, 599, 599, 923, 599, 599, 599, 2801246927643561950, 3206570322641923918, 2774225562062974950, 599, 2747212442392686590, 923, 2702203023632044030, 599, 2396213601700646910, 2819393198569000958, 2279190698249633790, 599, 2333198288302641150, 923, 2207185726243373054, 599, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 923, 4084770840836791918, 599, 599, 599, 599, 599, 599, 923, 599, 599, 599, 2630656332349574774, 2973316107095608566, 3951517054330214830, 0, 599, 599, 599, 599, 2135489011610996734, 9, 599, 599, 2324288249370218494, 2837996823063441086, 0, 1703301838088625990, 599, 599, 599, 923, 923, 1451500481758412326, 599, 1397527654638853718, 1622434956683534150, 5, 599, 1280425268284522158, 1487304977675976638, 1163701114324090206, 599, 2369367882620833790, 1847390638052949806, 599, 1928191316300054526, 2297345369984856062, 1748258669717823398, 599, 1775526557868654374, 1865325622093434878, 5, 1667396186371809190, 0, 599, 599, 599, 599, 599, 143, 599, 143, 2036471203624112126, 143, 599, 143, 1937453430005321726, 143, 599, 143, 2810561852186955774, 599, 599, 599, 2738556931753783294, 3242801188712189950, 599, 599, 2333523760362524670, 9, 599, 599, 2252502853163151358, 2693714410620350462, 599, 599, 3341678660096912918, 3886613505698237966, 2864509064569151486, 3440942792045940734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3934
  | decide +kernel

theorem ok_root_8_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.r T4_2.l T5_11.r suffix3934 = some suffix3973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.r T4_2.l T5_11.r ([0, 4608032985641621858, 3851305120020298918, 0, 599, 599, 599, 599, 599, 4544699823072214086, 599, 599, 4048961868624404038, 599, 4609599523618457430, 3081740104057466030, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 3571756831278575294, 599, 599, 143, 143, 143, 3699268689400699546, 3590237843624447406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3973
  | decide +kernel

theorem ok_root_8_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.r T4_2.r T5_11.l suffix3973 = some suffix4119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_9.r T3_8.r T4_2.r T5_11.l ([0, 3752307230322464762, 0, 599, 599, 3379506204320470370, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 2648186534587088894, 599, 2531532852634328678, 599, 599, 599, 599, 2045276343075250054, 599, 599, 599, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 3262438529925388058, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 2658939673329539306, 0, 599, 599, 599, 599, 0, 599, 599, 599, 599, 599, 599, 599, 599, 5, 599, 599, 599, 5, 599, 599, 599, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 143, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 5, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 3670441588225736158, 4472081183053008238, 5, 4607962868481481362, 2784297072357023006, 3967908135858872318, 3388328366875613850] ++ tail) = some tail from by
      intro tail
      rfl) suffix4119
  | decide +kernel

theorem ok_root_8_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.r T4_2.r T5_11.r suffix4119 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_9.r T3_8.r T4_2.r T5_11.r ([0, 0, 599, 599, 599, 599, 599, 599, 4609539787427472366, 0, 0, 599, 599, 143, 143, 599, 143, 143, 143, 599, 143, 143, 143, 143, 599, 599, 599, 143, 143, 599, 143, 4609557566273812306, 0, 599, 599, 599, 599, 4607875068240662070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.l T4_2.l T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.l T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.l T4_2.l T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.l T4_2.r T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.l T4_2.r T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.r T4_2.l T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.r T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.r T4_2.l T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.r T4_2.r T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.l T3_8.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.r T4_2.r T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.l T3_8.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.l T4_2.l T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.l T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.l T4_2.l T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.l T4_2.r T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.l T4_2.r T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.r T4_2.l T5_11.l suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.r T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.r T4_2.l T5_11.r suffix4157 = some suffix4157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4157
  | decide +kernel

theorem ok_root_8_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.r T4_2.r T5_11.l suffix4157 = some suffix4158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_9.r T3_8.r T4_2.r T5_11.l ([3896562343584209922] ++ tail) = some tail from by
      intro tail
      rfl) suffix4158
  | decide +kernel

theorem ok_root_8_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.r T4_2.r T5_11.r suffix4158 = some suffix4158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_9.r T3_8.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4158
  | decide +kernel

theorem ok_root_8_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_8.v).add T4_2.v).add T5_11.v) T1_7 T2_9 T3_8 T4_2 T5_11 suffix3726 = some suffix4158 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_9 T3_8 T4_2 T5_11 suffix3727 = some suffix4158
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_8_2_11_b0
            · exact ok_root_8_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_8_2_11_b2
            · exact ok_root_8_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
            · exact ok_root_8_2_11_b4
            · exact ok_root_8_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_8_2_11_b6
            · exact ok_root_8_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_8_2_11_b8
            · exact ok_root_8_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_8_2_11_b10
            · exact ok_root_8_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
            · exact ok_root_8_2_11_b12
            · exact ok_root_8_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4119)
            · exact ok_root_8_2_11_b14
            · exact ok_root_8_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b16
            · exact ok_root_8_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b18
            · exact ok_root_8_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b20
            · exact ok_root_8_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b22
            · exact ok_root_8_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b24
            · exact ok_root_8_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b26
            · exact ok_root_8_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
            · exact ok_root_8_2_11_b28
            · exact ok_root_8_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_8_2_11_b30
            · exact ok_root_8_2_11_b31

theorem ok_root_8_2 : run_root_8 T4_2 suffix3694 = some suffix4158 := by
  have h12 : allH [] run_root_8_2 suffix4158 = some suffix4158 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

theorem ok_root_8_3 : run_root_8 T4_3 suffix4158 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 3681026936198403538, 0, 4608793688611591258, 0, 4231537728615109198, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix4165 = some suffix4167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 3398389904437155554] ++ tail) = some tail from by
      intro tail
      rfl) suffix4167
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix4167 = some suffix4168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4168
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix4168 = some suffix4168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4168
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix4168 = some suffix4169 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4169
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix4169 = some suffix4186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0, 0, 3048413584622259758, 4286560644848859842, 0, 2138441960164044094, 0, 9, 9, 9, 9, 9, 2912537771486399774, 0, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4186
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix4186 = some suffix4191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 9, 2740996880763595878, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4191
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix4191 = some suffix4191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4191
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix4191 = some suffix4191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4191
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_09
