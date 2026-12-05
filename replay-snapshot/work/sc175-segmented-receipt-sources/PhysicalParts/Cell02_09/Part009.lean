import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_09.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_7_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_7.v).add T5_0.v) T1_2 T2_9 T3_10 T4_7 T5_0 suffix4979 = some suffix10865 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_10 T4_7 T5_0 suffix4980 = some suffix10865
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5201)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_10_7_0_b0
            · exact ok_root_10_7_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_10_7_0_b2
            · exact ok_root_10_7_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
            · exact ok_root_10_7_0_b4
            · exact ok_root_10_7_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
            · exact ok_root_10_7_0_b6
            · exact ok_root_10_7_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
            · exact ok_root_10_7_0_b8
            · exact ok_root_10_7_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_10_7_0_b10
            · exact ok_root_10_7_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
            · exact ok_root_10_7_0_b12
            · exact ok_root_10_7_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
            · exact ok_root_10_7_0_b14
            · exact ok_root_10_7_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6017)
            · exact ok_root_10_7_0_b16
            · exact ok_root_10_7_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_10_7_0_b18
            · exact ok_root_10_7_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7084)
            · exact ok_root_10_7_0_b20
            · exact ok_root_10_7_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7417)
            · exact ok_root_10_7_0_b22
            · exact ok_root_10_7_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8397)
            · exact ok_root_10_7_0_b24
            · exact ok_root_10_7_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9529)
            · exact ok_root_10_7_0_b26
            · exact ok_root_10_7_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10121)
            · exact ok_root_10_7_0_b28
            · exact ok_root_10_7_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10708)
            · exact ok_root_10_7_0_b30
            · exact ok_root_10_7_0_b31

theorem ok_root_10_7_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_1.l suffix10866 = some suffix10868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_1.l ([0, 3805549885149907114] ++ tail) = some tail from by
      intro tail
      rfl) suffix10868
  | decide +kernel

theorem ok_root_10_7_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_1.r suffix10868 = some suffix10868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10868
  | decide +kernel

theorem ok_root_10_7_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_1.l suffix10868 = some suffix10869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_1.l ([3643420426676029706] ++ tail) = some tail from by
      intro tail
      rfl) suffix10869
  | decide +kernel

theorem ok_root_10_7_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_1.r suffix10869 = some suffix10869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10869
  | decide +kernel

theorem ok_root_10_7_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_1.l suffix10869 = some suffix10870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_1.l ([4022391763494528878] ++ tail) = some tail from by
      intro tail
      rfl) suffix10870
  | decide +kernel

theorem ok_root_10_7_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_1.r suffix10870 = some suffix10870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10870
  | decide +kernel

theorem ok_root_10_7_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_1.l suffix10870 = some suffix10871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_1.l ([3125506522011126138] ++ tail) = some tail from by
      intro tail
      rfl) suffix10871
  | decide +kernel

theorem ok_root_10_7_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_1.r suffix10871 = some suffix10871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10871
  | decide +kernel

theorem ok_root_10_7_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_1.l suffix10871 = some suffix10872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10872
  | decide +kernel

theorem ok_root_10_7_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_1.r suffix10872 = some suffix10872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10872
  | decide +kernel

theorem ok_root_10_7_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_1.l suffix10872 = some suffix10872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10872
  | decide +kernel

theorem ok_root_10_7_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_1.r suffix10872 = some suffix10872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10872
  | decide +kernel

theorem ok_root_10_7_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_1.l suffix10872 = some suffix10873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_1.l ([3001002635785534138] ++ tail) = some tail from by
      intro tail
      rfl) suffix10873
  | decide +kernel

theorem ok_root_10_7_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_1.r suffix10873 = some suffix10873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10873
  | decide +kernel

theorem ok_root_10_7_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_1.l suffix10873 = some suffix10873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10873
  | decide +kernel

theorem ok_root_10_7_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_1.r suffix10873 = some suffix10873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10873
  | decide +kernel

theorem ok_root_10_7_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_1.l suffix10873 = some suffix10965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_1.l ([0, 4437134091107274758, 4607444206426633330, 3716269756717342726, 3706470804992484810, 4608459468684505510, 4607734030601573930, 4265594939534286878, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3913918343344129434, 1, 4266353426649739270, 2848600185043755014, 3334013294929100806, 3154282794950647814, 3726835844811640838, 4608687995145269518, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 2830885085482303494, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3388522966519578630] ++ tail) = some tail from by
      intro tail
      rfl) suffix10965
  | decide +kernel

theorem ok_root_10_7_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_1.r suffix10965 = some suffix10966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_1.r ([3181709279046565894] ++ tail) = some tail from by
      intro tail
      rfl) suffix10966
  | decide +kernel

theorem ok_root_10_7_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_1.l suffix10966 = some suffix11003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_1.l ([0, 3413736545292560802, 3517319259043523354, 4517653731470210114, 3535413664397202730, 3396488171438957518, 4607892359923889666, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3554087761024525706, 3062965912948566794, 3099285135655963074] ++ tail) = some tail from by
      intro tail
      rfl) suffix11003
  | decide +kernel

theorem ok_root_10_7_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_1.r suffix11003 = some suffix11004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_1.r ([3163141017531106286] ++ tail) = some tail from by
      intro tail
      rfl) suffix11004
  | decide +kernel

theorem ok_root_10_7_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_1.l suffix11004 = some suffix11083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_1.l ([0, 2379312374094472346, 2486708271161632738, 4306567141370876862, 3648764518258169394, 2514226848063752194, 1650371349367519306, 1730881988338809386, 2002091891089694726, 1, 2046389049179759614, 2244740946771804902, 1416703138669220838, 13, 0, 359, 359, 359, 795, 359, 795, 359, 359, 359, 359, 795, 359, 359, 359, 359, 359, 795, 359, 359, 359, 359, 359, 359, 795, 359, 359, 2056469372302532894, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 2145846472805303410, 1290813455276209530, 1317289694812010442, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11083
  | decide +kernel

theorem ok_root_10_7_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_1.r suffix11083 = some suffix11084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_1.r ([2803345630097293790] ++ tail) = some tail from by
      intro tail
      rfl) suffix11084
  | decide +kernel

theorem ok_root_10_7_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_1.l suffix11084 = some suffix11127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_1.l ([0, 13, 2495354829767846918, 13, 2063805312625805242, 13, 13, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 2208254752060041170, 2045443467649256418, 13, 1370831512543603186, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11127
  | decide +kernel

theorem ok_root_10_7_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_1.r suffix11127 = some suffix11128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_1.r ([2739705896197186898] ++ tail) = some tail from by
      intro tail
      rfl) suffix11128
  | decide +kernel

theorem ok_root_10_7_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_1.l suffix11128 = some suffix11302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_1.l ([0, 4608846015455744982, 4608111858597664714, 0, 359, 359, 359, 359, 359, 359, 359, 359, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 4609640450163284066, 0, 359, 359, 359, 359, 1515, 359, 0, 359, 359, 359, 359, 359, 359, 359, 359, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 2876308217122103302, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3663594730482106478, 4610243525462053006, 0, 359, 359, 359, 359, 359, 359, 1391, 359, 0, 359, 795, 359, 1515, 1515, 359, 359, 359, 359, 1391, 359, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3763412793375916846] ++ tail) = some tail from by
      intro tail
      rfl) suffix11302
  | decide +kernel

theorem ok_root_10_7_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_1.r suffix11302 = some suffix11303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_1.r ([3290631590221603214] ++ tail) = some tail from by
      intro tail
      rfl) suffix11303
  | decide +kernel

theorem ok_root_10_7_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_1.l suffix11303 = some suffix11374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_1.l ([0, 9, 3405230366412885014, 3261669031549422790, 4563207794852755370, 9, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3351948629931198410, 2991286245967694810, 9, 4293470937991928098, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3172305609821415810, 2910630204712365182, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix11374
  | decide +kernel

theorem ok_root_10_7_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_1.r suffix11374 = some suffix11375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_1.r ([2992707429170554530] ++ tail) = some tail from by
      intro tail
      rfl) suffix11375
  | decide +kernel

theorem ok_root_10_7_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_1.l suffix11375 = some suffix11535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_1.l ([0, 0, 359, 359, 359, 359, 795, 359, 795, 359, 359, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 2388486698184997226, 1524604811301927314, 1605124246374685498, 0, 359, 4518961102599494242, 1488391295859702838, 0, 359, 359, 359, 359, 795, 359, 359, 359, 359, 359, 795, 359, 359, 359, 359, 359, 359, 359, 795, 359, 359, 359, 359, 359, 359, 795, 359, 359, 1903654848134877966, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 4352623483529204550, 1173966155526764298, 1453224516712003090, 1200459987257055506, 1479744736729733106, 0, 795, 359, 359, 359, 1515, 795, 359, 359, 795, 359, 359, 359, 795, 1786820613617227066, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 0, 359, 359, 359, 359, 359, 359, 5, 1115173043526703682, 1389936626947373346] ++ tail) = some tail from by
      intro tail
      rfl) suffix11535
  | decide +kernel

theorem ok_root_10_7_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_1.r suffix11535 = some suffix11536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_1.r ([2525002062182716658] ++ tail) = some tail from by
      intro tail
      rfl) suffix11536
  | decide +kernel

theorem ok_root_10_7_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_1.l suffix11536 = some suffix11621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_1.l ([0, 2387602690069253470, 1703693264287087798, 2261924112766144214, 1586969109856796046, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 3640562160768411134, 1955591377250946350, 2198974873078614978, 1263000208150428418, 1542302549792365034, 1343633992398851214, 13, 0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 4312148140146264014, 1838827640225951374, 2118217942848449774, 1150709284603345922, 1443496036848335586, 1235837872377797982, 1533128224220798054] ++ tail) = some tail from by
      intro tail
      rfl) suffix11621
  | decide +kernel

theorem ok_root_10_7_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_1.r suffix11621 = some suffix11622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_1.r ([4072929715056072438] ++ tail) = some tail from by
      intro tail
      rfl) suffix11622
  | decide +kernel

theorem ok_root_10_7_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_7.v).add T5_1.v) T1_2 T2_9 T3_10 T4_7 T5_1 suffix10865 = some suffix11622 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_10 T4_7 T5_1 suffix10866 = some suffix11622
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
            · exact ok_root_10_7_1_b0
            · exact ok_root_10_7_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
            · exact ok_root_10_7_1_b2
            · exact ok_root_10_7_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
            · exact ok_root_10_7_1_b4
            · exact ok_root_10_7_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
            · exact ok_root_10_7_1_b6
            · exact ok_root_10_7_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_10_7_1_b8
            · exact ok_root_10_7_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_10_7_1_b10
            · exact ok_root_10_7_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
            · exact ok_root_10_7_1_b12
            · exact ok_root_10_7_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
            · exact ok_root_10_7_1_b14
            · exact ok_root_10_7_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10965)
            · exact ok_root_10_7_1_b16
            · exact ok_root_10_7_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11003)
            · exact ok_root_10_7_1_b18
            · exact ok_root_10_7_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_10_7_1_b20
            · exact ok_root_10_7_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11127)
            · exact ok_root_10_7_1_b22
            · exact ok_root_10_7_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11302)
            · exact ok_root_10_7_1_b24
            · exact ok_root_10_7_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11374)
            · exact ok_root_10_7_1_b26
            · exact ok_root_10_7_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11535)
            · exact ok_root_10_7_1_b28
            · exact ok_root_10_7_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11621)
            · exact ok_root_10_7_1_b30
            · exact ok_root_10_7_1_b31

theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix11622 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix11623 = some suffix11623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11623
  | decide +kernel

theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix11623 = some suffix11624 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_10 ([1909961656527261502] ++ tail) = some tail from by
      intro tail
      rfl) suffix11624
  | decide +kernel

theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix11624 = some suffix11673 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_11 ([0, 0, 17, 17, 4102959586946243378, 3170539869506735374, 0, 4147819798320070102, 3761477663587351370, 4075981969227693238, 3359699029635534846, 3197561363772354230, 3527813850473474914, 3189476753942843390, 2477276099454840830, 0, 3995286612756420578, 3689653166408915130, 3932148256581581402, 3350682545484209254, 3107489178413108430, 3460594108252329722, 3590705915993749626, 2874862274628904970, 936754519276952918, 1621302260420267182, 0, 3473902596659276114, 3653549602230147722, 3063551663469464790, 3278625010787217318, 13, 3464833824451398314, 2911075788782742782, 3054447706621095718, 3316707618460649442, 3424424573409433850, 2776258071501449586, 2847567997305646058, 13, 13, 2722505146807626322, 2749025367001377830, 1432809596546772990, 0, 1433316575100731390, 1560103098952425470, 1141356114199326718, 1086270839304646654] ++ tail) = some tail from by
      intro tail
      rfl) suffix11673
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix4979 = some suffix11673 := by
  have h12 : allH [] run_root_10_7 suffix11673 = some suffix11673 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

theorem ok_root_10_8 : run_root_10 T4_8 suffix11673 = some suffix11685 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 2774223341487628030, 2766272935100370046, 1324700401259417430, 0, 2333612270974159306, 2676374025598846994, 2713026215486695962, 2127277755318963074, 2514939038144678266, 2974183097784207026, 3144163448064034058] ++ tail) = some tail from by
      intro tail
      rfl) suffix11685
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix11685 = some suffix11688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([3233681285271316714, 2891319376527591386, 2819261963850524426] ++ tail) = some tail from by
      intro tail
      rfl) suffix11688
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix11688 = some suffix11691 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([17, 2522023916023040234, 2846652852451940282] ++ tail) = some tail from by
      intro tail
      rfl) suffix11691
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix11691 = some suffix11691 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11691
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2723 = some suffix11691 := by
  have h12 : allH [] run_root_10 suffix11691 = some suffix11691 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix11691 = some suffix11722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2956675037211401366, 5, 5, 0, 1443750961955739234, 1696321134670125362, 0, 0, 1122984000605575434, 996060775805578050, 520301184553065974, 1160067709992442690, 6266527540715390, 456891059675643398, 0, 1875489758227723850, 1784670097136642242, 1696233748812536090, 1407440851567082266, 2020123914642462962, 3128238121486243010, 0, 0, 0, 3562866270760642178, 2626913595758430274, 2837275941792634994, 0, 2413937740238027138, 2451307520468195674, 1927548920335825658] ++ tail) = some tail from by
      intro tail
      rfl) suffix11722
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_9.v) T1_2 T2_9 L3 L4 L5 suffix0 = some suffix11722 := by
  have h12 : allH [] run_root suffix11722 = some suffix11722 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
