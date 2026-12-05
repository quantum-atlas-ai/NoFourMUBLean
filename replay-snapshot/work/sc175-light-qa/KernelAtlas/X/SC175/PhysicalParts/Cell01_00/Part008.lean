import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_00.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_4_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.r suffix7251 = some suffix7252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.r ([828739189875721754] ++ tail) = some tail from by
      intro tail
      rfl) suffix7252
  | decide +kernel

theorem ok_root_9_4_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.r suffix6943 = some suffix7252 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.r suffix6944 = some suffix7252
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7070)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_9_4_8_b13_b0
            · exact ok_root_9_4_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6988)
            · exact ok_root_9_4_8_b13_b2
            · exact ok_root_9_4_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
            · exact ok_root_9_4_8_b13_b4
            · exact ok_root_9_4_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_9_4_8_b13_b6
            · exact ok_root_9_4_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
            · exact ok_root_9_4_8_b13_b8
            · exact ok_root_9_4_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7057)
            · exact ok_root_9_4_8_b13_b10
            · exact ok_root_9_4_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_9_4_8_b13_b12
            · exact ok_root_9_4_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_9_4_8_b13_b14
            · exact ok_root_9_4_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7090)
            · exact ok_root_9_4_8_b13_b16
            · exact ok_root_9_4_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7124)
            · exact ok_root_9_4_8_b13_b18
            · exact ok_root_9_4_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_9_4_8_b13_b20
            · exact ok_root_9_4_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
            · exact ok_root_9_4_8_b13_b22
            · exact ok_root_9_4_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_9_4_8_b13_b24
            · exact ok_root_9_4_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7223)
            · exact ok_root_9_4_8_b13_b26
            · exact ok_root_9_4_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7249)
            · exact ok_root_9_4_8_b13_b28
            · exact ok_root_9_4_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
            · exact ok_root_9_4_8_b13_b30
            · exact ok_root_9_4_8_b13_b31

theorem ok_root_9_4_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_8.l suffix7252 = some suffix7253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_8.l ([3697462383857164966] ++ tail) = some tail from by
      intro tail
      rfl) suffix7253
  | decide +kernel

theorem ok_root_9_4_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_8.r suffix7253 = some suffix7323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_8.r ([0, 17, 0, 227, 227, 783, 1243, 783, 1243, 227, 227, 227, 227, 783, 227, 227, 783, 227, 227, 227, 227, 227, 227, 5, 2265316559964366758, 4327965892839919982, 5, 1842211909521110702, 5, 3951101127674527750, 0, 227, 227, 227, 227, 227, 783, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 783, 227, 227, 227, 227, 227, 227, 3173349658805833734, 4607496513364058174, 2238443710935074158, 3371182175020691462, 0, 227, 227, 227, 227, 227, 227, 227, 5, 1792957671976989950, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7323
  | decide +kernel

theorem ok_root_9_4_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_8.l suffix7323 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_8.l ([3334934777615958022] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_9_4_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_8.r suffix7324 = some suffix7412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_8.r ([0, 3353959073487274182, 2390668139821573138, 1, 2723837755085677182, 3583150073801663134, 2453437059963045298, 3452818362880049470, 2714619449761645550, 3290680529764712454, 0, 111, 111, 1, 2237836023112446790, 111, 111, 111, 2228705678731281434, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1, 1, 111, 111, 1, 2201631304433976498, 111, 111, 111, 111, 111, 111, 111, 1, 2642966475739189526, 3673011235028287694, 0, 111, 111, 2885712255312667454, 783, 111, 111, 9, 2327468211666281906, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 9, 2219548946079360338, 111, 9, 9, 111, 111, 111, 111, 111, 111, 111, 111, 3484229477266669574, 2588668193714045662, 2309638530829657258, 2588764950602982246, 9, 1, 2156665677063865326, 1, 9, 2138448968620008794, 2453630573578240998] ++ tail) = some tail from by
      intro tail
      rfl) suffix7412
  | decide +kernel

theorem ok_root_9_4_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_8.l suffix7412 = some suffix7412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7412
  | decide +kernel

theorem ok_root_9_4_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_8.r suffix7412 = some suffix7413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_8.r ([2894745842574627110] ++ tail) = some tail from by
      intro tail
      rfl) suffix7413
  | decide +kernel

theorem ok_root_9_4_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_8.l suffix7413 = some suffix7414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_8.l ([3878652048662250038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7414
  | decide +kernel

theorem ok_root_9_4_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_8.r suffix7414 = some suffix7436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_8.r ([0, 9, 2777419156136551754, 9, 0, 9, 9, 9, 111, 111, 9, 9, 9, 9, 111, 9, 3898085388344205446, 2633409521152083050, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7436
  | decide +kernel

theorem ok_root_9_4_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_8.l suffix7436 = some suffix7436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7436
  | decide +kernel

theorem ok_root_9_4_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_8.r suffix7436 = some suffix7440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_8.r ([0, 13, 2786606674976047854, 2822375987430908986] ++ tail) = some tail from by
      intro tail
      rfl) suffix7440
  | decide +kernel

theorem ok_root_9_4_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_8.l suffix7440 = some suffix7441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_8.l ([3136416449764409350] ++ tail) = some tail from by
      intro tail
      rfl) suffix7441
  | decide +kernel

theorem ok_root_9_4_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_8.r suffix7441 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_8.r ([0, 0, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1, 2543922777261887494, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 3353379398428286982, 2453771311016874302, 1, 605917556565057542, 2444606717619187718, 1208291411124027398, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1, 2300649284145180678, 1, 1967725598930363078, 1, 3056747886720524454, 1913418520858256546, 2354665730985583374, 1697843872798298286, 2975393397674180614, 385504500572377178, 2246728873527120334] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_9_4_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_8.l suffix7559 = some suffix7559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7559
  | decide +kernel

theorem ok_root_9_4_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_8.r suffix7559 = some suffix7560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_8.r ([2696381540924116998] ++ tail) = some tail from by
      intro tail
      rfl) suffix7560
  | decide +kernel

theorem ok_root_9_4_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_8.l suffix7560 = some suffix7561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_8.l ([3689009013248319558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7561
  | decide +kernel

theorem ok_root_9_4_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_8.r suffix7561 = some suffix7683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_8.r ([0, 1802862455783941214, 0, 111, 111, 227, 111, 9, 227, 227, 111, 111, 111, 111, 227, 227, 227, 227, 111, 111, 111, 9, 111, 111, 111, 111, 111, 227, 3735718916780556294, 0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 9, 227, 9, 227, 9, 9, 227, 227, 227, 227, 227, 227, 9, 9, 9, 0, 1243, 1243, 227, 227, 227, 1243, 9, 227, 1379273840247120726, 0, 111, 111, 227, 111, 227, 227, 227, 227, 111, 227, 227, 111, 111, 111, 111, 227, 3537350057884672006, 0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 9, 834500686638380798, 4049889542896140390, 1208197884029179178, 9, 9, 2300446613743207522, 9, 9, 835389130688279526, 2147438575647294350, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7683
  | decide +kernel

theorem ok_root_9_4_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_8.l suffix7683 = some suffix7684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_8.l ([3316471554982780934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7684
  | decide +kernel

theorem ok_root_9_4_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_8.r suffix7684 = some suffix7697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_8.r ([0, 3416429552718614534, 2687677016663372198, 2840860976477622390, 2678375148489212718, 2750586673866002950, 2588729834825510918, 2516377503203217862, 2660664214774583438, 2507629788583093030, 2471460254159471674, 2426679344508318262, 2345456221616546702] ++ tail) = some tail from by
      intro tail
      rfl) suffix7697
  | decide +kernel

theorem ok_root_9_4_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_4.v).add T5_8.v) T1_1 T2_0 T3_9 T4_4 T5_8 suffix5407 = some suffix7697 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_4 T5_8 suffix5408 = some suffix7697
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5409)
            · exact ok_root_9_4_8_b0
            · exact ok_root_9_4_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6142)
            · exact ok_root_9_4_8_b2
            · exact ok_root_9_4_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_9_4_8_b4
            · exact ok_root_9_4_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
            · exact ok_root_9_4_8_b6
            · exact ok_root_9_4_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_9_4_8_b8
            · exact ok_root_9_4_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6931)
            · exact ok_root_9_4_8_b10
            · exact ok_root_9_4_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_9_4_8_b12
            · exact ok_root_9_4_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7253)
            · exact ok_root_9_4_8_b14
            · exact ok_root_9_4_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_9_4_8_b16
            · exact ok_root_9_4_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
            · exact ok_root_9_4_8_b18
            · exact ok_root_9_4_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
            · exact ok_root_9_4_8_b20
            · exact ok_root_9_4_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
            · exact ok_root_9_4_8_b22
            · exact ok_root_9_4_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7441)
            · exact ok_root_9_4_8_b24
            · exact ok_root_9_4_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_9_4_8_b26
            · exact ok_root_9_4_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_9_4_8_b28
            · exact ok_root_9_4_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7684)
            · exact ok_root_9_4_8_b30
            · exact ok_root_9_4_8_b31

theorem ok_root_9_4_9_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.l suffix7699 = some suffix7732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix7732
  | decide +kernel

theorem ok_root_9_4_9_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.r suffix7732 = some suffix7765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.r ([0, 155, 155, 155, 683, 155, 683, 155, 683, 155, 155, 155, 683, 155, 683, 155, 683, 155, 155, 155, 683, 155, 683, 155, 683, 155, 155, 155, 155, 155, 155, 155, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix7765
  | decide +kernel

theorem ok_root_9_4_9_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.l suffix7765 = some suffix7798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.l ([0, 155, 155, 783, 783, 783, 375, 783, 375, 155, 155, 783, 783, 783, 783, 783, 783, 155, 155, 783, 783, 783, 783, 783, 783, 155, 155, 783, 783, 783, 155, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix7798
  | decide +kernel

theorem ok_root_9_4_9_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.r suffix7798 = some suffix7831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.r ([0, 683, 683, 683, 683, 375, 683, 375, 375, 683, 683, 783, 683, 783, 683, 375, 783, 683, 683, 783, 683, 783, 683, 783, 683, 155, 683, 783, 683, 783, 683, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix7831
  | decide +kernel

theorem ok_root_9_4_9_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.l suffix7831 = some suffix7864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.l ([0, 155, 155, 375, 375, 783, 375, 375, 375, 155, 155, 783, 375, 783, 783, 375, 375, 155, 155, 783, 783, 783, 783, 783, 783, 155, 155, 783, 155, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix7864
  | decide +kernel

theorem ok_root_9_4_9_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.r suffix7864 = some suffix7897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.r ([0, 8353430398897726, 8415080108191022, 375, 375, 375, 8221643697688222, 375, 375, 783, 8309852948475022, 375, 375, 7940580694003454, 8142787578580390, 375, 375, 8968311179619542, 8819112270416990, 783, 153118666163014482, 8739656200634054, 8669613367012766, 375, 8994587881778414, 155, 8634801886202858, 783, 783, 8520332937178526, 8502895101848798, 783, 8766425730608182] ++ tail) = some tail from by
      intro tail
      rfl) suffix7897
  | decide +kernel

theorem ok_root_9_4_9_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.l suffix7897 = some suffix7930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.l ([0, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 783, 783, 783, 375, 783, 375, 375, 375, 783, 783, 783, 783, 783, 375, 783, 375] ++ tail) = some tail from by
      intro tail
      rfl) suffix7930
  | decide +kernel

theorem ok_root_9_4_9_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.r suffix7930 = some suffix7963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.r ([0, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 783, 375, 375, 375, 375, 375, 375, 783, 783, 375, 375, 375, 375, 375, 375] ++ tail) = some tail from by
      intro tail
      rfl) suffix7963
  | decide +kernel

theorem ok_root_9_4_9_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.l suffix7963 = some suffix7996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 227, 783, 227, 783, 227, 783, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 227, 155, 227, 155, 227, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix7996
  | decide +kernel

theorem ok_root_9_4_9_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.r suffix7996 = some suffix8029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.r ([0, 155, 8459626256149210, 155, 8652994148186666, 155, 8362852266691450, 155, 8538619403700954, 8389626275519162, 8371905542249186, 783, 8547715574422082, 8248863293877106, 8292706554809178, 783, 8450907254602442, 155, 155, 155, 8933979855149458, 155, 8608722266508026, 155, 783, 155, 8573846616541818, 783, 8784780949985714, 8556202983049930, 8494639034977010, 783, 8705556213692994] ++ tail) = some tail from by
      intro tail
      rfl) suffix8029
  | decide +kernel

theorem ok_root_9_4_9_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.l suffix8029 = some suffix8062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 783, 783, 783, 155, 783, 783, 783, 783, 783, 783, 227, 783, 783, 783, 227, 783, 227, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8062
  | decide +kernel

theorem ok_root_9_4_9_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.r suffix8062 = some suffix8095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.r ([0, 783, 1099, 783, 783, 783, 783, 783, 783, 783, 8758709945194850, 783, 1099, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 63047681135130802, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8095
  | decide +kernel

theorem ok_root_9_4_9_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.l suffix8095 = some suffix8128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 375, 227, 783, 227, 783, 227, 783, 227, 783, 783, 155, 227, 783, 783, 783, 783, 783, 227, 783, 227, 227, 227, 783, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix8128
  | decide +kernel

theorem ok_root_9_4_9_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.r suffix8128 = some suffix8161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.r ([0, 783, 8239724353661990, 783, 783, 7914483894496750, 8099038631054590, 375, 375, 8090559657372734, 8195941142711274, 783, 8345337176320866, 7897114594192710, 21, 783, 8213421756017686, 783, 8511965452692386, 783, 783, 783, 8397642230983774, 783, 783, 783, 21, 783, 783, 8274754299726958, 21, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8161
  | decide +kernel

theorem ok_root_9_4_9_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.l suffix8161 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.l ([0, 783, 375, 783, 375, 375, 375, 375, 375, 227, 783, 227, 783, 227, 783, 227, 375, 783, 783, 783, 783, 783, 783, 783, 375, 227, 227, 227, 783, 227, 227, 227, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_9_4_9_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.r suffix8194 = some suffix8227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.r ([0, 375, 375, 375, 375, 375, 375, 375, 375, 783, 783, 783, 783, 375, 375, 375, 375, 783, 783, 783, 783, 375, 375, 375, 375, 783, 783, 783, 783, 783, 783, 783, 375] ++ tail) = some tail from by
      intro tail
      rfl) suffix8227
  | decide +kernel

theorem ok_root_9_4_9_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.l suffix8227 = some suffix8260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 783, 1544554359355598330, 1706411267484444458, 1143804361506523210, 783, 783, 155, 155, 783, 155, 783, 155, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8260
  | decide +kernel

theorem ok_root_9_4_9_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.r suffix8260 = some suffix8261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.r ([531420802750023930] ++ tail) = some tail from by
      intro tail
      rfl) suffix8261
  | decide +kernel

theorem ok_root_9_4_9_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.l suffix8261 = some suffix8294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 155, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8294
  | decide +kernel

theorem ok_root_9_4_9_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.r suffix8294 = some suffix8295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.r ([1143909914078410402] ++ tail) = some tail from by
      intro tail
      rfl) suffix8295
  | decide +kernel

theorem ok_root_9_4_9_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.l suffix8295 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.l ([0, 783, 783, 783, 783, 783, 909388483356580926, 783, 783, 783, 155, 783, 783, 783, 783, 783, 783, 1769285740712896562, 1184196020936706370, 783, 783, 1868171418837084514, 1238080887109012066, 783, 783, 783, 783622021759175042, 783, 783, 1531, 765519585391200962, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_4_9_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.r suffix8328 = some suffix8329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.r ([360283802622413490] ++ tail) = some tail from by
      intro tail
      rfl) suffix8329
  | decide +kernel

theorem ok_root_9_4_9_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.l suffix8329 = some suffix8362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8362
  | decide +kernel

theorem ok_root_9_4_9_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.r suffix8362 = some suffix8395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.r ([0, 783, 1099, 783, 783, 783, 747593181832423898, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 1062774752468690994, 783, 1099, 783, 13, 783, 13, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8395
  | decide +kernel

theorem ok_root_9_4_9_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.l suffix8395 = some suffix8428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 783, 155, 227, 783, 111, 783, 227, 783, 1152917422403008042, 155, 783, 783, 111, 630500071811238042, 783, 783, 111, 522414092425779186, 783, 783, 111, 414327607130990794, 227, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8428
  | decide +kernel

theorem ok_root_9_4_9_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.r suffix8428 = some suffix8429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.r ([81061440671226194] ++ tail) = some tail from by
      intro tail
      rfl) suffix8429
  | decide +kernel

theorem ok_root_9_4_9_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.l suffix8429 = some suffix8462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 227, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8462
  | decide +kernel

theorem ok_root_9_4_9_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.r suffix8462 = some suffix8463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.r ([711564976278853370] ++ tail) = some tail from by
      intro tail
      rfl) suffix8463
  | decide +kernel

theorem ok_root_9_4_9_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.l suffix8463 = some suffix8496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 227, 227, 227, 783, 227, 227, 783, 783, 783, 783, 783, 423334257710967522, 783, 783, 111, 306241113279769034, 227, 783, 111, 171133021722938106, 227, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8496
  | decide +kernel

theorem ok_root_9_4_9_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.r suffix8496 = some suffix8497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.r ([8871793987799714] ++ tail) = some tail from by
      intro tail
      rfl) suffix8497
  | decide +kernel

theorem ok_root_9_4_9_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.l suffix8497 = some suffix8530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.l ([0, 783, 783, 783, 783, 783, 783, 783, 783, 227, 227, 227, 783, 227, 227, 227, 227, 783, 783, 783, 783, 783, 783, 783, 783, 227, 783, 227, 783, 227, 227, 227, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8530
  | decide +kernel

theorem ok_root_9_4_9_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.r suffix8530 = some suffix8563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.r ([0, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8563
  | decide +kernel

theorem ok_root_9_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.l suffix7698 = some suffix8563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.l suffix7699 = some suffix8563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8227)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
            · exact ok_root_9_4_9_b0_b0
            · exact ok_root_9_4_9_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
            · exact ok_root_9_4_9_b0_b2
            · exact ok_root_9_4_9_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7864)
            · exact ok_root_9_4_9_b0_b4
            · exact ok_root_9_4_9_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
            · exact ok_root_9_4_9_b0_b6
            · exact ok_root_9_4_9_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8095)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_9_4_9_b0_b8
            · exact ok_root_9_4_9_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8062)
            · exact ok_root_9_4_9_b0_b10
            · exact ok_root_9_4_9_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8128)
            · exact ok_root_9_4_9_b0_b12
            · exact ok_root_9_4_9_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_9_4_9_b0_b14
            · exact ok_root_9_4_9_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
            · exact ok_root_9_4_9_b0_b16
            · exact ok_root_9_4_9_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_9_4_9_b0_b18
            · exact ok_root_9_4_9_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_9_4_9_b0_b20
            · exact ok_root_9_4_9_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8362)
            · exact ok_root_9_4_9_b0_b22
            · exact ok_root_9_4_9_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8428)
            · exact ok_root_9_4_9_b0_b24
            · exact ok_root_9_4_9_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_9_4_9_b0_b26
            · exact ok_root_9_4_9_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8496)
            · exact ok_root_9_4_9_b0_b28
            · exact ok_root_9_4_9_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8530)
            · exact ok_root_9_4_9_b0_b30
            · exact ok_root_9_4_9_b0_b31

theorem ok_root_9_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.r suffix8563 = some suffix8659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.r ([0, 8661232729582370, 8520658458307386, 0, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 8740242897816298, 8494072962673726, 8423867343449066, 0, 375, 683, 375, 1099, 375, 375, 375, 375, 375, 8555851453786970, 375, 1099, 375, 375, 375, 375, 683, 683, 1099, 683, 375, 8906867084348394, 375, 144111381034199850, 1099, 683, 1099, 1099, 375, 8731344245099394, 375, 375, 8617037759220666, 8433040647621354, 8345139955886858, 8714223386581562, 8503280534497994, 8309826952686482, 8274702735289194, 8546994912897810, 8415233981524802, 81061174793906754, 8792800840223418, 549435158159075514, 126097059331533322, 8950710026939234, 414326997824162290, 18010548266937082, 8722736661498442, 8529445944806050, 144111758061271330, 8766613997193770, 8625902613760754, 8467804792072970, 9003597726419482, 8687372085242546] ++ tail) = some tail from by
      intro tail
      rfl) suffix8659
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
