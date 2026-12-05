import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_08.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_7_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.l suffix5183 = some suffix5184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.l ([3958671676591826186] ++ tail) = some tail from by
      intro tail
      rfl) suffix5184
  | decide +kernel

theorem ok_root_3_7_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.r suffix5184 = some suffix5185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5185
  | decide +kernel

theorem ok_root_3_7_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.l suffix5185 = some suffix5218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.l ([0, 255, 17, 255, 3526326914759411674, 4607374714790293782, 17, 1363, 3904629094505522594, 255, 17, 255, 255, 1363, 17, 255, 17, 1135, 1135, 255, 1135, 4363996324760556006, 17, 3877704810815427510, 3661435126319719986, 255, 1135, 255, 255, 1363, 17, 255, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5218
  | decide +kernel

theorem ok_root_3_7_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.r suffix5218 = some suffix5219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.r ([3359693419552246010] ++ tail) = some tail from by
      intro tail
      rfl) suffix5219
  | decide +kernel

theorem ok_root_3_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.l suffix4901 = some suffix5219 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.l suffix4902 = some suffix5219
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4903)
            · exact ok_root_3_7_11_b2_b0
            · exact ok_root_3_7_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
            · exact ok_root_3_7_11_b2_b2
            · exact ok_root_3_7_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4971)
            · exact ok_root_3_7_11_b2_b4
            · exact ok_root_3_7_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
            · exact ok_root_3_7_11_b2_b6
            · exact ok_root_3_7_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5007)
            · exact ok_root_3_7_11_b2_b8
            · exact ok_root_3_7_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
            · exact ok_root_3_7_11_b2_b10
            · exact ok_root_3_7_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5043)
            · exact ok_root_3_7_11_b2_b12
            · exact ok_root_3_7_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_3_7_11_b2_b14
            · exact ok_root_3_7_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5147)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_3_7_11_b2_b16
            · exact ok_root_3_7_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5113)
            · exact ok_root_3_7_11_b2_b18
            · exact ok_root_3_7_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
            · exact ok_root_3_7_11_b2_b20
            · exact ok_root_3_7_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5146)
            · exact ok_root_3_7_11_b2_b22
            · exact ok_root_3_7_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5148)
            · exact ok_root_3_7_11_b2_b24
            · exact ok_root_3_7_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
            · exact ok_root_3_7_11_b2_b26
            · exact ok_root_3_7_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_3_7_11_b2_b28
            · exact ok_root_3_7_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
            · exact ok_root_3_7_11_b2_b30
            · exact ok_root_3_7_11_b2_b31

theorem ok_root_3_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.r suffix5219 = some suffix5228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.r ([0, 3332671873620805994, 3553348100735059970, 3251606917454547570, 3386714777376606602, 3179549743460116890, 3395722405298309210, 3134513515702405730, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5228
  | decide +kernel

theorem ok_root_3_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_11.l suffix5228 = some suffix5228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5228
  | decide +kernel

theorem ok_root_3_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_11.r suffix5228 = some suffix5228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5228
  | decide +kernel

theorem ok_root_3_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_11.l suffix5228 = some suffix5241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_11.l ([0, 4221492940682506246, 4580168261843092126, 17, 4607830618043818590, 3949664288534251210, 4500566013237194758, 4337756724602580998, 4021722624365220994, 17, 4291937962372199318, 3643419989910153034, 4607796042392244262] ++ tail) = some tail from by
      intro tail
      rfl) suffix5241
  | decide +kernel

theorem ok_root_3_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_11.r suffix5241 = some suffix5242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_11.r ([3386714515048802538] ++ tail) = some tail from by
      intro tail
      rfl) suffix5242
  | decide +kernel

theorem ok_root_3_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_11.l suffix5242 = some suffix5243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5243
  | decide +kernel

theorem ok_root_3_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_11.r suffix5243 = some suffix5243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5243
  | decide +kernel

theorem ok_root_3_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_11.l suffix5243 = some suffix5366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_11.l ([0, 17, 17, 0, 255, 17, 255, 255, 255, 17, 255, 3589376465399012266, 255, 255, 17, 255, 255, 17, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 3278628326642383714, 17, 0, 255, 17, 255, 17, 1363, 17, 1363, 17, 1363, 255, 17, 1363, 17, 255, 17, 255, 255, 1363, 255, 1363, 255, 255, 255, 1363, 255, 1363, 17, 17, 17, 17, 17, 17, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 17, 17, 0, 255, 255, 255, 255, 255, 255, 1363, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5366
  | decide +kernel

theorem ok_root_3_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_11.r suffix5366 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_11.r ([3098484122194635530] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_3_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_11.l suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_3_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_11.r suffix5367 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_3_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_11.l suffix5367 = some suffix5390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_11.l ([0, 4454066322382186098, 17, 17, 17, 0, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5390
  | decide +kernel

theorem ok_root_3_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_11.r suffix5390 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_3_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_11.l suffix5391 = some suffix5392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_11.l ([3278628300488656242] ++ tail) = some tail from by
      intro tail
      rfl) suffix5392
  | decide +kernel

theorem ok_root_3_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_11.r suffix5392 = some suffix5392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5392
  | decide +kernel

theorem ok_root_3_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_11.l suffix5392 = some suffix5436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_11.l ([0, 3413737309956122170, 2549793840213936386, 2918570049153812874, 3027192726613710482, 3296705291934902242, 17, 17, 0, 255, 1135, 255, 1135, 1135, 1135, 255, 1135, 255, 1135, 255, 255, 255, 1135, 255, 255, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 255, 1135, 1135, 255, 1135, 2963377158583601770, 17, 3179550085972285498, 3197564175948106018, 2370027863780780298, 2432559521079249418, 2792812152202827890] ++ tail) = some tail from by
      intro tail
      rfl) suffix5436
  | decide +kernel

theorem ok_root_3_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_11.r suffix5436 = some suffix5437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_11.r ([3062455800911219218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5437
  | decide +kernel

theorem ok_root_3_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_11.l suffix5437 = some suffix5437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5437
  | decide +kernel

theorem ok_root_3_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_11.r suffix5437 = some suffix5437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5437
  | decide +kernel

theorem ok_root_3_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_11.l suffix5437 = some suffix5441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_11.l ([0, 3581187965281194854, 3733492513680020794, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5441
  | decide +kernel

theorem ok_root_3_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_11.r suffix5441 = some suffix5441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5441
  | decide +kernel

theorem ok_root_3_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_11.l suffix5441 = some suffix5442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5442
  | decide +kernel

theorem ok_root_3_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_11.r suffix5442 = some suffix5442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5442
  | decide +kernel

theorem ok_root_3_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_11.l suffix5442 = some suffix5485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_11.l ([0, 17, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 255, 255, 255, 255, 17, 17, 0, 255, 255, 255, 1135, 255, 17, 255, 255, 1135, 255, 1135, 1135, 1135, 255, 255, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5485
  | decide +kernel

theorem ok_root_3_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_11.r suffix5485 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_3_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_11.l suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_3_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_11.r suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_3_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_11.l suffix5486 = some suffix5493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_11.l ([0, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5493
  | decide +kernel

theorem ok_root_3_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_11.r suffix5493 = some suffix5494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5494
  | decide +kernel

theorem ok_root_3_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_7.v).add T5_11.v) T1_11 T2_8 T3_3 T4_7 T5_11 suffix4899 = some suffix5494 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_3 T4_7 T5_11 suffix4900 = some suffix5494
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
            · exact ok_root_3_7_11_b0
            · exact ok_root_3_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5219)
            · exact ok_root_3_7_11_b2
            · exact ok_root_3_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_3_7_11_b4
            · exact ok_root_3_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5241)
            · exact ok_root_3_7_11_b6
            · exact ok_root_3_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
            · exact ok_root_3_7_11_b8
            · exact ok_root_3_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_3_7_11_b10
            · exact ok_root_3_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
            · exact ok_root_3_7_11_b12
            · exact ok_root_3_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_3_7_11_b14
            · exact ok_root_3_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_3_7_11_b16
            · exact ok_root_3_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
            · exact ok_root_3_7_11_b18
            · exact ok_root_3_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
            · exact ok_root_3_7_11_b20
            · exact ok_root_3_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
            · exact ok_root_3_7_11_b22
            · exact ok_root_3_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5442)
            · exact ok_root_3_7_11_b24
            · exact ok_root_3_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
            · exact ok_root_3_7_11_b26
            · exact ok_root_3_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
            · exact ok_root_3_7_11_b28
            · exact ok_root_3_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
            · exact ok_root_3_7_11_b30
            · exact ok_root_3_7_11_b31

theorem ok_root_3_7 : run_root_3 T4_7 suffix3066 = some suffix5494 := by
  have h12 : allH [] run_root_3_7 suffix5494 = some suffix5494 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_8.v).add v.v) T1_11 T2_8 T3_3 T4_8 v

theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix5494 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_0 ([0, 3377707903910152970, 3616398881003572374, 3395722018868374154, 0, 3314657448980736818, 3215578000151202730, 3359693342543666326, 3125505814112652186, 3278628274113662062, 3107958212224339070, 3260983619193580646, 3098484692213288142, 3125506049325468870] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_3 : run_root_3_8 T5_3 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix5508 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix5508 = some suffix5509 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_9 ([250794211475446602] ++ tail) = some tail from by
      intro tail
      rfl) suffix5509
  | decide +kernel

theorem ok_root_3_8_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_10.l suffix5510 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_10.l ([368842177569397106] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_3_8_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l suffix5512 = some suffix5545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l ([0, 1017809150650574586, 39, 576456713317296266, 39, 1616506400428311890, 959, 1071852320342238882, 39, 255, 39, 495391782887328114, 39, 255, 255, 1071720379164682122, 959, 558442614969366474, 255, 90068597060102522, 39, 1116888582468105634, 1089867259145844042, 621492958196258690, 495392511766083506, 255, 255, 8994861972351578, 255, 255, 255, 531420811331733602, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5545
  | decide +kernel

theorem ok_root_3_8_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r suffix5545 = some suffix5578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix5578
  | decide +kernel

theorem ok_root_3_8_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l suffix5578 = some suffix5579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l ([8810298361023218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5579
  | decide +kernel

theorem ok_root_3_8_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r suffix5579 = some suffix5612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix5612
  | decide +kernel

theorem ok_root_3_8_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l suffix5612 = some suffix5645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l ([0, 2021645648996975650, 959, 1607507997207954738, 959, 13, 959, 13, 959, 1363, 959, 959, 959, 1363, 959, 959, 959, 1607719103138976710, 1706859996089332406, 1116888565263119762, 959, 5, 2220085507050361118, 1562700699017786342, 959, 1363, 959, 1026816426954995314, 959, 1363, 959, 1526539960796124394, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5645
  | decide +kernel

theorem ok_root_3_8_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r suffix5645 = some suffix5678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r ([0, 959, 39, 39, 39, 959, 959, 959, 959, 959, 39, 39, 39, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5678
  | decide +kernel

theorem ok_root_3_8_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l suffix5678 = some suffix5679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l ([819650809350551522] ++ tail) = some tail from by
      intro tail
      rfl) suffix5679
  | decide +kernel

theorem ok_root_3_8_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r suffix5679 = some suffix5712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r ([0, 39, 39, 959, 39, 959, 959, 959, 79, 39, 39, 959, 39, 959, 39, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5712
  | decide +kernel

theorem ok_root_3_8_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l suffix5712 = some suffix5745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 1363, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix5745
  | decide +kernel

theorem ok_root_3_8_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r suffix5745 = some suffix5778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39, 255, 39, 255, 39, 39, 39, 39, 39, 255, 39, 39, 39, 255, 39, 255, 39, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix5778
  | decide +kernel

theorem ok_root_3_8_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.l suffix5778 = some suffix5779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.l ([8625426341792854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5779
  | decide +kernel

theorem ok_root_3_8_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.r suffix5779 = some suffix5812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 1, 39, 959, 39, 959, 39, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 1, 39, 255, 39, 959, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix5812
  | decide +kernel

theorem ok_root_3_8_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.l suffix5812 = some suffix5845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.l ([0, 1363, 255, 959, 959, 1363, 959, 959, 959, 255, 255, 1363, 959, 1363, 959, 1363, 959, 255, 255, 1363, 959, 1363, 959, 1363, 959, 255, 255, 1363, 255, 1363, 255, 1363, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5845
  | decide +kernel

theorem ok_root_3_8_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.r suffix5845 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.r ([0, 255, 39, 959, 39, 959, 959, 959, 959, 255, 255, 255, 39, 959, 959, 959, 959, 255, 255, 255, 39, 959, 959, 959, 959, 255, 255, 255, 255, 255, 255, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_3_8_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.l suffix5878 = some suffix5879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.l ([756354055687293386] ++ tail) = some tail from by
      intro tail
      rfl) suffix5879
  | decide +kernel

theorem ok_root_3_8_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.r suffix5879 = some suffix5912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.r ([0, 959, 39, 959, 39, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix5912
  | decide +kernel

theorem ok_root_3_8_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l suffix5912 = some suffix5943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l ([0, 63047398040451266, 8714669442824538, 21, 8398233633192626, 666529297463858810, 549374713504200290, 135104897639471242, 8881554776062202, 255, 255, 21, 255, 255, 255, 27018343692302690, 8723113868286466, 21, 1135, 44102210261637930, 5, 656776013681629122, 269440237837023674, 255, 255, 21, 21, 63047552277936218, 255, 21, 8292972096838322] ++ tail) = some tail from by
      intro tail
      rfl) suffix5943
  | decide +kernel

theorem ok_root_3_8_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r suffix5943 = some suffix5976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r ([0, 539229939974937042, 39, 39, 39, 953837692997547738, 39, 386472255497541986, 39, 255, 39, 39, 39, 255, 39, 8222654883814154, 39, 1135, 1135, 592939197500799746, 1033773300732259058, 1135, 1135, 845210943514499506, 1281497505308146106, 255, 255, 322732101850811414, 853523917139823618, 255, 255, 602016632355871418, 1141762908996168378] ++ tail) = some tail from by
      intro tail
      rfl) suffix5976
  | decide +kernel

theorem ok_root_3_8_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l suffix5976 = some suffix5977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l ([8116801740213154] ++ tail) = some tail from by
      intro tail
      rfl) suffix5977
  | decide +kernel

theorem ok_root_3_8_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r suffix5977 = some suffix5978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r ([259699148929854630] ++ tail) = some tail from by
      intro tail
      rfl) suffix5978
  | decide +kernel

theorem ok_root_3_8_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l suffix5978 = some suffix5979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l ([1026456786338575826] ++ tail) = some tail from by
      intro tail
      rfl) suffix5979
  | decide +kernel

theorem ok_root_3_8_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r suffix5979 = some suffix6012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r ([0, 1696904659714700314, 2155336050816300154, 846050034238617266, 959, 2228311394543989270, 2641856159840989758, 959, 959, 1363, 959, 959, 39, 959, 959, 959, 959, 1579341319644231146, 2019929351314216594, 1097544214934779930, 1542767675958417490, 5, 5, 5, 1822096204108494490, 1399162167357150914, 1956676783830349682, 881371475770595594, 1425542264510413114, 5, 2335119610845410546, 1174307418092230370, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix6012
  | decide +kernel

theorem ok_root_3_8_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l suffix6012 = some suffix6013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l ([8679107113769546] ++ tail) = some tail from by
      intro tail
      rfl) suffix6013
  | decide +kernel

theorem ok_root_3_8_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r suffix6013 = some suffix6045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r ([0, 959, 39, 8380830014937754, 959, 959, 959, 959, 959, 959, 39, 959, 39, 959, 959, 959, 959, 719329893065021858, 1151139226330503578, 377135546351475410, 809023975734721178, 5, 1389900199231887434, 9, 476144352229628570, 959, 115953207782562762, 959, 959, 959, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix6045
  | decide +kernel

theorem ok_root_3_8_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l suffix6045 = some suffix6076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 21, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix6076
  | decide +kernel

theorem ok_root_3_8_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r suffix6076 = some suffix6109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r ([0, 255, 39, 255, 39, 255, 255, 255, 39, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix6109
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
