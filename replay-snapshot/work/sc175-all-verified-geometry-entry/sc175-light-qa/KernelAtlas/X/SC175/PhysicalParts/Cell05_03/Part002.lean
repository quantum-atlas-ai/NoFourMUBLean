import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_03.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.l suffix2692 = some suffix3130 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.l suffix2693 = some suffix3130
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2825)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_10_1_11_b14_b0
            · exact ok_root_10_1_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2792)
            · exact ok_root_10_1_11_b14_b2
            · exact ok_root_10_1_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
            · exact ok_root_10_1_11_b14_b4
            · exact ok_root_10_1_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
            · exact ok_root_10_1_11_b14_b6
            · exact ok_root_10_1_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_10_1_11_b14_b8
            · exact ok_root_10_1_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
            · exact ok_root_10_1_11_b14_b10
            · exact ok_root_10_1_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_10_1_11_b14_b12
            · exact ok_root_10_1_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_10_1_11_b14_b14
            · exact ok_root_10_1_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_10_1_11_b14_b16
            · exact ok_root_10_1_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_10_1_11_b14_b18
            · exact ok_root_10_1_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3064)
            · exact ok_root_10_1_11_b14_b20
            · exact ok_root_10_1_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_10_1_11_b14_b22
            · exact ok_root_10_1_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_10_1_11_b14_b24
            · exact ok_root_10_1_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_10_1_11_b14_b26
            · exact ok_root_10_1_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_10_1_11_b14_b28
            · exact ok_root_10_1_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_10_1_11_b14_b30
            · exact ok_root_10_1_11_b14_b31

theorem ok_root_10_1_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.r suffix3130 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_11.r ([0, 4611620198478027522, 4260401059921415262, 0, 627, 3494692941753671334, 627, 3539799281001619158, 627, 4413444076775538302, 4521293033945177438, 4467513660633259646, 627, 4341465716126678582, 627, 4323451377830534678, 627, 4520985110841195622, 627, 4575063490783542382, 627, 3512663514416881182, 627, 17, 627, 4431537768820203102, 627, 4440501030685253166, 627, 627, 627, 627, 627, 627, 627, 627, 4215365141300788218, 4592981132396059274, 4611030810001521194, 4458066657445206842, 0, 627, 4529746019617577770, 627, 1423, 627, 627, 1423, 627, 627, 1423, 1423, 627, 1423, 627, 4611004446947302154, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4421729997330557218, 0, 627, 627, 627, 1131, 627, 4610582123635006090, 627, 4610590971301108346, 627, 1423, 627, 1131, 627, 1423, 627, 1423, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4484885945422682338, 4538370589673314434, 13, 4610524983834884162, 4385446114251102530, 4611594437155141938, 9, 4611559313331714226, 4386502416607689338, 4611127910119061906, 4611110412707256634, 4611382884933483146, 4610802721351640618, 4611119122478131170, 4386502597216129646, 4611127970374760354, 4610617668801501074, 4610881319261345978, 4610644151754168146, 4610872609277155466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_10_1_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_11.l suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_11.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_10_1_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_11.r suffix3252 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_10_1_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_11.l suffix3252 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_11.l ([4296018738359387170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_10_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_11.r suffix3253 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_10_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_11.l suffix3253 = some suffix3254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_11.l ([4448832781397804714] ++ tail) = some tail from by
      intro tail
      rfl) suffix3254
  | decide +kernel

theorem ok_root_10_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_11.r suffix3254 = some suffix3254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3254
  | decide +kernel

theorem ok_root_10_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_11.l suffix3254 = some suffix3255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_11.l ([4611261358565488066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3255
  | decide +kernel

theorem ok_root_10_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_11.r suffix3255 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_11.r ([4368189856972556218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_10_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_11.l suffix3256 = some suffix3257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_11.l ([4574872282276732934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3257
  | decide +kernel

theorem ok_root_10_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_11.r suffix3257 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_11.r ([4178704670197507046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

theorem ok_root_10_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_11.l suffix3258 = some suffix3265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_11.l ([0, 4511830907549032454, 4386424621664404454, 4521611767227314910, 1, 4457628901721145350, 4331484166426648582] ++ tail) = some tail from by
      intro tail
      rfl) suffix3265
  | decide +kernel

theorem ok_root_10_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_11.r suffix3265 = some suffix3266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_11.r ([4611551534526636486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3266
  | decide +kernel

theorem ok_root_10_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_11.l suffix3266 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_11.l ([0, 4610482604419916938, 9, 21, 21, 4610526241506018254, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_10_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_11.r suffix3273 = some suffix3274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_11.r ([4611287067771315370] ++ tail) = some tail from by
      intro tail
      rfl) suffix3274
  | decide +kernel

theorem ok_root_10_1_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_11.l suffix3274 = some suffix3291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_11.l ([0, 4610535415681438730, 4611102462240921122, 4610610217108403126, 4611084913377555890, 21, 4610847011028612970, 4610482304643749314, 4610847080007882522, 4609998889164128598, 4610535098013557614, 4610139661171355934, 4610574732206404390, 21, 21, 4610112877805261782, 4610473220846990650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3291
  | decide +kernel

theorem ok_root_10_1_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_11.r suffix3291 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_11.r ([4259892510007670198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_10_1_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_11.v) T1_5 T2_3 T3_10 T4_1 T5_11 suffix1434 = some suffix3292 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_3 T3_10 T4_1 T5_11 suffix1435 = some suffix3292
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
            · exact ok_root_10_1_11_b0
            · exact ok_root_10_1_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_10_1_11_b2
            · exact ok_root_10_1_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
            · exact ok_root_10_1_11_b4
            · exact ok_root_10_1_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
            · exact ok_root_10_1_11_b6
            · exact ok_root_10_1_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
            · exact ok_root_10_1_11_b8
            · exact ok_root_10_1_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_10_1_11_b10
            · exact ok_root_10_1_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2683)
            · exact ok_root_10_1_11_b12
            · exact ok_root_10_1_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_10_1_11_b14
            · exact ok_root_10_1_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_10_1_11_b16
            · exact ok_root_10_1_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_10_1_11_b18
            · exact ok_root_10_1_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
            · exact ok_root_10_1_11_b20
            · exact ok_root_10_1_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3255)
            · exact ok_root_10_1_11_b22
            · exact ok_root_10_1_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3257)
            · exact ok_root_10_1_11_b24
            · exact ok_root_10_1_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3265)
            · exact ok_root_10_1_11_b26
            · exact ok_root_10_1_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_10_1_11_b28
            · exact ok_root_10_1_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
            · exact ok_root_10_1_11_b30
            · exact ok_root_10_1_11_b31

theorem ok_root_10_1 : run_root_10 T4_1 suffix660 = some suffix3292 := by
  have h12 : allH [] run_root_10_1 suffix3292 = some suffix3292 := rfl
  have h11 := prepend (f := run_root_10_1) ok_root_10_1_11 h12
  have h10 := prepend (f := run_root_10_1) ok_root_10_1_10 h11
  have h9 := prepend (f := run_root_10_1) ok_root_10_1_9 h10
  have h8 := prepend (f := run_root_10_1) ok_root_10_1_8 h9
  have h7 := prepend (f := run_root_10_1) ok_root_10_1_7 h8
  have h6 := prepend (f := run_root_10_1) ok_root_10_1_6 h7
  have h5 := prepend (f := run_root_10_1) ok_root_10_1_5 h6
  have h4 := prepend (f := run_root_10_1) ok_root_10_1_4 h5
  have h3 := prepend (f := run_root_10_1) ok_root_10_1_3 h4
  have h2 := prepend (f := run_root_10_1) ok_root_10_1_2 h3
  have h1 := prepend (f := run_root_10_1) ok_root_10_1_1 h2
  have h0 := prepend (f := run_root_10_1) ok_root_10_1_0 h1
  exact h0

noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_2.v).add v.v) T1_5 T2_3 T3_10 T4_2 v

theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix3292 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_0 ([0, 0, 0, 4611436176846399010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_2 : run_root_10_2 T5_2 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_4 : run_root_10_2 T5_4 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_2_10 : run_root_10_2 T5_10 suffix3296 = some suffix3362 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_10 ([0, 0, 3476742286065276098, 989195313081114630, 3547832448526831622, 0, 5, 4510735383843050222, 0, 647, 647, 647, 1343, 647, 1343, 1343, 647, 647, 1343, 1343, 4160043710064628994, 5, 4457369280484218002, 0, 1, 0, 1343, 1343, 1343, 1343, 1343, 1343, 627, 1343, 627, 627, 1, 0, 0, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 627, 1343, 4610113359507976606, 4609928057178887538, 5, 4510286474390712326, 4384458458130042886, 4609558630231405502, 4610095878592893358, 4610086635781002434, 1, 4232519248037023822, 4493596324797034502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3362
  | decide +kernel

theorem ok_root_10_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_2.l T5_11.l suffix3363 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_2.l T5_11.l ([0, 2805740644046985498, 152374715706610598, 350629159978764370, 0, 1343, 1511, 647, 647, 1343, 1511, 1343, 1511, 1343, 627, 1343, 1343, 1343, 1343, 1343, 627, 627, 627, 0, 1511, 2355107332076309854, 1511, 17, 1511, 17, 1511, 1318928561903618842, 627, 17, 3012906520100279238, 3981180216164160398, 3427237143432247218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_10_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_2.l T5_11.r suffix3400 = some suffix3402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_2.l T5_11.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3402
  | decide +kernel

theorem ok_root_10_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_2.r T5_11.l suffix3402 = some suffix3402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3402
  | decide +kernel

theorem ok_root_10_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_2.r T5_11.r suffix3402 = some suffix3402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3402
  | decide +kernel

theorem ok_root_10_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_2.l T5_11.l suffix3402 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_2.l T5_11.l ([0, 3953621043511302514, 3900114159706102682, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 1343, 647, 647, 1343, 627, 1343, 1343, 1343, 1343, 1343, 1343, 4242273137896462826, 4088438796394174210, 4052893465959209266, 4295300454641834098, 4340727575929166290, 5, 5, 4412812369978201738, 4413313463053457570, 5, 4349743871815588114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_10_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_2.l T5_11.r suffix3444 = some suffix3447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_2.l T5_11.r ([0, 3873092274087140298, 4404182289781627730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3447
  | decide +kernel

theorem ok_root_10_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_2.r T5_11.l suffix3447 = some suffix3448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_2.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3448
  | decide +kernel

theorem ok_root_10_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_2.r T5_11.r suffix3448 = some suffix3448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3448
  | decide +kernel

theorem ok_root_10_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_2.l T5_11.l suffix3448 = some suffix3582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_2.l T5_11.l ([0, 998167061726359558, 8321031579570878, 0, 627, 627, 1343, 1511, 627, 627, 1343, 1343, 627, 627, 1, 1131, 627, 627, 1343, 1511, 627, 627, 627, 627, 1343, 1343, 627, 627, 1, 627, 627, 1343, 627, 0, 627, 1131, 1511, 627, 627, 1511, 1511, 627, 627, 1131, 1131, 627, 627, 1131, 1131, 627, 627, 627, 627, 1511, 1511, 627, 627, 1143403939638288390, 1247267238728411098, 627, 627, 627, 627, 3246090827060142086, 0, 1511, 1131, 1511, 1131, 4611348882746635142, 1, 1443952489441300486, 1489093918773288966, 0, 627, 1131, 627, 627, 1, 1131, 627, 1131, 627, 627, 627, 0, 627, 627, 1131, 1131, 627, 627, 1131, 1131, 627, 1131, 1131, 1131, 627, 627, 1131, 1131, 627, 627, 1131, 1131, 627, 627, 627, 627, 627, 1131, 627, 627, 627, 627, 3227236178807431174, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1, 1131, 1131, 3926178230529253382, 4071251830821991094, 1, 1, 4007101814088802310, 3881018694202277894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3582
  | decide +kernel

theorem ok_root_10_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_2.l T5_11.r suffix3582 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_2.l T5_11.r ([0, 242604298623571922, 0, 17, 1131, 1131, 1131, 1131, 17, 17, 627, 17, 17, 413811668980199430, 270197341786862962, 557829877285507078, 0, 1131, 1131, 1131, 627, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 627, 1131, 1131, 627, 1131, 1131, 1131, 1131, 1131, 627, 1131, 1131, 1131, 1963566239240955238, 3755998973221028310, 17, 3602877211156236034, 2435847993931857926, 4611630322785730878, 4278416459930109290, 4575654405781327982] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_10_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_2.r T5_11.l suffix3635 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_2.r T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_10_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_2.r T5_11.r suffix3636 = some suffix3637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_2.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3637
  | decide +kernel

theorem ok_root_10_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_2.l T5_11.l suffix3637 = some suffix3853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_2.l T5_11.l ([0, 0, 627, 627, 1343, 1343, 1343, 627, 1343, 1343, 627, 627, 1343, 1343, 627, 627, 1343, 1343, 627, 627, 1343, 1343, 627, 627, 1343, 1343, 627, 627, 1343, 627, 627, 627, 1343, 627, 0, 627, 627, 1511, 1511, 627, 4538929407179365322, 4574606575729121858, 4484824750736022418, 627, 627, 1511, 1131, 627, 627, 4610244015814826154, 455, 627, 627, 1511, 17, 627, 627, 1343, 4466810498213485370, 627, 627, 627, 627, 627, 627, 627, 627, 0, 1343, 4574523451225675746, 1343, 1343, 1343, 2202258416914243926, 1343, 1343, 4609962859051554594, 1343, 1343, 1343, 0, 1511, 4520528298932967962, 455, 2103178808014115714, 455, 4610525757020665698, 455, 455, 4610279311881123962, 455, 17, 4493506838574143946, 4610499463121901378, 17, 4610296972711172178, 4610591461061220762, 4610332311987214050, 4610705801907091546, 4448229302684620482, 4484570034227648530, 0, 627, 627, 1343, 4609408950654972830, 627, 627, 1343, 1343, 627, 627, 1, 1131, 4608933949065802630, 627, 4609013143942542206, 4609303195692012714, 627, 627, 1343, 627, 627, 627, 1343, 627, 627, 627, 627, 627, 627, 1343, 627, 0, 627, 627, 627, 1131, 627, 627, 4609883462328317738, 1131, 627, 627, 1131, 1131, 627, 627, 1131, 1131, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4610112887103951230, 0, 1131, 1131, 4609927769403905274, 4610358493973894922, 4609909902146934546, 455, 4609927545880925938, 455, 1131, 1131, 4609488068331442974, 1131, 4609610904052004282, 1131, 4609637343879017882, 4609874649139361466, 4609954234849809666, 4610358605525653218, 4609954002812384970, 4610217704887195650, 4609971646546376370, 4610235357211113450, 1, 1131, 4609655004717454698, 4609901114660746898, 4609681453134402890, 4609918758386349682, 4609945267146765626, 4610296732562405034, 4610094895250773250, 4610384805228697202, 4610601275405652934, 4611084707663427066, 4610680526301352814, 4611093598472000914, 4610446957373060642, 4610776522654021514, 5, 4466591146356774746, 4610104322549322054, 3827635381031100422, 4610253933523775734, 4610600992189657886, 4610095105490441306, 4610411442355975626, 4610209549230748730, 4610473118170043810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3853
  | decide +kernel

theorem ok_root_10_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_2.l T5_11.r suffix3853 = some suffix3950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_2.l T5_11.r ([0, 0, 3882099060907449910, 4458154798604098822, 17, 17, 627, 4305437039517621758, 1131, 4610854939739167562, 4611109905791810670, 4610846203809184562, 17, 627, 4440140563253042350, 627, 17, 17, 627, 4611171624362769462, 4610881525544696562, 4206358028255509386, 4494518208279091490, 4611030947641571786, 4575239412769880850, 4547936744359598450, 0, 627, 1131, 1131, 1131, 627, 4610599818958838378, 1131, 1131, 627, 1131, 1131, 1131, 627, 1131, 1131, 1131, 627, 627, 627, 1131, 627, 627, 627, 4610670376597584434, 627, 627, 627, 1131, 627, 627, 627, 1131, 4566073884201916562, 0, 1131, 455, 17, 455, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 4610463840545782050, 1131, 1131, 1131, 1131, 4610129709723178890, 4611206680632825914, 4610573482722818042, 4493620466363783450, 4610617583539099586, 4610793230219729138, 4611515410549037106, 17, 4611471524874966978, 4611075331649034474, 4611321415633943090, 4529922740836112546, 4610873236610749826, 4611119251842561882, 4610899719563441450, 17, 4610670643254843170, 4610863916439296082, 4610679551142655730, 4610846436064827426] ++ tail) = some tail from by
      intro tail
      rfl) suffix3950
  | decide +kernel

theorem ok_root_10_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_2.r T5_11.l suffix3950 = some suffix3954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_2.r T5_11.l ([0, 4610679869691654942, 4610191755403408562, 4610446481026020906] ++ tail) = some tail from by
      intro tail
      rfl) suffix3954
  | decide +kernel

theorem ok_root_10_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_2.r T5_11.r suffix3954 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_2.r T5_11.r ([0, 4611040027957499274, 4610652871074133898] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_10_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_2.l T5_11.l suffix3957 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_10_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_2.l T5_11.r suffix3957 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_10_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_2.r T5_11.l suffix3957 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_10_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_2.r T5_11.r suffix3957 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_10_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_2.l T5_11.l suffix3957 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_2.l T5_11.l ([4421987081270597002] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_10_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_2.l T5_11.r suffix3958 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_10_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_2.r T5_11.l suffix3958 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_10.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_10_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_2.r T5_11.r suffix3958 = some suffix3958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_10.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3958
  | decide +kernel

theorem ok_root_10_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_2.l T5_11.l suffix3958 = some suffix3959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_2.l T5_11.l ([3917232397532749830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3959
  | decide +kernel

theorem ok_root_10_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_2.l T5_11.r suffix3959 = some suffix3960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_2.l T5_11.r ([4602676311814979654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3960
  | decide +kernel

theorem ok_root_10_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_2.r T5_11.l suffix3960 = some suffix3960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3960
  | decide +kernel

theorem ok_root_10_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_2.r T5_11.r suffix3960 = some suffix3960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3960
  | decide +kernel

theorem ok_root_10_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_2.l T5_11.l suffix3960 = some suffix3961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_2.l T5_11.l ([4611058852321300910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3961
  | decide +kernel

theorem ok_root_10_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_2.l T5_11.r suffix3961 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_2.l T5_11.r ([0, 4611392604519855938, 4611110833706096690, 4610899972589237450, 4611110867898644090, 4610758930426394218, 4610934645759375258, 4610741432872048202] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_10_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_2.r T5_11.l suffix3969 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_10.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_10_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_2.r T5_11.r suffix3969 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_10.r T4_2.r T5_11.r ([4611243218036863870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_10_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_2.v).add T5_11.v) T1_5 T2_3 T3_10 T4_2 T5_11 suffix3362 = some suffix3970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_3 T3_10 T4_2 T5_11 suffix3363 = some suffix3970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_10_2_11_b0
            · exact ok_root_10_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
            · exact ok_root_10_2_11_b2
            · exact ok_root_10_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3444)
            · exact ok_root_10_2_11_b4
            · exact ok_root_10_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_10_2_11_b6
            · exact ok_root_10_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_10_2_11_b8
            · exact ok_root_10_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_10_2_11_b10
            · exact ok_root_10_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_10_2_11_b12
            · exact ok_root_10_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
            · exact ok_root_10_2_11_b14
            · exact ok_root_10_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
            · exact ok_root_10_2_11_b16
            · exact ok_root_10_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
            · exact ok_root_10_2_11_b18
            · exact ok_root_10_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_10_2_11_b20
            · exact ok_root_10_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_10_2_11_b22
            · exact ok_root_10_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
            · exact ok_root_10_2_11_b24
            · exact ok_root_10_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_10_2_11_b26
            · exact ok_root_10_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
            · exact ok_root_10_2_11_b28
            · exact ok_root_10_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_10_2_11_b30
            · exact ok_root_10_2_11_b31

theorem ok_root_10_2 : run_root_10 T4_2 suffix3292 = some suffix3970 := by
  have h12 : allH [] run_root_10_2 suffix3970 = some suffix3970 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
