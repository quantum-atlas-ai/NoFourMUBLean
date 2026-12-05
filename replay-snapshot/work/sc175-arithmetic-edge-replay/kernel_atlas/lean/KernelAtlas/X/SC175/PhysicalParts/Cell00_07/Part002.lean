import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_07.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_9_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_9.r T5_2.r suffix2754 = some suffix3071 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.l T3_10.r T4_9.r T5_2.r suffix2755 = some suffix3071
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2807)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_9_2_b7_b0
            · exact ok_root_10_9_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
            · exact ok_root_10_9_2_b7_b2
            · exact ok_root_10_9_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_10_9_2_b7_b4
            · exact ok_root_10_9_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_10_9_2_b7_b6
            · exact ok_root_10_9_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2791)
            · exact ok_root_10_9_2_b7_b8
            · exact ok_root_10_9_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_10_9_2_b7_b10
            · exact ok_root_10_9_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
            · exact ok_root_10_9_2_b7_b12
            · exact ok_root_10_9_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
            · exact ok_root_10_9_2_b7_b14
            · exact ok_root_10_9_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_10_9_2_b7_b16
            · exact ok_root_10_9_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
            · exact ok_root_10_9_2_b7_b18
            · exact ok_root_10_9_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_10_9_2_b7_b20
            · exact ok_root_10_9_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_10_9_2_b7_b22
            · exact ok_root_10_9_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
            · exact ok_root_10_9_2_b7_b24
            · exact ok_root_10_9_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_10_9_2_b7_b26
            · exact ok_root_10_9_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_10_9_2_b7_b28
            · exact ok_root_10_9_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_10_9_2_b7_b30
            · exact ok_root_10_9_2_b7_b31

theorem ok_root_10_9_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_2.l suffix3071 = some suffix3072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_2.l ([3190661823303846418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3072
  | decide +kernel

theorem ok_root_10_9_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_2.r suffix3072 = some suffix3119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_2.r ([0, 4149452004428061562, 4294006327609915898, 9, 4425764748273486962, 4608915949229938786, 4203064517816023874, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 9, 4609793106320996498, 3289046201066474670, 0, 527, 527, 527, 527, 559, 527, 527, 527, 527, 527, 527, 559, 527, 559, 527, 527, 527, 559, 527, 3460007193894792566] ++ tail) = some tail from by
      intro tail
      rfl) suffix3119
  | decide +kernel

theorem ok_root_10_9_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_2.l suffix3119 = some suffix3120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_2.l ([3271215747416841454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3120
  | decide +kernel

theorem ok_root_10_9_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_2.r suffix3120 = some suffix3306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_2.r ([0, 4329410601697328286, 3906670371963910730, 3888128207688686694, 3618413607956560522, 3307253306168594134, 0, 1479, 4050389735577131898, 559, 527, 1479, 1479, 559, 559, 559, 1479, 3950366028146736814, 4337780436252573302, 2964465807635197950, 3072968926601785342, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 4463784116658839294, 1479, 1479, 1479, 1479, 1479, 1479, 3996205802702732398, 3271101003682025470, 4517968324503403718, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 319, 319, 319, 527, 319, 319, 319, 527, 527, 527, 527, 527, 527, 527, 527, 4220721678754987310, 0, 4176270623292168466, 527, 4104221825456240930, 13, 1479, 527, 1479, 1479, 4383062371841448522, 527, 4086225019132803370, 4607741026851871934, 527, 4508714560294648982, 4203037134153202370, 319, 319, 4203133891449100618, 319, 319, 319, 319, 319, 4517932866067192466, 527, 4436885665111464602, 4185119492931238234, 4607530092409642214, 527, 4607494770732817670, 4337885638138010394, 3252722408513826486, 0, 527, 527, 559, 527, 559, 527, 559, 559, 527, 527, 3905136719689981654, 527, 559, 527, 2847064783463944190, 527, 527, 527, 527, 319, 559, 527, 559, 527, 527, 527, 527, 527, 559, 527, 559, 527, 2991372497970704382, 0, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 527, 1479, 1479, 1479, 1479, 1479, 1479, 319, 319, 1479, 319, 559, 319, 1479, 319, 1479, 527, 1479, 1479, 1479, 527, 1479, 1479, 4607969965586963718, 4364766498128436590, 3491219777796804518, 3189161926461083646, 3162465440960360446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3306
  | decide +kernel

theorem ok_root_10_9_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_2.l suffix3306 = some suffix3306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3306
  | decide +kernel

theorem ok_root_10_9_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_2.r suffix3306 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_2.r ([0, 9, 0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_10_9_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_2.l suffix3319 = some suffix3320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_2.l ([2127848062551551486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3320
  | decide +kernel

theorem ok_root_10_9_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_2.r suffix3320 = some suffix3392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_2.r ([0, 2082592318863994878, 1857887275540365310, 1740327260463271934, 2268601864109834238, 1920084994216734718, 0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 1568847882295422974, 0, 559, 559, 1479, 1479, 559, 559, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 1479, 559, 559, 1479, 1479, 559, 559, 1479, 1479, 1479, 559, 1479, 1479, 559, 559, 1479, 1479, 682458068549672718, 610021847190986750, 232089146913464294, 2127189124968386558, 1811980801371320318, 916196339191414782] ++ tail) = some tail from by
      intro tail
      rfl) suffix3392
  | decide +kernel

theorem ok_root_10_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.l suffix3392 = some suffix3494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.l ([0, 9, 4041287371952158690, 3608427451030928210, 0, 759, 759, 759, 759, 759, 559, 759, 559, 759, 759, 759, 559, 759, 559, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 9, 0, 559, 559, 559, 559, 559, 559, 559, 9, 9, 759, 9, 2334099586175905030, 9, 9, 559, 2658454816290622558, 0, 559, 559, 759, 559, 559, 559, 759, 559, 559, 559, 759, 559, 559, 559, 559, 559, 759, 759, 759, 759, 759, 559, 759, 759, 759, 559, 759, 759, 559, 759, 559, 3824754276441676258, 3986588807363934962, 9, 3009585924795116582, 4077043902404417218, 4130765559644026922, 2955903944606373962, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 2468763303580061150, 759, 3869495904246937946, 4022239733160295034, 3090615963212458578, 2982234825730001842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3494
  | decide +kernel

theorem ok_root_10_9_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix3495 = some suffix3528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l ([0, 4572974418543711586, 4267204633501053830, 559, 559, 559, 559, 559, 559, 4563571600854611810, 4437936798600951106, 559, 559, 559, 559, 559, 559, 4608968082772145410, 4348251834649662206, 1015, 1015, 4608871763462296850, 4609601401947885830, 1015, 1015, 4599547672896993050, 1015, 1015, 1015, 4581296286170347546, 4590936366774219938, 1015, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3528
  | decide +kernel

theorem ok_root_10_9_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix3528 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r ([0, 4042402884576907766, 1, 3997287723449152190, 3835457204328460670, 559, 1, 559, 559, 4168151830019912606, 3961338091259105846, 4114064654043059242, 3925238925479113446, 559, 4033729988547620870, 559, 559, 1, 1015, 1, 1, 1, 1015, 1, 4240200628006802198, 1, 1015, 1015, 4501558939925524758, 1, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

theorem ok_root_10_9_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix3560 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l ([0, 559, 559, 759, 319, 559, 559, 559, 319, 559, 559, 759, 319, 559, 559, 559, 319, 759, 1015, 759, 319, 759, 559, 759, 759, 1015, 1015, 759, 319, 559, 559, 759, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_10_9_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix3593 = some suffix3626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r ([0, 319, 319, 319, 319, 559, 559, 319, 319, 319, 319, 319, 319, 559, 319, 319, 319, 1015, 1015, 319, 319, 1015, 1015, 319, 319, 1015, 319, 319, 319, 559, 1015, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3626
  | decide +kernel

theorem ok_root_10_9_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix3626 = some suffix3659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 4401540200719611322, 4033432058829664262, 559, 559, 2487767838080010426, 559, 559, 559, 9, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3659
  | decide +kernel

theorem ok_root_10_9_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix3659 = some suffix3692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 3227727711525617670, 1, 559, 2966703565569515526, 2282311710920228870, 1, 559, 559, 4146398042517696518, 3236761213185261574, 559, 559, 559, 2354386776952193030, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3692
  | decide +kernel

theorem ok_root_10_9_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix3692 = some suffix3725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3725
  | decide +kernel

theorem ok_root_10_9_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix3725 = some suffix3758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r ([0, 559, 559, 319, 319, 559, 559, 559, 559, 559, 559, 319, 319, 559, 559, 559, 559, 559, 559, 559, 319, 559, 559, 559, 559, 559, 559, 319, 319, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3758
  | decide +kernel

theorem ok_root_10_9_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix3758 = some suffix3759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l ([4464493477702276930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3759
  | decide +kernel

theorem ok_root_10_9_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix3759 = some suffix3760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r ([4609364559394657014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3760
  | decide +kernel

theorem ok_root_10_9_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix3760 = some suffix3793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l ([0, 4590201798056212818, 559, 759, 319, 559, 559, 559, 319, 4562872594457426586, 4527212941673494786, 4589867692357319338, 4563215247409674530, 559, 559, 559, 559, 1015, 1015, 759, 319, 759, 559, 759, 559, 1015, 1015, 1015, 1015, 1015, 1015, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix3793
  | decide +kernel

theorem ok_root_10_9_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix3793 = some suffix3826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r ([0, 527, 319, 319, 319, 559, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 319, 1015, 527, 319, 319, 559, 1015, 319, 319, 527, 527, 319, 319, 1015, 527, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3826
  | decide +kernel

theorem ok_root_10_9_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix3826 = some suffix3852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 9, 4166820933777619274, 559, 559, 9, 559, 559, 559, 9, 9, 559, 9, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3852
  | decide +kernel

theorem ok_root_10_9_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix3852 = some suffix3884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 1587, 559, 559, 559, 559, 559, 1587, 1587, 559, 559, 559, 2651418176102703110, 559, 559, 1587, 1587, 559, 1587, 9, 1587, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3884
  | decide +kernel

theorem ok_root_10_9_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix3884 = some suffix3917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l ([0, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3917
  | decide +kernel

theorem ok_root_10_9_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix3917 = some suffix3950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r ([0, 559, 559, 319, 319, 559, 559, 559, 559, 559, 527, 527, 319, 559, 559, 559, 527, 559, 559, 319, 319, 559, 559, 559, 559, 559, 527, 559, 319, 559, 559, 559, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix3950
  | decide +kernel

theorem ok_root_10_9_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix3950 = some suffix3951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l ([4410987050770100606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3951
  | decide +kernel

theorem ok_root_10_9_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix3951 = some suffix3952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r ([3682116404472156166] ++ tail) = some tail from by
      intro tail
      rfl) suffix3952
  | decide +kernel

theorem ok_root_10_9_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix3952 = some suffix3980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l ([0, 1015, 1015, 759, 1015, 759, 1015, 759, 759, 1015, 1015, 759, 1015, 759, 1015, 759, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix3980
  | decide +kernel

theorem ok_root_10_9_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix3980 = some suffix4012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r ([0, 1015, 1015, 319, 319, 1015, 1015, 1015, 319, 1015, 1015, 319, 319, 1015, 1015, 319, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4012
  | decide +kernel

theorem ok_root_10_9_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix4012 = some suffix4013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l ([2524254323995439126] ++ tail) = some tail from by
      intro tail
      rfl) suffix4013
  | decide +kernel

theorem ok_root_10_9_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix4013 = some suffix4043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r ([0, 1, 1015, 1, 1, 1, 2313780629544337414, 1, 3790220207376805894, 1, 1015, 1015, 2525115248120225798, 1, 1015, 3061281359250153478, 1, 1015, 1015, 1, 2147023548288245766, 1, 1, 1, 1015, 1015, 2461950521408323590, 1, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4043
  | decide +kernel

theorem ok_root_10_9_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix4043 = some suffix4076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l ([0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 559, 759, 559, 1015, 1015, 759, 759, 1218060246526718910, 1015, 759, 759, 1015, 1015, 759, 759, 759, 1015, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix4076
  | decide +kernel

theorem ok_root_10_9_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix4076 = some suffix4109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r ([0, 1015, 1015, 759, 1015, 1015, 2102255335033847814, 759, 1015, 1015, 1015, 759, 319, 559, 559, 559, 559, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 759, 1015, 1015, 1015, 759, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4109
  | decide +kernel

theorem ok_root_10_9_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix4109 = some suffix4110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l ([4527170519635588594] ++ tail) = some tail from by
      intro tail
      rfl) suffix4110
  | decide +kernel

theorem ok_root_10_9_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix4110 = some suffix4111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r ([4609048497222553838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4111
  | decide +kernel

theorem ok_root_10_9_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix4111 = some suffix4135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l ([0, 1015, 1015, 1015, 1015, 1015, 1015, 759, 759, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 1015, 1015, 759, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4135
  | decide +kernel

theorem ok_root_10_9_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix4135 = some suffix4168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r ([0, 1015, 1015, 319, 319, 1015, 1015, 319, 319, 1015, 1015, 1015, 319, 1015, 1015, 1015, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4168
  | decide +kernel

theorem ok_root_10_9_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix4168 = some suffix4169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l ([3347607998543406194] ++ tail) = some tail from by
      intro tail
      rfl) suffix4169
  | decide +kernel

theorem ok_root_10_9_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix4169 = some suffix4202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r ([0, 4608846118120280798, 3781230523090948102, 1015, 1015, 3226358537997804414, 2597190279893041158, 1015, 1015, 4499814575780001866, 1587, 1015, 1015, 3126368245941553818, 3298442520691966710, 1015, 1015, 1015, 1, 1015, 1015, 3082252146426061366, 2534016757071372294, 1015, 1015, 4607760349624522610, 4608802258228810102, 1015, 1015, 3162247741307480522, 3181322542462099878, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4202
  | decide +kernel

theorem ok_root_10_9_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix4202 = some suffix4235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l ([0, 759, 759, 759, 759, 759, 559, 759, 559, 1015, 1015, 759, 759, 9, 559, 759, 559, 1015, 1015, 759, 759, 1015, 1015, 759, 759, 1015, 1015, 759, 759, 1015, 1015, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix4235
  | decide +kernel

theorem ok_root_10_9_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix4235 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r ([0, 1015, 1015, 559, 319, 559, 559, 559, 559, 1015, 1015, 759, 319, 559, 559, 559, 559, 1015, 1015, 759, 1015, 1015, 1015, 759, 1015, 1015, 1015, 1015, 1015, 1015, 1015, 759, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_10_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.r suffix3494 = some suffix4268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.r suffix3495 = some suffix4268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3950)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_10_9_2_b17_b0
            · exact ok_root_10_9_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3593)
            · exact ok_root_10_9_2_b17_b2
            · exact ok_root_10_9_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3659)
            · exact ok_root_10_9_2_b17_b4
            · exact ok_root_10_9_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_10_9_2_b17_b6
            · exact ok_root_10_9_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
            · exact ok_root_10_9_2_b17_b8
            · exact ok_root_10_9_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
            · exact ok_root_10_9_2_b17_b10
            · exact ok_root_10_9_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
            · exact ok_root_10_9_2_b17_b12
            · exact ok_root_10_9_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_10_9_2_b17_b14
            · exact ok_root_10_9_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3951)
            · exact ok_root_10_9_2_b17_b16
            · exact ok_root_10_9_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_10_9_2_b17_b18
            · exact ok_root_10_9_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4013)
            · exact ok_root_10_9_2_b17_b20
            · exact ok_root_10_9_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
            · exact ok_root_10_9_2_b17_b22
            · exact ok_root_10_9_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
            · exact ok_root_10_9_2_b17_b24
            · exact ok_root_10_9_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4135)
            · exact ok_root_10_9_2_b17_b26
            · exact ok_root_10_9_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
            · exact ok_root_10_9_2_b17_b28
            · exact ok_root_10_9_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_10_9_2_b17_b30
            · exact ok_root_10_9_2_b17_b31

theorem ok_root_10_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_9.r T5_2.l suffix4268 = some suffix4347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_9.r T5_2.l ([0, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 3761407293715840038, 2342837710025133702, 0, 759, 559, 759, 759, 759, 559, 759, 759, 759, 559, 759, 759, 759, 559, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 0, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 759, 4211275644882861206, 4093926478700346822, 2838057549606923838, 2513516575427923966, 3932351638823500226, 0, 759, 759, 759, 759, 759, 759, 759, 759, 1414383703948705790, 4156828331695627250, 2792564620352683454, 2422943746802982758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4347
  | decide +kernel

theorem ok_root_10_9_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.l suffix4348 = some suffix4381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.l ([0, 319, 319, 319, 319, 559, 319, 759, 319, 319, 319, 319, 319, 559, 319, 319, 319, 759, 319, 759, 319, 759, 319, 759, 319, 759, 319, 319, 319, 759, 319, 759, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4381
  | decide +kernel

theorem ok_root_10_9_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.r suffix4381 = some suffix4414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4414
  | decide +kernel

theorem ok_root_10_9_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.l suffix4414 = some suffix4443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.l ([0, 759, 319, 319, 759, 319, 759, 319, 319, 319, 4167210647756003506, 319, 759, 319, 759, 319, 759, 319, 759, 319, 759, 319, 759, 319, 319, 759, 319, 759, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4443
  | decide +kernel

theorem ok_root_10_9_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.r suffix4443 = some suffix4476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4476
  | decide +kernel

theorem ok_root_10_9_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.l suffix4476 = some suffix4509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.l ([0, 559, 319, 759, 319, 559, 559, 559, 559, 559, 319, 559, 319, 559, 559, 559, 559, 759, 559, 759, 319, 559, 559, 759, 759, 559, 319, 759, 319, 559, 559, 759, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix4509
  | decide +kernel

theorem ok_root_10_9_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.r suffix4509 = some suffix4542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.r ([0, 319, 319, 319, 319, 559, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 559, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4542
  | decide +kernel

theorem ok_root_10_9_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.l suffix4542 = some suffix4575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.l ([0, 759, 319, 759, 759, 759, 759, 759, 759, 759, 319, 759, 319, 759, 559, 759, 759, 759, 319, 759, 759, 759, 759, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix4575
  | decide +kernel

theorem ok_root_10_9_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.r suffix4575 = some suffix4608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.r ([0, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4608
  | decide +kernel

theorem ok_root_10_9_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.l suffix4608 = some suffix4641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.l ([0, 759, 319, 319, 319, 559, 319, 759, 319, 4607855608207497914, 319, 4607820338045098698, 319, 759, 319, 759, 319, 759, 319, 759, 319, 759, 319, 759, 319, 4607758962870147762, 319, 759, 319, 759, 319, 759, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4641
  | decide +kernel

theorem ok_root_10_9_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.r suffix4641 = some suffix4674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4674
  | decide +kernel

theorem ok_root_10_9_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.l suffix4674 = some suffix4703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.l ([0, 759, 319, 4365003993189702082, 319, 759, 319, 759, 319, 4607785059301161698, 319, 319, 759, 319, 759, 319, 759, 319, 319, 759, 319, 759, 319, 319, 319, 759, 319, 759, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4703
  | decide +kernel

theorem ok_root_10_9_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.r suffix4703 = some suffix4736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4736
  | decide +kernel

theorem ok_root_10_9_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.l suffix4736 = some suffix4769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.l ([0, 559, 319, 559, 319, 559, 559, 559, 559, 559, 559, 759, 319, 559, 559, 559, 559, 559, 319, 759, 319, 559, 559, 559, 559, 759, 559, 759, 319, 559, 559, 759, 559] ++ tail) = some tail from by
      intro tail
      rfl) suffix4769
  | decide +kernel

theorem ok_root_10_9_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.r suffix4769 = some suffix4802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 559, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix4802
  | decide +kernel

theorem ok_root_10_9_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.l suffix4802 = some suffix4835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.l ([0, 759, 319, 759, 319, 759, 559, 759, 759, 759, 319, 759, 319, 759, 559, 759, 759, 759, 319, 759, 319, 759, 319, 759, 759, 759, 319, 759, 319, 759, 759, 759, 759] ++ tail) = some tail from by
      intro tail
      rfl) suffix4835
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
