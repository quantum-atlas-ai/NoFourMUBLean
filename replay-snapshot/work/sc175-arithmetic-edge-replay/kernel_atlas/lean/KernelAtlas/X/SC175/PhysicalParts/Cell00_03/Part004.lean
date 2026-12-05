import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_03.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_3.v).add T5_0.v) T1_0 T2_3 T3_8 T4_3 T5_0 suffix371 = some suffix4890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_8 T4_3 T5_0 suffix372 = some suffix4890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_8_3_0_b0
            · exact ok_root_8_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_3_0_b2
            · exact ok_root_8_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_8_3_0_b4
            · exact ok_root_8_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
            · exact ok_root_8_3_0_b6
            · exact ok_root_8_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_8_3_0_b8
            · exact ok_root_8_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
            · exact ok_root_8_3_0_b10
            · exact ok_root_8_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_8_3_0_b12
            · exact ok_root_8_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_8_3_0_b14
            · exact ok_root_8_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
            · exact ok_root_8_3_0_b16
            · exact ok_root_8_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
            · exact ok_root_8_3_0_b18
            · exact ok_root_8_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_8_3_0_b20
            · exact ok_root_8_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_8_3_0_b22
            · exact ok_root_8_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2490)
            · exact ok_root_8_3_0_b24
            · exact ok_root_8_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
            · exact ok_root_8_3_0_b26
            · exact ok_root_8_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3546)
            · exact ok_root_8_3_0_b28
            · exact ok_root_8_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_8_3_0_b30
            · exact ok_root_8_3_0_b31

theorem ok_root_8_3_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_1.l suffix4891 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_1.l ([0, 3386714639853235294, 3305649992731712742, 3368700211388173218, 3305649941267799062, 3152527360654819110, 3413735984230891062, 3224585070648287038, 3242599293165247902, 3481289944449715334, 3179549066061512238, 3332671388791758174, 3643674180542537078] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_8_3_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_1.r suffix4904 = some suffix4905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_1.r ([4058602423923514918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4905
  | decide +kernel

theorem ok_root_8_3_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_1.l suffix4905 = some suffix5000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_1.l ([0, 21, 21, 3517319132000365570, 4609418796163111278, 21, 21, 3490297500019165978, 21, 21, 4608951637213752326, 4607698264773802986, 4609378346161928606, 21, 4609176109165493986, 3959356441537551670, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 4609712439289535178, 4608564850075425238, 21, 21, 21, 0, 107, 107, 107, 107, 107, 107, 21, 107, 3314657320860908370, 21, 107, 107, 107, 3679448320176323662, 107, 107, 107, 3404728974784396662, 107, 107, 3508311924549868274, 21, 107, 107, 3296642905246850034, 3553347693776780350, 107, 107, 4400049773093067862, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 4609264083753072890] ++ tail) = some tail from by
      intro tail
      rfl) suffix5000
  | decide +kernel

theorem ok_root_8_3_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_1.r suffix5000 = some suffix5001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_1.r ([4608906958664587946] ++ tail) = some tail from by
      intro tail
      rfl) suffix5001
  | decide +kernel

theorem ok_root_8_3_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_1.l suffix5001 = some suffix5002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_1.l ([3463645025039031902] ++ tail) = some tail from by
      intro tail
      rfl) suffix5002
  | decide +kernel

theorem ok_root_8_3_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_1.r suffix5002 = some suffix5002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5002
  | decide +kernel

theorem ok_root_8_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_1.l suffix5002 = some suffix5120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_1.l ([0, 3341678961423457526, 4609771103320107926, 4309952181915647006, 3215578618130849270, 3350686083469687794, 3562355334298512066, 4093779511446362786, 5, 3287636014818761774, 5, 3098546119811129342, 5, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 4488550806118735106, 2495741000429870958, 3209723107761725162, 5, 3305650027099643262, 3562917233325776062, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 2963473504676093662, 5, 0, 107, 107, 107, 107, 107, 107, 107, 5, 2774226017815948486, 5, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 2504010100629733094, 5, 107, 107, 0, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5120
  | decide +kernel

theorem ok_root_8_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_1.r suffix5120 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_1.r ([3681527213263428298] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

theorem ok_root_8_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_1.l suffix5121 = some suffix5125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_1.l ([0, 3544340296426031930, 3413736113465867266, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5125
  | decide +kernel

theorem ok_root_8_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_1.r suffix5125 = some suffix5125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5125
  | decide +kernel

theorem ok_root_8_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_1.l suffix5125 = some suffix5147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_1.l ([0, 21, 21, 21, 21, 3679448422593849986, 4264915636394138234, 0, 107, 107, 107, 107, 107, 107, 107, 107, 719, 21, 107, 21, 3715477168232753490, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5147
  | decide +kernel

theorem ok_root_8_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_1.r suffix5147 = some suffix5148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_1.r ([4608370895487760514] ++ tail) = some tail from by
      intro tail
      rfl) suffix5148
  | decide +kernel

theorem ok_root_8_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_1.l suffix5148 = some suffix5149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_1.l ([3413736096419822862] ++ tail) = some tail from by
      intro tail
      rfl) suffix5149
  | decide +kernel

theorem ok_root_8_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_1.r suffix5149 = some suffix5149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5149
  | decide +kernel

theorem ok_root_8_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_1.l suffix5149 = some suffix5237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_1.l ([0, 3359693214097402658, 3553348049337493970, 21, 5, 3341679073076251402, 5, 21, 3278628481101888306, 3377707758560438834, 3431750705139792842, 3895620913588124702, 0, 107, 107, 107, 107, 107, 107, 107, 107, 21, 21, 107, 3395722182714042874, 21, 3508312233293293810, 21, 107, 107, 107, 107, 107, 107, 107, 107, 107, 21, 107, 107, 719, 3670441395506502170, 107, 107, 4544138899232258442, 3206570981586263294, 5, 0, 3134513601827670898, 5, 107, 107, 5, 2972384238320692154, 1299, 3233592690617813706, 5, 3305650361722194434, 3499304845529237986, 5, 5, 3116499289058355954, 5, 107, 107, 107, 107, 2801247461371968854, 5, 107, 107, 719, 3422743583462693706, 107, 107, 3008412881097931830, 5, 3035434598811208594, 3287635792000441218, 3751787320655748026, 3499304613768661650, 3832570596005755586, 3778527807619451050, 4373002302266357778, 3323664434526362530, 5, 3458772508953627242, 3895621188340521570] ++ tail) = some tail from by
      intro tail
      rfl) suffix5237
  | decide +kernel

theorem ok_root_8_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_1.r suffix5237 = some suffix5238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_1.r ([3860950391378156090] ++ tail) = some tail from by
      intro tail
      rfl) suffix5238
  | decide +kernel

theorem ok_root_8_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_1.l suffix5238 = some suffix5257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_1.l ([0, 1, 3108316848614760446, 1, 2577195996006457342, 3296800037069471742, 3904627176028880670, 4239083646675328318, 2954852195826147294, 3269892900208639998, 3397105159459839310, 1, 2308525824784232078, 1, 2848113501741293566, 2974724318368828362, 1, 2461234985320235006, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5257
  | decide +kernel

theorem ok_root_8_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_1.r suffix5257 = some suffix5258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_1.r ([3425057892767595630] ++ tail) = some tail from by
      intro tail
      rfl) suffix5258
  | decide +kernel

theorem ok_root_8_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_1.l suffix5258 = some suffix5480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_1.l ([0, 4256627993240367102, 3582710268294212090, 4609187942364932138, 3601120490684303018, 0, 107, 107, 107, 107, 107, 3063421891403324886, 107, 107, 107, 2649231772222496366, 107, 107, 1, 107, 1, 107, 3546572114852405246, 2488283555864518126, 107, 107, 1, 1, 107, 107, 3407043494949338390, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 4610239221105286438, 4608700300325149658, 4023781557051566130, 4609206294239586614, 3916240523427325122, 0, 107, 3544937667307248830, 107, 107, 107, 3054212768459660694, 107, 107, 3634412478136023946, 4057969827380206466, 107, 107, 3278628386679233822, 3472704537838492846, 107, 107, 4010007263830233086, 3136397290709720150, 107, 107, 3424755267711135742, 2586897271727594902, 107, 107, 4608405283362299770, 3798021815863917194, 107, 4194733831733671666, 703, 3135958228785962062, 107, 107, 4167527309764524954, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 13, 107, 107, 3393902129241398954, 3700591106042858562, 2849283530168954878, 13, 3327381675043618382, 13, 3780578378888039666, 13, 4105308142394198670, 13, 0, 703, 13, 3749506179674377998, 13, 703, 1984829602920570142, 107, 2129125110434556442, 703, 13, 703, 4104872736610585910, 703, 2641933056344374074, 703, 2732286403257919618, 703, 13, 703, 13, 703, 1, 703, 13, 703, 13, 703, 13, 703, 703, 703, 703, 2822314414870825130, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 13, 13, 107, 107, 13, 107, 107, 703, 13, 2616006450349191790, 13, 703, 13, 107, 107, 3911978814700878786] ++ tail) = some tail from by
      intro tail
      rfl) suffix5480
  | decide +kernel

theorem ok_root_8_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_1.r suffix5480 = some suffix5481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_1.r ([3344468088372930834] ++ tail) = some tail from by
      intro tail
      rfl) suffix5481
  | decide +kernel

theorem ok_root_8_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_1.l suffix5481 = some suffix5492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_1.l ([0, 1, 1, 2684944235974631286, 2892869753750166838, 2298070212081098414, 1, 1, 1830723430811607038, 2434723758972345726, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5492
  | decide +kernel

theorem ok_root_8_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_1.r suffix5492 = some suffix5492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5492
  | decide +kernel

theorem ok_root_8_3_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.l suffix5493 = some suffix5510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.l ([0, 107, 107, 1, 107, 107, 1, 107, 107, 107, 1, 1, 107, 107, 1, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5510
  | decide +kernel

theorem ok_root_8_3_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.r suffix5510 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.r ([2659438225528987070] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_8_3_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.l suffix5511 = some suffix5531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5531
  | decide +kernel

theorem ok_root_8_3_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.r suffix5531 = some suffix5532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.r ([4169449566434762694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5532
  | decide +kernel

theorem ok_root_8_3_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.l suffix5532 = some suffix5533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.l ([1542177777435000830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5533
  | decide +kernel

theorem ok_root_8_3_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.r suffix5533 = some suffix5533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5533
  | decide +kernel

theorem ok_root_8_3_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.l suffix5533 = some suffix5540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5540
  | decide +kernel

theorem ok_root_8_3_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.r suffix5540 = some suffix5541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.r ([1975621106240855582] ++ tail) = some tail from by
      intro tail
      rfl) suffix5541
  | decide +kernel

theorem ok_root_8_3_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.l suffix5541 = some suffix5574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.l ([0, 107, 2703081745695120918, 107, 107, 2252326898732376062, 5, 107, 107, 719, 3063053125339323750, 107, 107, 2657290302766718790, 2765982813013417422, 107, 107, 1901797425153212414, 2226583385420078662, 107, 107, 1, 1, 107, 107, 703, 2685607560005819734, 107, 107, 719, 2370391096665578982, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5574
  | decide +kernel

theorem ok_root_8_3_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.r suffix5574 = some suffix5575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.r ([3163269874071903422] ++ tail) = some tail from by
      intro tail
      rfl) suffix5575
  | decide +kernel

theorem ok_root_8_3_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.l suffix5575 = some suffix5608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5608
  | decide +kernel

theorem ok_root_8_3_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.r suffix5608 = some suffix5636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.r ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5636
  | decide +kernel

theorem ok_root_8_3_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.l suffix5636 = some suffix5637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.l ([2162909575299211222] ++ tail) = some tail from by
      intro tail
      rfl) suffix5637
  | decide +kernel

theorem ok_root_8_3_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.r suffix5637 = some suffix5638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.r ([2595931348526963974] ++ tail) = some tail from by
      intro tail
      rfl) suffix5638
  | decide +kernel

theorem ok_root_8_3_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix5638 = some suffix5671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5671
  | decide +kernel

theorem ok_root_8_3_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix5671 = some suffix5690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.r ([0, 107, 107, 107, 107, 107, 107, 5, 107, 107, 107, 107, 107, 5, 107, 107, 5, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5690
  | decide +kernel

theorem ok_root_8_3_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.l suffix5690 = some suffix5691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.l ([2250397753153785854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5691
  | decide +kernel

theorem ok_root_8_3_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.r suffix5691 = some suffix5692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.r ([1958049897077513326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5692
  | decide +kernel

theorem ok_root_8_3_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.l suffix5692 = some suffix5705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 8608113294609710, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5705
  | decide +kernel

theorem ok_root_8_3_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.r suffix5705 = some suffix5706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.r ([2039281815739959794] ++ tail) = some tail from by
      intro tail
      rfl) suffix5706
  | decide +kernel

theorem ok_root_8_3_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.l suffix5706 = some suffix5707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5707
  | decide +kernel

theorem ok_root_8_3_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.r suffix5707 = some suffix5707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5707
  | decide +kernel

theorem ok_root_8_3_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.l suffix5707 = some suffix5708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.l ([8467641707966374] ++ tail) = some tail from by
      intro tail
      rfl) suffix5708
  | decide +kernel

theorem ok_root_8_3_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.r suffix5708 = some suffix5709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.r ([1175083268765949190] ++ tail) = some tail from by
      intro tail
      rfl) suffix5709
  | decide +kernel

theorem ok_root_8_3_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.l suffix5709 = some suffix5741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.l ([0, 703, 1, 107, 107, 703, 1, 107, 1043622111173681046, 703, 703, 107, 719, 703, 1884916263382162966, 703, 719, 703, 703, 703, 1364032143093934794, 703, 703, 1, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix5741
  | decide +kernel

theorem ok_root_8_3_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.r suffix5741 = some suffix5742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.r ([2471139197395319634] ++ tail) = some tail from by
      intro tail
      rfl) suffix5742
  | decide +kernel

theorem ok_root_8_3_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.l suffix5742 = some suffix5775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5775
  | decide +kernel

theorem ok_root_8_3_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.r suffix5775 = some suffix5798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.r ([0, 107, 107, 107, 107, 107, 13, 107, 107, 107, 2399341088294697234, 107, 107, 13, 107, 13, 107, 13, 107, 107, 1913277783662242026, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5798
  | decide +kernel

theorem ok_root_8_3_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.l suffix5798 = some suffix5818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.l ([0, 1, 1, 1, 1, 703, 1, 703, 719, 1, 719, 1, 703, 703, 703, 703, 703, 703, 703, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5818
  | decide +kernel

theorem ok_root_8_3_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.r suffix5818 = some suffix5819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.r ([1912631940972813726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5819
  | decide +kernel

theorem ok_root_8_3_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix5819 = some suffix5851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 160592840853708798, 1, 107, 107, 107, 107, 107, 107, 719, 719, 107, 107, 719, 27017465213902438, 107, 107, 1, 8256982152432950, 107, 703, 719, 107, 107, 719, 719, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5851
  | decide +kernel

theorem ok_root_8_3_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix5851 = some suffix5868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.r ([0, 107, 107, 107, 107, 2102165094413933354, 107, 107, 1435233174824164862, 107, 107, 107, 1445070548392336154, 107, 107, 756283688546860598, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5868
  | decide +kernel

theorem ok_root_8_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.l suffix5492 = some suffix5868 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.l suffix5493 = some suffix5868
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5690)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5541)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5510)
            · exact ok_root_8_3_1_b22_b0
            · exact ok_root_8_3_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
            · exact ok_root_8_3_1_b22_b2
            · exact ok_root_8_3_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5533)
            · exact ok_root_8_3_1_b22_b4
            · exact ok_root_8_3_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_8_3_1_b22_b6
            · exact ok_root_8_3_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5574)
            · exact ok_root_8_3_1_b22_b8
            · exact ok_root_8_3_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5608)
            · exact ok_root_8_3_1_b22_b10
            · exact ok_root_8_3_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
            · exact ok_root_8_3_1_b22_b12
            · exact ok_root_8_3_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
            · exact ok_root_8_3_1_b22_b14
            · exact ok_root_8_3_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5691)
            · exact ok_root_8_3_1_b22_b16
            · exact ok_root_8_3_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
            · exact ok_root_8_3_1_b22_b18
            · exact ok_root_8_3_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5707)
            · exact ok_root_8_3_1_b22_b20
            · exact ok_root_8_3_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5708)
            · exact ok_root_8_3_1_b22_b22
            · exact ok_root_8_3_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5741)
            · exact ok_root_8_3_1_b22_b24
            · exact ok_root_8_3_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5775)
            · exact ok_root_8_3_1_b22_b26
            · exact ok_root_8_3_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5818)
            · exact ok_root_8_3_1_b22_b28
            · exact ok_root_8_3_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_8_3_1_b22_b30
            · exact ok_root_8_3_1_b22_b31

theorem ok_root_8_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.r suffix5868 = some suffix5869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.r ([3299766344039758578] ++ tail) = some tail from by
      intro tail
      rfl) suffix5869
  | decide +kernel

theorem ok_root_8_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_1.l suffix5869 = some suffix5886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_1.l ([0, 3598382899743309230, 4129807243498515362, 3413735650178997942, 3697462237624491350, 3878431931074878558, 4255908093354150170, 3859591824294132458, 3644775501086293334, 3591427196521695442, 3153813614763187998, 3563939406413241646, 3263130617139493346, 4149600871709025762, 4067336133841829134, 4419056159672809794, 3744672729850075194] ++ tail) = some tail from by
      intro tail
      rfl) suffix5886
  | decide +kernel

theorem ok_root_8_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_1.r suffix5886 = some suffix5886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5886
  | decide +kernel

theorem ok_root_8_3_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.l suffix5887 = some suffix5888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.l ([4608309256907729222] ++ tail) = some tail from by
      intro tail
      rfl) suffix5888
  | decide +kernel

theorem ok_root_8_3_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.r suffix5888 = some suffix5889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.r ([4518852060897469954] ++ tail) = some tail from by
      intro tail
      rfl) suffix5889
  | decide +kernel

theorem ok_root_8_3_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.l suffix5889 = some suffix5890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.l ([4608758024686200678] ++ tail) = some tail from by
      intro tail
      rfl) suffix5890
  | decide +kernel

theorem ok_root_8_3_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.r suffix5890 = some suffix5891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5891
  | decide +kernel

theorem ok_root_8_3_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.l suffix5891 = some suffix5924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.l ([0, 3868599530053065218, 4409030713270245890, 719, 21, 719, 3895691102199487418, 107, 4382009252760598954, 4039736204341586106, 21, 21, 21, 3724484470842923586, 4093779099888376410, 719, 4490095652374173746, 4517116966720690610, 4239075658212620426, 719, 4608722181735568658, 703, 3698516773448981234, 719, 719, 4607356050634299226, 4572109063022204634, 719, 4608564238348469266, 719, 4283571317459917178, 719, 719] ++ tail) = some tail from by
      intro tail
      rfl) suffix5924
  | decide +kernel

theorem ok_root_8_3_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.r suffix5924 = some suffix5925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.r ([4608343923931601186] ++ tail) = some tail from by
      intro tail
      rfl) suffix5925
  | decide +kernel

theorem ok_root_8_3_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.r T5_1.l.l suffix5925 = some suffix5957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.r T5_1.l.l ([0, 107, 107, 107, 107, 107, 107, 107, 107, 719, 21, 107, 107, 719, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 719, 21, 719, 21, 719, 719, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix5957
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
