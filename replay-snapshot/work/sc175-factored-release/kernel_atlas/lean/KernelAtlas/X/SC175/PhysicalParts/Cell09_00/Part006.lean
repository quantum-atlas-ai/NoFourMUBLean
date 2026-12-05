import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_00.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_6_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.r suffix7137 = some suffix7463 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.r suffix7138 = some suffix7463
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_7_6_10_b29_b0
            · exact ok_root_7_6_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7210)
            · exact ok_root_7_6_10_b29_b2
            · exact ok_root_7_6_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7244)
            · exact ok_root_7_6_10_b29_b4
            · exact ok_root_7_6_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7277)
            · exact ok_root_7_6_10_b29_b6
            · exact ok_root_7_6_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
            · exact ok_root_7_6_10_b29_b8
            · exact ok_root_7_6_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
            · exact ok_root_7_6_10_b29_b10
            · exact ok_root_7_6_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_7_6_10_b29_b12
            · exact ok_root_7_6_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
            · exact ok_root_7_6_10_b29_b14
            · exact ok_root_7_6_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
            · exact ok_root_7_6_10_b29_b16
            · exact ok_root_7_6_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_7_6_10_b29_b18
            · exact ok_root_7_6_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_7_6_10_b29_b20
            · exact ok_root_7_6_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_7_6_10_b29_b22
            · exact ok_root_7_6_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7448)
            · exact ok_root_7_6_10_b29_b24
            · exact ok_root_7_6_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7454)
            · exact ok_root_7_6_10_b29_b26
            · exact ok_root_7_6_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
            · exact ok_root_7_6_10_b29_b28
            · exact ok_root_7_6_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_7_6_10_b29_b30
            · exact ok_root_7_6_10_b29_b31

theorem ok_root_7_6_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_10.l suffix7463 = some suffix7464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_10.l ([6476468015709654] ++ tail) = some tail from by
      intro tail
      rfl) suffix7464
  | decide +kernel

theorem ok_root_7_6_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_10.r suffix7464 = some suffix7563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.r T4_6.r T5_10.r ([0, 6608375202479174, 0, 575, 435, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 1873828768460283902, 435, 575, 575, 435, 575, 7787437198998606, 435, 987, 575, 87838563814604606, 548442962652061102, 0, 987, 575, 987, 575, 987, 987, 987, 987, 575, 987, 575, 987, 575, 987, 575, 1134218674386160974, 435, 575, 1327952580250447142, 1544213108545891758, 1, 764783154000743606, 435, 987, 575, 1089147708488740038, 1282863884728028470, 1228855822032104782, 503766626939781094, 6784761082698338, 0, 575, 575, 575, 575, 575, 575, 575, 575, 6424813177927602, 575, 575, 7189780411742690, 575, 7119368843737538, 575, 6371942038378498, 435, 575, 7453486731295458, 435, 575, 575, 575, 575, 6827968730643346, 7923536097484006, 395373463548788094, 8046063100681726, 2207279588441062758, 1309638633542364718, 6995230951726254, 800609314463010110, 296293842250186318] ++ tail) = some tail from by
      intro tail
      rfl) suffix7563
  | decide +kernel

theorem ok_root_7_6_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_6.v).add T5_10.v) T1_9 T2_0 T3_7 T4_6 T5_10 suffix2844 = some suffix7563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_0 T3_7 T4_6 T5_10 suffix2845 = some suffix7563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6485)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5016)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
            · exact ok_root_7_6_10_b0
            · exact ok_root_7_6_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3495)
            · exact ok_root_7_6_10_b2
            · exact ok_root_7_6_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3847)
            · exact ok_root_7_6_10_b4
            · exact ok_root_7_6_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_7_6_10_b6
            · exact ok_root_7_6_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_7_6_10_b8
            · exact ok_root_7_6_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
            · exact ok_root_7_6_10_b10
            · exact ok_root_7_6_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_7_6_10_b12
            · exact ok_root_7_6_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
            · exact ok_root_7_6_10_b14
            · exact ok_root_7_6_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
            · exact ok_root_7_6_10_b16
            · exact ok_root_7_6_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
            · exact ok_root_7_6_10_b18
            · exact ok_root_7_6_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6633)
            · exact ok_root_7_6_10_b20
            · exact ok_root_7_6_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_7_6_10_b22
            · exact ok_root_7_6_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
            · exact ok_root_7_6_10_b24
            · exact ok_root_7_6_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
            · exact ok_root_7_6_10_b26
            · exact ok_root_7_6_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
            · exact ok_root_7_6_10_b28
            · exact ok_root_7_6_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
            · exact ok_root_7_6_10_b30
            · exact ok_root_7_6_10_b31

theorem ok_root_7_6_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_11.l suffix7564 = some suffix7721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_11.l ([0, 4220714685908124382, 4058619776888882314, 4608652727525258554, 4609303204281497186, 4608634306653902602, 4609363995382953986, 3860356836601004270, 4338208412552945966, 3644201165637075670, 4176131001230476086, 0, 967, 967, 575, 967, 587, 967, 575, 967, 247, 247, 247, 247, 247, 247, 247, 247, 967, 967, 575, 575, 879, 967, 575, 575, 575, 967, 575, 575, 575, 967, 575, 575, 4609154044530316262, 0, 575, 575, 575, 575, 575, 575, 575, 575, 247, 247, 247, 247, 247, 247, 247, 247, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 247, 575, 575, 4609205897888699858, 4274502614350545742, 4112407696741369090, 4608441367755847138, 4609144625415460570, 4608387741037598642, 4483113534637299826, 3950182358155370854, 4419057486818435486, 3743016277080269654, 4256980062611055534, 0, 435, 967, 435, 575, 435, 967, 435, 575, 435, 967, 435, 575, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 4608995461302203538, 0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 575, 575, 575, 435, 435, 575, 575, 435, 435, 575, 575, 435, 435, 435, 575, 4609020904906712722] ++ tail) = some tail from by
      intro tail
      rfl) suffix7721
  | decide +kernel

theorem ok_root_7_6_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_11.r suffix7721 = some suffix7722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_6.l T5_11.r ([4249621245388109330] ++ tail) = some tail from by
      intro tail
      rfl) suffix7722
  | decide +kernel

theorem ok_root_7_6_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_11.l suffix7722 = some suffix7797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_11.l ([0, 3887535282275804690, 4176411363625613514, 3423559461462049946, 4005072748867585306, 3171401429002921498, 0, 575, 4482349031129924866, 9, 9, 575, 575, 4545530903451760346, 4609082511900456890, 575, 575, 575, 9, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 3969826322528774154, 3100007072194783490, 13, 4014141039267162418, 3535894163585402138, 13, 0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 3852591994494240898, 3162925525280901490, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7797
  | decide +kernel

theorem ok_root_7_6_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_11.r suffix7797 = some suffix7798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.l T4_6.r T5_11.r ([2966086554769893730] ++ tail) = some tail from by
      intro tail
      rfl) suffix7798
  | decide +kernel

theorem ok_root_7_6_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.l suffix7799 = some suffix7800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.l ([4168583994683693522] ++ tail) = some tail from by
      intro tail
      rfl) suffix7800
  | decide +kernel

theorem ok_root_7_6_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.r suffix7800 = some suffix7801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.r ([4177819638962330082] ++ tail) = some tail from by
      intro tail
      rfl) suffix7801
  | decide +kernel

theorem ok_root_7_6_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.l suffix7801 = some suffix7802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.l ([4231783016986319810] ++ tail) = some tail from by
      intro tail
      rfl) suffix7802
  | decide +kernel

theorem ok_root_7_6_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.r suffix7802 = some suffix7803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.r ([4286063535202507626] ++ tail) = some tail from by
      intro tail
      rfl) suffix7803
  | decide +kernel

theorem ok_root_7_6_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.l suffix7803 = some suffix7804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.l ([3503023285522668870] ++ tail) = some tail from by
      intro tail
      rfl) suffix7804
  | decide +kernel

theorem ok_root_7_6_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.r suffix7804 = some suffix7804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7804
  | decide +kernel

theorem ok_root_7_6_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.l suffix7804 = some suffix7805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.l ([3485316024377548558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7805
  | decide +kernel

theorem ok_root_7_6_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.r suffix7805 = some suffix7805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7805
  | decide +kernel

theorem ok_root_7_6_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.l suffix7805 = some suffix7838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.l ([0, 587, 967, 587, 587, 587, 587, 587, 587, 587, 587, 247, 247, 587, 587, 587, 587, 879, 967, 575, 967, 587, 967, 587, 967, 587, 967, 575, 575, 587, 879, 575, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix7838
  | decide +kernel

theorem ok_root_7_6_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.r suffix7838 = some suffix7839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.r ([4259034137500850410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7839
  | decide +kernel

theorem ok_root_7_6_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.l suffix7839 = some suffix7872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.l ([0, 575, 587, 575, 575, 587, 587, 587, 587, 247, 247, 247, 247, 575, 587, 575, 575, 575, 575, 575, 575, 575, 587, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix7872
  | decide +kernel

theorem ok_root_7_6_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.r suffix7872 = some suffix7873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.r ([4340344156397247258] ++ tail) = some tail from by
      intro tail
      rfl) suffix7873
  | decide +kernel

theorem ok_root_7_6_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.l suffix7873 = some suffix7898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.l ([0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 967, 587, 587, 879, 587, 587, 587, 587, 587, 587, 967, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix7898
  | decide +kernel

theorem ok_root_7_6_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.r suffix7898 = some suffix7899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.r ([3539280746474642670] ++ tail) = some tail from by
      intro tail
      rfl) suffix7899
  | decide +kernel

theorem ok_root_7_6_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.l suffix7899 = some suffix7930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.l ([0, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 575, 575, 587, 587, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix7930
  | decide +kernel

theorem ok_root_7_6_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.r suffix7930 = some suffix7931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.r ([3521626167356432126] ++ tail) = some tail from by
      intro tail
      rfl) suffix7931
  | decide +kernel

theorem ok_root_7_6_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.l suffix7931 = some suffix7932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.l ([4609936152399477522] ++ tail) = some tail from by
      intro tail
      rfl) suffix7932
  | decide +kernel

theorem ok_root_7_6_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.r suffix7932 = some suffix7933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.l T5_11.l.r ([4520163029538577098] ++ tail) = some tail from by
      intro tail
      rfl) suffix7933
  | decide +kernel

theorem ok_root_7_6_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.l suffix7933 = some suffix7934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.l ([4159566843939945526] ++ tail) = some tail from by
      intro tail
      rfl) suffix7934
  | decide +kernel

theorem ok_root_7_6_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.r suffix7934 = some suffix7935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_6.l.r T5_11.l.r ([4096762739778149258] ++ tail) = some tail from by
      intro tail
      rfl) suffix7935
  | decide +kernel

theorem ok_root_7_6_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.l suffix7935 = some suffix7936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.l ([3710584155122179902] ++ tail) = some tail from by
      intro tail
      rfl) suffix7936
  | decide +kernel

theorem ok_root_7_6_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.r suffix7936 = some suffix7936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7936
  | decide +kernel

theorem ok_root_7_6_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.l suffix7936 = some suffix7937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.l ([3494410797684465662] ++ tail) = some tail from by
      intro tail
      rfl) suffix7937
  | decide +kernel

theorem ok_root_7_6_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.r suffix7937 = some suffix7937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_6.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7937
  | decide +kernel

theorem ok_root_7_6_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.l suffix7937 = some suffix7970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.l ([0, 435, 967, 435, 575, 879, 879, 879, 967, 435, 879, 435, 575, 879, 879, 575, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7970
  | decide +kernel

theorem ok_root_7_6_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.r suffix7970 = some suffix7971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.l T5_11.l.r ([4610419911561411042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7971
  | decide +kernel

theorem ok_root_7_6_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.l suffix7971 = some suffix8004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.l ([0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 575, 575, 435, 575, 575, 575, 435, 435, 435, 575, 435, 435, 575, 575] ++ tail) = some tail from by
      intro tail
      rfl) suffix8004
  | decide +kernel

theorem ok_root_7_6_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.r suffix8004 = some suffix8005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.l T4_6.l.r T5_11.l.r ([4078906670733474634] ++ tail) = some tail from by
      intro tail
      rfl) suffix8005
  | decide +kernel

theorem ok_root_7_6_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.l suffix8005 = some suffix8038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.l ([0, 879, 967, 879, 967, 879, 967, 879, 967, 879, 879, 587, 879, 879, 967, 587, 967, 879, 967, 879, 967, 879, 967, 879, 2994872505195896830, 435, 879, 435, 879, 879, 967, 879, 967] ++ tail) = some tail from by
      intro tail
      rfl) suffix8038
  | decide +kernel

theorem ok_root_7_6_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.r suffix8038 = some suffix8039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.l T5_11.l.r ([3746876834805980846] ++ tail) = some tail from by
      intro tail
      rfl) suffix8039
  | decide +kernel

theorem ok_root_7_6_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.l suffix8039 = some suffix8072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.l ([0, 879, 967, 3093889798189457406, 3602796178426789886, 2634593511345594366, 3030892411758338046, 2598573424562323446, 3003879507041566718, 575, 575, 575, 575, 587, 587, 587, 587, 879, 967, 3057852170659151870, 3548735356302376958, 2580550315766939630, 2967850804402872318, 2553537411066916838, 2949845081777725438, 575, 575, 575, 575, 879, 967, 2148002772112805662, 2562544636057886718] ++ tail) = some tail from by
      intro tail
      rfl) suffix8072
  | decide +kernel

theorem ok_root_7_6_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.r suffix8072 = some suffix8073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_0.l.r T3_7.r.r T4_6.l.r T5_11.l.r ([3539754545385390038] ++ tail) = some tail from by
      intro tail
      rfl) suffix8073
  | decide +kernel

theorem ok_root_7_6_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.l suffix7798 = some suffix8073 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.l suffix7799 = some suffix8073
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7931)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7800)
            · exact ok_root_7_6_11_b4_b0
            · exact ok_root_7_6_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7802)
            · exact ok_root_7_6_11_b4_b2
            · exact ok_root_7_6_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7804)
            · exact ok_root_7_6_11_b4_b4
            · exact ok_root_7_6_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7805)
            · exact ok_root_7_6_11_b4_b6
            · exact ok_root_7_6_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
            · exact ok_root_7_6_11_b4_b8
            · exact ok_root_7_6_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7872)
            · exact ok_root_7_6_11_b4_b10
            · exact ok_root_7_6_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7898)
            · exact ok_root_7_6_11_b4_b12
            · exact ok_root_7_6_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
            · exact ok_root_7_6_11_b4_b14
            · exact ok_root_7_6_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7932)
            · exact ok_root_7_6_11_b4_b16
            · exact ok_root_7_6_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_7_6_11_b4_b18
            · exact ok_root_7_6_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_7_6_11_b4_b20
            · exact ok_root_7_6_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
            · exact ok_root_7_6_11_b4_b22
            · exact ok_root_7_6_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8005)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_7_6_11_b4_b24
            · exact ok_root_7_6_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8004)
            · exact ok_root_7_6_11_b4_b26
            · exact ok_root_7_6_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_7_6_11_b4_b28
            · exact ok_root_7_6_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
            · exact ok_root_7_6_11_b4_b30
            · exact ok_root_7_6_11_b4_b31

theorem ok_root_7_6_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.r suffix8073 = some suffix8074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_6.l T5_11.r ([3971449372192807706] ++ tail) = some tail from by
      intro tail
      rfl) suffix8074
  | decide +kernel

theorem ok_root_7_6_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_11.l suffix8074 = some suffix8208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_11.l ([0, 3682264448502496302, 3255614353155964814, 0, 575, 4501884396470811250, 987, 4303699624562481810, 587, 4052382051729579366, 987, 3908187698867060014, 575, 575, 575, 575, 575, 575, 587, 3611205209806069270, 575, 575, 575, 575, 575, 575, 987, 3854074134611344646, 575, 575, 575, 575, 575, 575, 575, 575, 3556462725897771898, 1371113307377999870, 3137469630895197058, 0, 587, 587, 3048853681832820734, 587, 587, 587, 587, 587, 587, 587, 587, 3584728969125281750, 987, 587, 575, 575, 587, 575, 587, 587, 587, 587, 3183662312150621950, 2111805660723597310, 2859042499476991494, 3546971741543861278, 3138292064325639950, 0, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 575, 3461720007796566922, 2005544710078001150, 13, 0, 987, 3521625797784117158, 987, 3444941458950897462, 2571551740957548510, 2985873801579511806, 575, 575, 575, 575, 587, 587, 987, 2562544464401829870, 3039820042617012222, 575, 1, 1, 2949853766260375542, 575, 575, 575, 575, 2130049843175288646, 575, 987, 575, 3102404004728012446, 2237704079958306710, 2840878567327698366] ++ tail) = some tail from by
      intro tail
      rfl) suffix8208
  | decide +kernel

theorem ok_root_7_6_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_11.r suffix8208 = some suffix8209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_0.l T3_7.r T4_6.r T5_11.r ([2876489550817471266] ++ tail) = some tail from by
      intro tail
      rfl) suffix8209
  | decide +kernel

theorem ok_root_7_6_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l suffix8210 = some suffix8211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.l ([3279551277949853702] ++ tail) = some tail from by
      intro tail
      rfl) suffix8211
  | decide +kernel

theorem ok_root_7_6_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r suffix8211 = some suffix8212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.l T5_11.l.r ([3788831371587985414] ++ tail) = some tail from by
      intro tail
      rfl) suffix8212
  | decide +kernel

theorem ok_root_7_6_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l suffix8212 = some suffix8213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.l ([3126217432451236086] ++ tail) = some tail from by
      intro tail
      rfl) suffix8213
  | decide +kernel

theorem ok_root_7_6_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r suffix8213 = some suffix8214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.l T4_6.l.r T5_11.l.r ([3761703679784993054] ++ tail) = some tail from by
      intro tail
      rfl) suffix8214
  | decide +kernel

theorem ok_root_7_6_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l suffix8214 = some suffix8247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.l ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8247
  | decide +kernel

theorem ok_root_7_6_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r suffix8247 = some suffix8275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.l T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 967, 967, 247, 967, 247, 967, 247, 247, 247, 967, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8275
  | decide +kernel

theorem ok_root_7_6_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l suffix8275 = some suffix8308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.l ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8308
  | decide +kernel

theorem ok_root_7_6_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r suffix8308 = some suffix8341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.l.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.l T3_7.l.r T4_6.l.r T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8341
  | decide +kernel

theorem ok_root_7_6_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l suffix8341 = some suffix8342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.l ([2748359910116139014] ++ tail) = some tail from by
      intro tail
      rfl) suffix8342
  | decide +kernel

theorem ok_root_7_6_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r suffix8342 = some suffix8343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.l T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix8343
  | decide +kernel

theorem ok_root_7_6_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l suffix8343 = some suffix8344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.l ([2504853166225981446] ++ tail) = some tail from by
      intro tail
      rfl) suffix8344
  | decide +kernel

theorem ok_root_7_6_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r suffix8344 = some suffix8345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.l T4_6.l.r T5_11.l.r ([3189808709419360262] ++ tail) = some tail from by
      intro tail
      rfl) suffix8345
  | decide +kernel

theorem ok_root_7_6_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l suffix8345 = some suffix8375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.l ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8375
  | decide +kernel

theorem ok_root_7_6_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r suffix8375 = some suffix8391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.l T5_11.l.r ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8391
  | decide +kernel

theorem ok_root_7_6_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l suffix8391 = some suffix8424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.r.r.v).add T3_7.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_0.r.r T3_7.l.r T4_6.l.r T5_11.l.l ([0, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247, 247] ++ tail) = some tail from by
      intro tail
      rfl) suffix8424
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
