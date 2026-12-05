import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_09.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_2_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.l suffix9553 = some suffix9586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.l ([0, 923, 923, 923, 599, 843, 843, 843, 843, 923, 923, 599, 599, 843, 843, 843, 843, 923, 923, 923, 923, 843, 923, 843, 923, 923, 923, 923, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix9586
  | decide +kernel

theorem ok_root_8_2_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.r suffix9586 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_11.l.r ([0, 923, 923, 599, 923, 923, 923, 923, 923, 923, 923, 599, 599, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 599, 599, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_8_2_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.l suffix9616 = some suffix9649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 843, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 923, 923, 923, 599, 599, 599, 599, 599, 843, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix9649
  | decide +kernel

theorem ok_root_8_2_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.r suffix9649 = some suffix9681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 923, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix9681
  | decide +kernel

theorem ok_root_8_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.l suffix9109 = some suffix9681 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.l suffix9110 = some suffix9681
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9138)
            · exact ok_root_8_2_11_b20_b0
            · exact ok_root_8_2_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9163)
            · exact ok_root_8_2_11_b20_b2
            · exact ok_root_8_2_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9194)
            · exact ok_root_8_2_11_b20_b4
            · exact ok_root_8_2_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9196)
            · exact ok_root_8_2_11_b20_b6
            · exact ok_root_8_2_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9230)
            · exact ok_root_8_2_11_b20_b8
            · exact ok_root_8_2_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
            · exact ok_root_8_2_11_b20_b10
            · exact ok_root_8_2_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9356)
            · exact ok_root_8_2_11_b20_b12
            · exact ok_root_8_2_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9422)
            · exact ok_root_8_2_11_b20_b14
            · exact ok_root_8_2_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9456)
            · exact ok_root_8_2_11_b20_b16
            · exact ok_root_8_2_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9458)
            · exact ok_root_8_2_11_b20_b18
            · exact ok_root_8_2_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
            · exact ok_root_8_2_11_b20_b20
            · exact ok_root_8_2_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9462)
            · exact ok_root_8_2_11_b20_b22
            · exact ok_root_8_2_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9495)
            · exact ok_root_8_2_11_b20_b24
            · exact ok_root_8_2_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
            · exact ok_root_8_2_11_b20_b26
            · exact ok_root_8_2_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_8_2_11_b20_b28
            · exact ok_root_8_2_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9649)
            · exact ok_root_8_2_11_b20_b30
            · exact ok_root_8_2_11_b20_b31

theorem ok_root_8_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.r suffix9681 = some suffix9689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_11.r ([0, 4284911692120323014, 4195472838971985926, 4032700793243858474, 3862126958178825086, 4608880474297365562, 4608154486576249242, 4266685663987291786] ++ tail) = some tail from by
      intro tail
      rfl) suffix9689
  | decide +kernel

theorem ok_root_8_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_11.l suffix9689 = some suffix9843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_11.l ([0, 3483632781469450246, 3771915208657043462, 4105418096065331246, 3443451782219530246, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 3371429603916046342, 3011168701033177094, 0, 599, 599, 599, 599, 2786686922467311622, 599, 2696658991989342214, 2957805823921233926, 599, 599, 599, 599, 599, 599, 2372532138330161158, 599, 599, 599, 599, 599, 599, 599, 2912695301601157126, 599, 599, 599, 599, 599, 599, 599, 599, 599, 3619302659446104070, 3065404955593203718, 3317685007797198854, 4608353943270105214, 4608353174563218182, 4482876039460938662, 4528035955358834694, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 4474063492460609542, 3663671806697586694, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 4609021386245751038, 599, 599, 599, 599, 599, 599, 599, 599, 599, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 3906971001427071078, 4249542389915615238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9843
  | decide +kernel

theorem ok_root_8_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_11.r suffix9843 = some suffix9846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_11.r ([0, 3799489980388151550, 4051067036463297586] ++ tail) = some tail from by
      intro tail
      rfl) suffix9846
  | decide +kernel

theorem ok_root_8_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_11.l suffix9846 = some suffix10033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_11.l ([0, 3037321704144494998, 3501420527986909190, 2893786260493066246, 0, 1563, 1563, 599, 599, 923, 923, 599, 599, 1563, 1563, 1563, 1563, 923, 1163, 1563, 599, 1563, 3607734118754593490, 599, 599, 923, 923, 599, 599, 1563, 1563, 1563, 1563, 923, 1563, 599, 599, 0, 4536569222800601718, 3528941429872066566, 1163, 1163, 599, 4150349139256463366, 3464978382317532054, 2849224389585813510, 1163, 1163, 1563, 1163, 4121380858390649178, 599, 4094323861506021946, 4427800558530722090, 599, 599, 9, 4347200467763134878, 4037511485811897474, 1163, 599, 4608600247894004754, 0, 599, 599, 599, 599, 599, 599, 599, 1563, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 0, 599, 599, 599, 1, 599, 599, 599, 599, 599, 599, 599, 599, 599, 2272202348691850354, 0, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 13, 1006778814406048210, 1563, 1563, 1563, 1857035553419430794, 1563, 1563, 1563, 1563, 1563, 1563, 13, 1334952248468425750, 1563, 1563, 0, 1983831234301462274, 1867946876441264134, 1163, 1163, 1563, 2669379600091889670, 1245416817620773258, 9, 1061666435476870370, 1444828645151891886, 2289011406049168550, 9, 1563, 3325463250244298218, 9, 1461563211732019450, 9, 3277938828500955578, 0, 1563, 2462376213375623174, 599, 1026477391641841670, 599, 2912406742851821574, 599, 1563, 3369554535006299930, 4608659922204321338, 0, 3751839475650690214, 599, 9, 599, 0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 0, 599, 599, 599, 599, 3361910729770612550, 2910877573353416986, 3979502013384799450, 3190716769997472686] ++ tail) = some tail from by
      intro tail
      rfl) suffix10033
  | decide +kernel

theorem ok_root_8_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_11.r suffix10033 = some suffix10038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_11.r ([0, 4123144638334758966, 3353442219727847430, 3011134780196606734, 2921431662714077190] ++ tail) = some tail from by
      intro tail
      rfl) suffix10038
  | decide +kernel

theorem ok_root_8_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_11.l suffix10038 = some suffix10046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_11.l ([0, 2749995957177663494, 2930174593754677254, 2300058821253033990, 2588200604666413062, 3442847510123982854, 3582686692585963526, 2614686779063669526] ++ tail) = some tail from by
      intro tail
      rfl) suffix10046
  | decide +kernel

theorem ok_root_8_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_11.r suffix10046 = some suffix10047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10047
  | decide +kernel

theorem ok_root_8_2_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l suffix10048 = some suffix10081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l ([0, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 923, 599, 923, 599, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10081
  | decide +kernel

theorem ok_root_8_2_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r suffix10081 = some suffix10114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r ([0, 923, 1163, 599, 599, 923, 923, 599, 143, 923, 1163, 599, 143, 143, 143, 143, 143, 923, 1163, 599, 599, 923, 923, 599, 599, 923, 1163, 599, 599, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10114
  | decide +kernel

theorem ok_root_8_2_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l suffix10114 = some suffix10147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10147
  | decide +kernel

theorem ok_root_8_2_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r suffix10147 = some suffix10180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 143, 143, 599, 143, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 143, 143, 599, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10180
  | decide +kernel

theorem ok_root_8_2_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l suffix10180 = some suffix10213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l ([0, 923, 923, 923, 599, 843, 843, 843, 843, 923, 923, 923, 143, 843, 923, 843, 923, 923, 923, 599, 599, 843, 843, 843, 843, 923, 923, 923, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix10213
  | decide +kernel

theorem ok_root_8_2_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r suffix10213 = some suffix10246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r ([0, 923, 143, 143, 143, 923, 923, 923, 143, 143, 143, 143, 143, 143, 143, 143, 143, 923, 923, 599, 143, 923, 923, 923, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10246
  | decide +kernel

theorem ok_root_8_2_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l suffix10246 = some suffix10279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 843, 599, 599, 599, 599, 599, 599, 599, 923, 923, 923, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 843, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10279
  | decide +kernel

theorem ok_root_8_2_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r suffix10279 = some suffix10312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r ([0, 599, 143, 599, 599, 599, 143, 599, 599, 143, 143, 143, 143, 143, 143, 143, 143, 599, 143, 599, 599, 599, 143, 599, 599, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10312
  | decide +kernel

theorem ok_root_8_2_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l suffix10312 = some suffix10345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l ([0, 1563, 1163, 1563, 1163, 923, 923, 923, 143, 691562025197492874, 1163, 1563, 1563, 529432438654089986, 1163, 376820225330804930, 1163, 923, 1163, 1563, 1563, 923, 923, 923, 923, 13, 1190810672121892014, 1563, 1563, 862197433366314158, 1163, 727529249749621466, 1563] ++ tail) = some tail from by
      intro tail
      rfl) suffix10345
  | decide +kernel

theorem ok_root_8_2_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r suffix10345 = some suffix10378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r ([0, 1163, 143, 143, 143, 143, 143, 143, 143, 1163, 1163, 1163, 143, 143, 143, 143, 143, 1163, 1163, 1163, 143, 143, 143, 143, 143, 1163, 1163, 1563, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10378
  | decide +kernel

theorem ok_root_8_2_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l suffix10378 = some suffix10411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l ([0, 1563, 599, 599, 599, 1563, 599, 599, 599, 1563, 1563, 602866313743831902, 1563, 233281182031189530, 1563, 431764695121138654, 414251614145089798, 599, 599, 599, 599, 599, 599, 599, 599, 1563, 1563, 1563, 599, 1563, 1563, 638363075522598506, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10411
  | decide +kernel

theorem ok_root_8_2_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r suffix10411 = some suffix10444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r ([0, 599, 143, 599, 599, 143, 143, 143, 143, 1563, 143, 1301134541889253382, 1868305966824865798, 143, 143, 143, 143, 599, 143, 599, 599, 143, 143, 143, 143, 1563, 143, 599, 599, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10444
  | decide +kernel

theorem ok_root_8_2_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l suffix10444 = some suffix10477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l ([0, 923, 143, 923, 143, 923, 923, 923, 143, 358304448965737314, 1163, 196685036362545474, 143, 178178056124046274, 1163, 16558643512474042, 143, 923, 923, 923, 143, 923, 923, 923, 143, 709083842195832070, 1163, 565408459299232578, 143, 546971847872011606, 1163, 394280469610879906, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10477
  | decide +kernel

theorem ok_root_8_2_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r suffix10477 = some suffix10510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10510
  | decide +kernel

theorem ok_root_8_2_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l suffix10510 = some suffix10543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l ([0, 923, 143, 351033990582374894, 599, 923, 143, 179923532916986502, 684545884931248182, 35140390638081706, 143, 251647081142293586, 207121164143694246, 8039473376024386, 143, 89535069579908306, 18005104061846102, 923, 143, 599, 599, 923, 143, 923, 599, 421785853027850530, 143, 476259860061624034, 599, 241659460161001882, 143, 314143441879570250, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10543
  | decide +kernel

theorem ok_root_8_2_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r suffix10543 = some suffix10576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10576
  | decide +kernel

theorem ok_root_8_2_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l suffix10576 = some suffix10609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.l ([0, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 599, 599, 923, 923, 923, 599, 923, 923, 923, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10609
  | decide +kernel

theorem ok_root_8_2_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r suffix10609 = some suffix10639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_11.l.r ([0, 923, 4067222626458237982, 599, 599, 923, 923, 599, 599, 923, 1163, 599, 599, 923, 923, 599, 143, 923, 599, 923, 923, 599, 599, 9, 599, 599, 923, 9, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10639
  | decide +kernel

theorem ok_root_8_2_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l suffix10639 = some suffix10672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10672
  | decide +kernel

theorem ok_root_8_2_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r suffix10672 = some suffix10703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 143, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10703
  | decide +kernel

theorem ok_root_8_2_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l suffix10703 = some suffix10736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.l ([0, 923, 923, 599, 599, 843, 843, 843, 843, 923, 923, 923, 599, 843, 843, 843, 843, 923, 923, 923, 599, 843, 843, 843, 843, 923, 923, 923, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix10736
  | decide +kernel

theorem ok_root_8_2_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r suffix10736 = some suffix10769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.l T5_11.l.r ([0, 923, 923, 599, 599, 923, 923, 599, 923, 923, 143, 143, 143, 923, 143, 143, 143, 923, 923, 599, 599, 923, 923, 923, 923, 923, 923, 599, 599, 923, 923, 923, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10769
  | decide +kernel

theorem ok_root_8_2_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l suffix10769 = some suffix10802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 843, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10802
  | decide +kernel

theorem ok_root_8_2_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r suffix10802 = some suffix10835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_2.l.r T5_11.l.r ([0, 599, 599, 599, 599, 599, 599, 599, 599, 143, 143, 599, 143, 143, 143, 143, 143, 599, 599, 599, 599, 599, 599, 599, 599, 599, 143, 599, 599, 599, 143, 599, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10835
  | decide +kernel

theorem ok_root_8_2_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l suffix10835 = some suffix10865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.l ([0, 1604420557989891718, 1955301105988063166, 1563, 1563, 923, 923, 923, 923, 13, 1523549278525714062, 1181900230460324910, 1563, 1172488410448739878, 1388423697552092934, 1051278249105702038, 1226751508403322134, 1910203528825294846, 2297363202043531262, 1766492970154901094, 2153371528879976342, 923, 923, 923, 923, 1694624491898941030, 13, 1748311316383551486, 1343554827678645782, 1568479721875844838] ++ tail) = some tail from by
      intro tail
      rfl) suffix10865
  | decide +kernel

theorem ok_root_8_2_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r suffix10865 = some suffix10892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.l T5_11.l.r ([0, 2495767498136407718, 1163, 1563, 4091919341243278794, 923, 143, 143, 143, 9, 1694905966682967334, 9, 1163, 143, 143, 143, 9, 2711694092724588318, 9, 2630628981604593566, 9, 923, 3099143483339427366, 9, 9, 1955450536490119166, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10892
  | decide +kernel

theorem ok_root_8_2_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l suffix10892 = some suffix10923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 599, 599, 599, 599, 1563, 1563, 5, 599, 934615667888675538, 1563, 853981840749369562, 599, 1640836383868771462, 599, 599, 599, 599, 599, 599, 599, 1550975497386204254, 599, 1226848265954581646, 1424839523439361278, 5, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix10923
  | decide +kernel

theorem ok_root_8_2_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r suffix10923 = some suffix10955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.l T4_2.l.r T5_11.l.r ([0, 599, 599, 599, 599, 143, 143, 599, 143, 1563, 4029740103265887398, 599, 599, 143, 143, 143, 143, 599, 599, 599, 599, 599, 143, 599, 599, 1892976389608406262, 9, 599, 599, 143, 599, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10955
  | decide +kernel

theorem ok_root_8_2_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l suffix10955 = some suffix10988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 843, 923, 1041884021322088054, 1235292514195558254, 907163061071772918, 923, 897777629423115958, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1352214580869246886, 1649276027862937598, 1226452441324314214, 1433354140919005022, 1217106592131993566, 1550231943257673726, 1095848052189273782, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix10988
  | decide +kernel

theorem ok_root_8_2_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r suffix10988 = some suffix11021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.l T5_11.l.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 923, 1163, 923, 143, 923, 143, 143, 143, 2036462089385373694, 143, 143, 143, 1946425195461685246, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11021
  | decide +kernel

theorem ok_root_8_2_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l suffix11021 = some suffix11054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.l ([0, 599, 599, 599, 599, 923, 599, 599, 599, 781493280591633218, 898534094110407498, 700868240955414858, 599, 628379689404365730, 143, 556770627919288754, 599, 923, 599, 599, 599, 923, 599, 599, 599, 1105242279956102390, 1280697947109588358, 997560509672823642, 599, 970125495083900238, 923, 853445321638894530, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix11054
  | decide +kernel

theorem ok_root_8_2_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r suffix11054 = some suffix11087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.r T3_8.r.r T4_2.l.r T5_11.l.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 599, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11087
  | decide +kernel

theorem ok_root_8_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_11.l suffix10047 = some suffix11087 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.r T3_8.r T4_2.l T5_11.l suffix10048 = some suffix11087
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10576)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
            · exact ok_root_8_2_11_b28_b0
            · exact ok_root_8_2_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10147)
            · exact ok_root_8_2_11_b28_b2
            · exact ok_root_8_2_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
            · exact ok_root_8_2_11_b28_b4
            · exact ok_root_8_2_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
            · exact ok_root_8_2_11_b28_b6
            · exact ok_root_8_2_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10345)
            · exact ok_root_8_2_11_b28_b8
            · exact ok_root_8_2_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10411)
            · exact ok_root_8_2_11_b28_b10
            · exact ok_root_8_2_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
            · exact ok_root_8_2_11_b28_b12
            · exact ok_root_8_2_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
            · exact ok_root_8_2_11_b28_b14
            · exact ok_root_8_2_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
            · exact ok_root_8_2_11_b28_b16
            · exact ok_root_8_2_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10672)
            · exact ok_root_8_2_11_b28_b18
            · exact ok_root_8_2_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
            · exact ok_root_8_2_11_b28_b20
            · exact ok_root_8_2_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
            · exact ok_root_8_2_11_b28_b22
            · exact ok_root_8_2_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
            · exact ok_root_8_2_11_b28_b24
            · exact ok_root_8_2_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
            · exact ok_root_8_2_11_b28_b26
            · exact ok_root_8_2_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10988)
            · exact ok_root_8_2_11_b28_b28
            · exact ok_root_8_2_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
            · exact ok_root_8_2_11_b28_b30
            · exact ok_root_8_2_11_b28_b31

theorem ok_root_8_2_11_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.l suffix11088 = some suffix11110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 143, 143, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11110
  | decide +kernel

theorem ok_root_8_2_11_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.r suffix11110 = some suffix11110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11110
  | decide +kernel

theorem ok_root_8_2_11_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.l suffix11110 = some suffix11128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.l ([0, 599, 599, 599, 1163, 599, 143, 143, 143, 599, 599, 599, 599, 599, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11128
  | decide +kernel

theorem ok_root_8_2_11_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.r suffix11128 = some suffix11128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11128
  | decide +kernel

theorem ok_root_8_2_11_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.l suffix11128 = some suffix11161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.l ([0, 1163, 1163, 143, 1163, 1163, 1163, 143, 1163, 143, 143, 143, 143, 143, 143, 143, 143, 1163, 1163, 143, 1163, 1163, 1163, 143, 1163, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11161
  | decide +kernel

theorem ok_root_8_2_11_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.r suffix11161 = some suffix11162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_11.r.r ([3699927284803696210] ++ tail) = some tail from by
      intro tail
      rfl) suffix11162
  | decide +kernel

theorem ok_root_8_2_11_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.l suffix11162 = some suffix11195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.l ([0, 143, 1163, 599, 3673433171161256198, 143, 1163, 599, 3619310810728428038, 143, 143, 143, 143, 143, 143, 143, 143, 143, 1163, 599, 599, 143, 143, 143, 599, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11195
  | decide +kernel

theorem ok_root_8_2_11_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.r suffix11195 = some suffix11196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_11.r.r ([3718433982090212102] ++ tail) = some tail from by
      intro tail
      rfl) suffix11196
  | decide +kernel

theorem ok_root_8_2_11_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.l suffix11196 = some suffix11218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.l ([0, 1163, 143, 143, 143, 143, 143, 1163, 143, 143, 143, 143, 143, 1163, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11218
  | decide +kernel

theorem ok_root_8_2_11_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.r suffix11218 = some suffix11219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_11.r.r ([3119272603487409482] ++ tail) = some tail from by
      intro tail
      rfl) suffix11219
  | decide +kernel

theorem ok_root_8_2_11_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.l suffix11219 = some suffix11242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.l ([0, 143, 2705543483621679110, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 599, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11242
  | decide +kernel

theorem ok_root_8_2_11_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.r suffix11242 = some suffix11243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_11.r.r ([3318059488115027974] ++ tail) = some tail from by
      intro tail
      rfl) suffix11243
  | decide +kernel

theorem ok_root_8_2_11_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.r.l suffix11243 = some suffix11276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix11276
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
