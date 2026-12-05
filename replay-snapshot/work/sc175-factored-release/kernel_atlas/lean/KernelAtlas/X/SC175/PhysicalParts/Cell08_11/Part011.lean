import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_11.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.r suffix14128 = some suffix14261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.r ([0, 0, 415, 415, 415, 415, 415, 415, 415, 415, 21, 415, 415, 415, 6940390933368694, 6993510946864214, 7221805579844870, 0, 415, 415, 415, 1027, 1027, 415, 1027, 415, 21, 415, 415, 727, 1027, 21, 1027, 1027, 21, 57625170538201086, 21, 7644404180958090, 0, 415, 727, 415, 415, 415, 415, 727, 415, 727, 415, 727, 415, 6394956171959654, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 5779745131413406, 213991358027038686, 6905240728870190, 151266418644155774, 0, 727, 727, 415, 727, 727, 727, 415, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 727, 6914792467356854, 0, 415, 6694040258649502, 415, 415, 21, 415, 727, 7485937059494794, 71077110755621666, 1027, 21, 133894452291828378, 727, 727, 727, 727, 133454330190593030, 727, 727, 727, 727, 727, 205943190065248962, 7195915130912126, 7442171317443482, 21, 7661695602048062, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix14261
  | decide +kernel

theorem ok_root_10_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_7.l suffix14261 = some suffix14262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_7.l ([1616590537254510590] ++ tail) = some tail from by
      intro tail
      rfl) suffix14262
  | decide +kernel

theorem ok_root_10_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_7.r suffix14262 = some suffix14266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_7.r ([0, 8158751923264942, 98195190454951534, 88928506884160694] ++ tail) = some tail from by
      intro tail
      rfl) suffix14266
  | decide +kernel

theorem ok_root_10_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_6.v).add T5_7.v) T1_8 T2_11 T3_10 T4_6 T5_7 suffix12408 = some suffix14266 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_6 T5_7 suffix12409 = some suffix14266
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12786)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12515)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12472)
            · exact ok_root_10_6_7_b0
            · exact ok_root_10_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12474)
            · exact ok_root_10_6_7_b2
            · exact ok_root_10_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_10_6_7_b4
            · exact ok_root_10_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12515)
            · exact ok_root_10_6_7_b6
            · exact ok_root_10_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_10_6_7_b8
            · exact ok_root_10_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12667)
            · exact ok_root_10_6_7_b10
            · exact ok_root_10_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12780)
            · exact ok_root_10_6_7_b12
            · exact ok_root_10_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12785)
            · exact ok_root_10_6_7_b14
            · exact ok_root_10_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12983)
            · exact ok_root_10_6_7_b16
            · exact ok_root_10_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
            · exact ok_root_10_6_7_b18
            · exact ok_root_10_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13138)
            · exact ok_root_10_6_7_b20
            · exact ok_root_10_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13143)
            · exact ok_root_10_6_7_b22
            · exact ok_root_10_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13604)
            · exact ok_root_10_6_7_b24
            · exact ok_root_10_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13710)
            · exact ok_root_10_6_7_b26
            · exact ok_root_10_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14128)
            · exact ok_root_10_6_7_b28
            · exact ok_root_10_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14262)
            · exact ok_root_10_6_7_b30
            · exact ok_root_10_6_7_b31

theorem ok_root_10_6_8 : run_root_10_6 T5_8 suffix14266 = some suffix14269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_8 ([0, 222526776462417918, 6933170556292214] ++ tail) = some tail from by
      intro tail
      rfl) suffix14269
  | decide +kernel

theorem ok_root_10_6_9 : run_root_10_6 T5_9 suffix14269 = some suffix14269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14269
  | decide +kernel

theorem ok_root_10_6_10 : run_root_10_6 T5_10 suffix14269 = some suffix14269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14269
  | decide +kernel

theorem ok_root_10_6_11 : run_root_10_6 T5_11 suffix14269 = some suffix14269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14269
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix11570 = some suffix14269 := by
  have h12 : allH [] run_root_10_6 suffix14269 = some suffix14269 := rfl
  have h11 := prepend (f := run_root_10_6) ok_root_10_6_11 h12
  have h10 := prepend (f := run_root_10_6) ok_root_10_6_10 h11
  have h9 := prepend (f := run_root_10_6) ok_root_10_6_9 h10
  have h8 := prepend (f := run_root_10_6) ok_root_10_6_8 h9
  have h7 := prepend (f := run_root_10_6) ok_root_10_6_7 h8
  have h6 := prepend (f := run_root_10_6) ok_root_10_6_6 h7
  have h5 := prepend (f := run_root_10_6) ok_root_10_6_5 h6
  have h4 := prepend (f := run_root_10_6) ok_root_10_6_4 h5
  have h3 := prepend (f := run_root_10_6) ok_root_10_6_3 h4
  have h2 := prepend (f := run_root_10_6) ok_root_10_6_2 h3
  have h1 := prepend (f := run_root_10_6) ok_root_10_6_1 h2
  have h0 := prepend (f := run_root_10_6) ok_root_10_6_0 h1
  exact h0

theorem ok_root_10_7 : run_root_10 T4_7 suffix14269 = some suffix14271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14271
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix14271 = some suffix14271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14271
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix14271 = some suffix14271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14271
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix14271 = some suffix14271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14271
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix14271 = some suffix14271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14271
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix812 = some suffix14271 := by
  have h12 : allH [] run_root_10 suffix14271 = some suffix14271 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix14271 = some suffix14320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 1759838735879679718, 2282049583865728002, 2822387499060424830, 2758457762818297862, 88086690500976566, 1552265616977567462, 2002668077696028606, 2479891308305599590, 1, 0, 1317884904742576126, 0, 620630340657453074, 8660585256105170, 988980703364379810, 1210078523880323474, 899516650099830990, 530769857281521410, 0, 7698104399845610, 6316774769130034, 52143246561598654, 7126684796557266, 7592074282596954, 7100055805942586, 0, 1435597154854717946, 13, 567053337522116962, 1354875408912943778, 1660482466855471794, 13, 1053037476554578570, 1516767500668144450, 0, 557342451144113066, 8150256964491978, 494881394232519642, 1034288604772473878, 13, 8114462371994758, 7504061787274278, 827769534339456070, 8061823319604518, 0, 0, 1580759979748015190, 2085163138005023490] ++ tail) = some tail from by
      intro tail
      rfl) suffix14320
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_11.v) T1_8 T2_11 L3 L4 L5 suffix0 = some suffix14320 := by
  have h12 : allH [] run_root suffix14320 = some suffix14320 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
