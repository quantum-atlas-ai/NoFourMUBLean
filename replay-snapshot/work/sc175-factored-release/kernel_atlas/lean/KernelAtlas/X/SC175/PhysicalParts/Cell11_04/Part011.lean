import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_04.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3 : run_root_4 T4_3 suffix14114 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix14116 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix14116 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix14116 = some suffix14116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14116
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix14116 = some suffix14117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([2814016616885383550] ++ tail) = some tail from by
      intro tail
      rfl) suffix14117
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix14117 = some suffix14119 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([2067148713016168606, 1831880734524551174] ++ tail) = some tail from by
      intro tail
      rfl) suffix14119
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix14119 = some suffix14123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 2363453026413492298, 0, 1859173013920249642] ++ tail) = some tail from by
      intro tail
      rfl) suffix14123
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix14123 = some suffix14131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 2453230350070729162, 0, 13, 2228085553325975922, 13, 2335996022849243594, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14131
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix14131 = some suffix14134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14134
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix13778 = some suffix14134 := by
  have h12 : allH [] run_root_4 suffix14134 = some suffix14134 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix14134 = some suffix14177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2318070759458609378, 0, 1, 3038041458624327686, 3698987937191424382, 0, 0, 3387983577335128214, 2874960805716992006, 9, 2865503722059895774, 2469345748382560622, 0, 2145394975128924166, 1, 2930113053703401478, 3325074561480782638, 0, 0, 3608013313095577870, 3162698480526389254, 3823631829680091550, 3472940950751563782, 3370338794559365126, 3563632809965826054, 3144133136908284978, 2829101546354446846, 3134853731216478894, 3307023465280983374, 3491253218404831718, 0, 2856911471700303878, 3126775519823024134, 1, 2532167904275230726, 2909982055485378726, 3037028137020108806, 3315820193849315334, 2614570544140189702, 0, 0, 13, 2339889489844319442] ++ tail) = some tail from by
      intro tail
      rfl) suffix14177
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix14177 = some suffix14186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2236515247025135622, 0, 0, 3251605831492719502, 2821059239717638150, 3197562498861437142, 3589375649186419502, 3797715149510569990, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14186
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix14186 = some suffix14193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 2792238678316926442, 3352976224793812998, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14193
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix14193 = some suffix14212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2918339879703915234, 0, 0, 0, 1, 0, 0, 1, 2552676147447279622, 0, 1309815106992762886, 2958861923471937654, 0, 0, 0, 1400615160996468130, 1035824492811900418, 8907326756443126, 8274497567139554] ++ tail) = some tail from by
      intro tail
      rfl) suffix14212
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix14212 = some suffix14243 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3341678004841069630, 3215577747867343602, 3261141569662622594, 0, 0, 0, 0, 2687210151779729414, 4237222500608528390, 2777646481886060550, 0, 1913068321208922118, 0, 1597223538844209158, 413537157685178478, 8010769840910766, 1237155829363242246, 2859088174799754490, 0, 0, 62528386785866786, 0, 2192730471341070818, 963766954520765750, 2030705623426856130, 1246780221621622522, 504293685584721530, 1948915152660298298, 8221214169741162, 8001440558590394, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14243
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14243 = some suffix14256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2136944826506377418, 0, 125122381818466310, 7750803909203402, 7636969818732290, 179877371560589098, 494345270478239810, 8247399931615298, 1209981766672227266, 953514082130156718, 7354520101539486, 7126976986680694, 7232761989229670] ++ tail) = some tail from by
      intro tail
      rfl) suffix14256
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix14256 = some suffix14266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1115197426668412710, 1043315711709027926, 2787109413150792202, 2148212846248405074, 2786898178144738034, 0, 944155056845074430, 359056575629144062, 565801359141654526, 7733366381096950] ++ tail) = some tail from by
      intro tail
      rfl) suffix14266
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_4.v) T1_11 T2_4 L3 L4 L5 suffix0 = some suffix14266 := by
  have h12 : allH [] run_root suffix14266 = some suffix14266 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
