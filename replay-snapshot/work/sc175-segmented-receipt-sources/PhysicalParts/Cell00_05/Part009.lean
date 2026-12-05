import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_05.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_11_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_0.r T2_5.r T3_4.r T4_11.r T5_3.r suffix11205 = some suffix11206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_0.r T2_5.r T3_4.r T4_11.r T5_3.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11206
  | decide +kernel

theorem ok_root_4_11_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_11.v).add T5_3.v) T1_0 T2_5 T3_4 T4_11 T5_3 suffix10325 = some suffix11206 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_5 T3_4 T4_11 T5_3 suffix10326 = some suffix11206
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
            · exact ok_root_4_11_3_b0
            · exact ok_root_4_11_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10329)
            · exact ok_root_4_11_3_b2
            · exact ok_root_4_11_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
            · exact ok_root_4_11_3_b4
            · exact ok_root_4_11_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10331)
            · exact ok_root_4_11_3_b6
            · exact ok_root_4_11_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
            · exact ok_root_4_11_3_b8
            · exact ok_root_4_11_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10332)
            · exact ok_root_4_11_3_b10
            · exact ok_root_4_11_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
            · exact ok_root_4_11_3_b12
            · exact ok_root_4_11_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
            · exact ok_root_4_11_3_b14
            · exact ok_root_4_11_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10670)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10462)
            · exact ok_root_4_11_3_b16
            · exact ok_root_4_11_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10500)
            · exact ok_root_4_11_3_b18
            · exact ok_root_4_11_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10620)
            · exact ok_root_4_11_3_b20
            · exact ok_root_4_11_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10669)
            · exact ok_root_4_11_3_b22
            · exact ok_root_4_11_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
            · exact ok_root_4_11_3_b24
            · exact ok_root_4_11_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
            · exact ok_root_4_11_3_b26
            · exact ok_root_4_11_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11107)
            · exact ok_root_4_11_3_b28
            · exact ok_root_4_11_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
            · exact ok_root_4_11_3_b30
            · exact ok_root_4_11_3_b31

theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix11206 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_8 : run_root_4_11 T5_8 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_9 : run_root_4_11 T5_9 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_10 : run_root_4_11 T5_10 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11_11 : run_root_4_11 T5_11 suffix11207 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix4309 = some suffix11207 := by
  have h12 : allH [] run_root_4_11 suffix11207 = some suffix11207 := rfl
  have h11 := prepend (f := run_root_4_11) ok_root_4_11_11 h12
  have h10 := prepend (f := run_root_4_11) ok_root_4_11_10 h11
  have h9 := prepend (f := run_root_4_11) ok_root_4_11_9 h10
  have h8 := prepend (f := run_root_4_11) ok_root_4_11_8 h9
  have h7 := prepend (f := run_root_4_11) ok_root_4_11_7 h8
  have h6 := prepend (f := run_root_4_11) ok_root_4_11_6 h7
  have h5 := prepend (f := run_root_4_11) ok_root_4_11_5 h6
  have h4 := prepend (f := run_root_4_11) ok_root_4_11_4 h5
  have h3 := prepend (f := run_root_4_11) ok_root_4_11_3 h4
  have h2 := prepend (f := run_root_4_11) ok_root_4_11_2 h3
  have h1 := prepend (f := run_root_4_11) ok_root_4_11_1 h2
  have h0 := prepend (f := run_root_4_11) ok_root_4_11_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix2124 = some suffix11207 := by
  have h12 : allH [] run_root_4 suffix11207 = some suffix11207 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix11207 = some suffix11238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 0, 2380465948559979730, 2551676224832386082, 0, 2803525960470868782, 2695537610321981446, 3163365329916335038, 3398487242811559942, 1, 1, 0, 2027950528879718406, 2649825955402956806, 0, 0, 0, 2757167419740807894, 3378575155120285314, 3725081644142157830, 3189729844869300230, 4255907372836905734, 3941166173829210494, 0, 2190334541005652462, 2928835926826173818, 2802886744672903174, 3518501216778182854, 3145221812331397142, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11238
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix11238 = some suffix11240 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 3163525844525232134] ++ tail) = some tail from by
      intro tail
      rfl) suffix11240
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix11240 = some suffix11247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 3598382548619964486, 3296721019258343430, 3377706175149749014, 3062454390011204510] ++ tail) = some tail from by
      intro tail
      rfl) suffix11247
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix11247 = some suffix11254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 17, 17, 3017418376125114210, 2846281865196578450, 0, 2882310705165117090] ++ tail) = some tail from by
      intro tail
      rfl) suffix11254
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix11254 = some suffix11280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 17, 0, 3233593198472791058, 2982618716738453510, 0, 3553489639077933998, 3001160417408507910, 2847501356676497414, 2488699346051301382, 0, 1, 0, 3003275131778887694, 1, 0, 0, 0, 3012271512011789434, 0, 3084487368317186054, 1561680352260360434, 0, 0, 2606638610425189834] ++ tail) = some tail from by
      intro tail
      rfl) suffix11280
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix11280 = some suffix11312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2531339168890492906, 2730460182608877850, 0, 13, 0, 2739252487419598802, 2523656261351371758, 0, 0, 2380402935237009414, 2434938265750568966, 0, 2515721599830278150, 2407872257170178054, 2416870475983699974, 0, 2867789074166550886, 2579281339122229254, 0, 0, 0, 1922296064547116546, 0, 1967921314248683526, 1697072731510497286, 7767756694124474, 7610332858992618, 0, 0, 342270318120342754, 0, 80664577774983458] ++ tail) = some tail from by
      intro tail
      rfl) suffix11312
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix11312 = some suffix11328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1479178682454941694, 772351241728602110, 1133353855745005770, 1867229205096306890, 13, 1160613300250089058, 1984612976149141554, 1507540184774426630, 7240793839315362, 7442786159933674, 21, 197098461261101546, 8036148005378474, 1579268139905895410, 2056016382220283486, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11328
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_5.v) T1_0 T2_5 L3 L4 L5 suffix0 = some suffix11328 := by
  have h12 : allH [] run_root suffix11328 = some suffix11328 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_05
