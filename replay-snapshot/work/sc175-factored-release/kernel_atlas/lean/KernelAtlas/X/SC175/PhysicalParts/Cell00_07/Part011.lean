import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_07.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_3.r suffix14086 = some suffix14207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_3.r ([0, 1958213660539099270, 782388555153414810, 737080974650644938, 520890480175618746, 0, 527, 5, 5, 527, 5, 319, 527, 319, 5, 527, 5, 527, 527, 527, 527, 527, 5, 1105891701794282718, 5, 817732316972456962, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 953847206069146898, 403981303629748434, 493869354950072522, 241641284534540754, 0, 319, 319, 319, 319, 319, 527, 319, 319, 319, 527, 319, 527, 527, 527, 319, 527, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 527, 319, 319, 1245697392821410066, 0, 319, 319, 319, 319, 5, 349648776601803378, 319, 763689499334023954, 664223330835897638, 565364359094606826, 5, 511329908153130014, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1070021604047591994, 817653564477282994, 5, 601471891873471362, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix14207
  | decide +kernel

theorem ok_root_10_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_3.l suffix14207 = some suffix14208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_3.l ([609398830723919690] ++ tail) = some tail from by
      intro tail
      rfl) suffix14208
  | decide +kernel

theorem ok_root_10_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_3.r suffix14208 = some suffix14212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_3.r ([0, 1024782515874831926, 700277627818089830, 439324575747021902] ++ tail) = some tail from by
      intro tail
      rfl) suffix14212
  | decide +kernel

theorem ok_root_10_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_10.v).add T5_3.v) T1_0 T2_7 T3_10 T4_10 T5_3 suffix12386 = some suffix14212 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_7 T3_10 T4_10 T5_3 suffix12387 = some suffix14212
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12430)
            · exact ok_root_10_10_3_b0
            · exact ok_root_10_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
            · exact ok_root_10_10_3_b2
            · exact ok_root_10_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
            · exact ok_root_10_10_3_b4
            · exact ok_root_10_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_10_10_3_b6
            · exact ok_root_10_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12594)
            · exact ok_root_10_10_3_b8
            · exact ok_root_10_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12601)
            · exact ok_root_10_10_3_b10
            · exact ok_root_10_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_10_10_3_b12
            · exact ok_root_10_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12699)
            · exact ok_root_10_10_3_b14
            · exact ok_root_10_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13079)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12913)
            · exact ok_root_10_10_3_b16
            · exact ok_root_10_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12917)
            · exact ok_root_10_10_3_b18
            · exact ok_root_10_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13074)
            · exact ok_root_10_10_3_b20
            · exact ok_root_10_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13079)
            · exact ok_root_10_10_3_b22
            · exact ok_root_10_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13584)
            · exact ok_root_10_10_3_b24
            · exact ok_root_10_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13698)
            · exact ok_root_10_10_3_b26
            · exact ok_root_10_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14086)
            · exact ok_root_10_10_3_b28
            · exact ok_root_10_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14208)
            · exact ok_root_10_10_3_b30
            · exact ok_root_10_10_3_b31

theorem ok_root_10_10_4 : run_root_10_10 T5_4 suffix14212 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_4 ([0, 3362395094190798882, 1939092783000197498] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_5 : run_root_10_10 T5_5 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_6 : run_root_10_10 T5_6 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_7 : run_root_10_10 T5_7 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_8 : run_root_10_10 T5_8 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_9 : run_root_10_10 T5_9 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_10 : run_root_10_10 T5_10 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10_11 : run_root_10_10 T5_11 suffix14215 = some suffix14215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14215
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix11545 = some suffix14215 := by
  have h12 : allH [] run_root_10_10 suffix14215 = some suffix14215 := rfl
  have h11 := prepend (f := run_root_10_10) ok_root_10_10_11 h12
  have h10 := prepend (f := run_root_10_10) ok_root_10_10_10 h11
  have h9 := prepend (f := run_root_10_10) ok_root_10_10_9 h10
  have h8 := prepend (f := run_root_10_10) ok_root_10_10_8 h9
  have h7 := prepend (f := run_root_10_10) ok_root_10_10_7 h8
  have h6 := prepend (f := run_root_10_10) ok_root_10_10_6 h7
  have h5 := prepend (f := run_root_10_10) ok_root_10_10_5 h6
  have h4 := prepend (f := run_root_10_10) ok_root_10_10_4 h5
  have h3 := prepend (f := run_root_10_10) ok_root_10_10_3 h4
  have h2 := prepend (f := run_root_10_10) ok_root_10_10_2 h3
  have h1 := prepend (f := run_root_10_10) ok_root_10_10_1 h2
  have h0 := prepend (f := run_root_10_10) ok_root_10_10_0 h1
  exact h0

theorem ok_root_10_11 : run_root_10 T4_11 suffix14215 = some suffix14217 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14217
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix825 = some suffix14217 := by
  have h12 : allH [] run_root_10 suffix14217 = some suffix14217 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix14217 = some suffix14266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1191721430624186366, 1587765905185599486, 0, 2954528477185378898, 3208273014578308930, 3111032974251968314, 0, 0, 6397219563555762, 9, 0, 2065507367635454306, 7002583321545522, 6722460353604218, 0, 7629698142518774, 727968366752440190, 782161782890273034, 7207777979079490, 1686822357253872450, 340043759733857798, 0, 1443855444979227734, 1106605675405915626, 16505644332882298, 1786024300835248474, 1060795030156876626, 1632830944169695658, 0, 7338796140952998, 21, 7251170175442926, 7197792657858414, 7048851598126026, 21, 6723804127288798, 6758443282083262, 0, 7497289484623374, 817828519869423094, 304452994827558870, 7198604645833530, 21, 295112561966193990, 1114855354392386394, 6855372442992222, 628431251480517950, 0, 421378789248573438] ++ tail) = some tail from by
      intro tail
      rfl) suffix14266
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_7.v) T1_0 T2_7 L3 L4 L5 suffix0 = some suffix14266 := by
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
