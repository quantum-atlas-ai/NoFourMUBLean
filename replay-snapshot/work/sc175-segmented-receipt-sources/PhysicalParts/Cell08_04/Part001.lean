import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.l T4_11.l T5_0.l suffix1000 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.l T4_11.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_8_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.l T4_11.l T5_0.r suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.l T4_11.l T5_0.r ([3272262063614750726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_8_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.l T4_11.r T5_0.l suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.l T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_8_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.l T4_11.r T5_0.r suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.l T4_11.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_8_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.r T4_11.l T5_0.l suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.r T4_11.l T5_0.l ([2245064643548460770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_8_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.r T4_11.l T5_0.r suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.r T4_11.l T5_0.r ([2840320899867997014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_8_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.r T4_11.r T5_0.l suffix1003 = some suffix1004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.r T3_8.r T4_11.r T5_0.l ([2766647095472101130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1004
  | decide +kernel

theorem ok_root_8_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.r T4_11.r T5_0.r suffix1004 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.r T3_8.r T4_11.r T5_0.r ([0, 5, 3047548540810162230, 3118279693149663918, 3474696189612134406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_8_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add T4_11.v).add T5_0.v) T1_8 T2_4 T3_8 T4_11 T5_0 suffix461 = some suffix1009 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_4 T3_8 T4_11 T5_0 suffix462 = some suffix1009
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
            · exact ok_root_8_11_0_b0
            · exact ok_root_8_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
            · exact ok_root_8_11_0_b2
            · exact ok_root_8_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
            · exact ok_root_8_11_0_b4
            · exact ok_root_8_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_8_11_0_b6
            · exact ok_root_8_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b8
            · exact ok_root_8_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b10
            · exact ok_root_8_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b12
            · exact ok_root_8_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_11_0_b14
            · exact ok_root_8_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_8_11_0_b16
            · exact ok_root_8_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_8_11_0_b18
            · exact ok_root_8_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
            · exact ok_root_8_11_0_b20
            · exact ok_root_8_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
            · exact ok_root_8_11_0_b22
            · exact ok_root_8_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_8_11_0_b24
            · exact ok_root_8_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_8_11_0_b26
            · exact ok_root_8_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_8_11_0_b28
            · exact ok_root_8_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
            · exact ok_root_8_11_0_b30
            · exact ok_root_8_11_0_b31

theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix1009 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_1 ([0, 1, 2642470985281826830, 3119552496892178438, 0, 1, 1, 3619065224997167110, 1, 3897664484816838662, 1, 3511031816334041094, 1, 0, 2831977205732995078, 1941047064985071926, 2777766601404994070, 2885646284548023110, 1994553682253968458, 3138019387080233046, 2588835318945084014, 0, 3065668076913881094, 1, 3308344084136112134, 1, 2363963870034243590, 2769032080916631822, 2795566993111732230, 3066006194288209926, 3227639436895555590, 1, 2948860247604285446, 3173587784098549766, 3317904497173377030, 3353924034674855942, 3236812706449752566, 0, 87, 87, 87, 87, 87, 87, 87, 87, 1, 1, 1, 1, 87, 3538299361155850246, 87, 1, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3772503585051877382, 0, 2265051134554681710, 2525820108818850510, 87, 87, 1499694584794100654, 1994720807987811302, 87, 2210875997907268310, 2688178479202807814, 2822987315464507766, 2957928744841981958, 3120145726075801646, 2022111901135098174, 2390896837733347958, 2373085143679103062, 2652070431740481862, 87, 87, 87, 87, 87, 2039519310093362474, 87, 87, 2678960088226689446, 2786791392912622278, 87, 87, 2066839974534525710, 2390694527870239694, 87, 87, 2723644241252737974, 0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3344978613881679878, 87, 87, 2741853028477693958, 2985178568972472326, 87, 3254933198323593222, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3164860665502835270, 3407791703123423238, 3462010279853629558, 3645964063582642182, 3664364786351300614, 3102157715594006534, 3092851449666478638, 3475266738595229702, 3511576264016937094, 3273100988422602758, 3173753514773033694, 3637475112211640326, 3520592259373088862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix1160 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_4 : run_root_8_11 T5_4 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix1161 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix1161 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_11 ([0, 2117790396162504514, 1596247891468867970, 2145045072951196162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix461 = some suffix1165 := by
  have h12 : allH [] run_root_8_11 suffix1165 = some suffix1165 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix110 = some suffix1165 := by
  have h12 : allH [] run_root_8 suffix1165 = some suffix1165 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add v.v) T1_8 T2_4 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_4 T3_9 T4_0 v

theorem ok_root_9_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_0.l suffix1166 = some suffix1167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_0.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1167
  | decide +kernel

theorem ok_root_9_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_0.r suffix1167 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_0.l T5_0.r ([2128367560321816186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_9_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_0.l suffix1168 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_9_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_0.r suffix1168 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.l T4_0.r T5_0.r ([2560458132340905466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_9_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_0.l suffix1169 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_9_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_0.r suffix1169 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_0.l T5_0.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_9_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_0.l suffix1170 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_9_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_0.r suffix1170 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_9.r T4_0.r T5_0.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_0.l suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_0.r suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_0.l suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_0.r suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.l T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_0.l suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_0.r suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_0.l suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_0.r suffix1171 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_9.r T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_9_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.l suffix1171 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.l ([2226575973274323418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_9_0_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l suffix1173 = some suffix1174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l ([1911711216430192594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1174
  | decide +kernel

theorem ok_root_9_0_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r suffix1174 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r ([0, 1215, 215, 659, 215, 659, 215, 659, 215, 9, 2227472990079947686, 1215, 1215, 659, 1804275379775108474, 659, 659, 1215, 215, 659, 215, 659, 215, 659, 215, 1215, 1215, 1215, 1215, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_9_0_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l suffix1207 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l ([2271577163133253546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_9_0_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r suffix1208 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r ([2397862653473437138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_9_0_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_9_0_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r suffix1210 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r ([1389900366735489058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_9_0_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l suffix1211 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_9_0_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r suffix1212 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r ([1776840679170955210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_9_0_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l suffix1213 = some suffix1214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l ([2280944718734300794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1214
  | decide +kernel

theorem ok_root_9_0_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r suffix1214 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r ([2569535481297326942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_9_0_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l suffix1215 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_9_0_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r suffix1215 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r ([2992276077016724262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_9_0_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix1216 = some suffix1217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1217
  | decide +kernel

theorem ok_root_9_0_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix1217 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r ([1876227403516687994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_9_0_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix1218 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_9_0_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix1219 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r ([2254142954576139802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_9_0_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l suffix1220 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.l ([0, 1215, 1215, 1215, 1215, 9, 659, 659, 659, 9, 1215, 1215, 1215, 9, 23, 9, 659, 1215, 1215, 1215, 1215, 1551159638327511586, 1215, 1215, 659, 2145212662574864530, 23, 1215, 1215, 23, 23, 9, 1215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_9_0_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r suffix1253 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.l T5_0.r.r ([0, 1215, 1215, 1215, 215, 659, 659, 659, 215, 1215, 1215, 1215, 1215, 23, 1215, 659, 659, 87, 87, 1215, 87, 1215, 1215, 659, 659, 23, 87, 1215, 1215, 23, 23, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_9_0_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l suffix1286 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.l ([2576955977898027282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_9_0_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r suffix1287 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.l T4_0.l.r T5_0.r.r ([0, 659, 215, 1215, 215, 659, 215, 659, 215, 1215, 1215, 1215, 1215, 659, 659, 659, 659, 1215, 1215, 1215, 1215, 659, 659, 659, 659, 1215, 1215, 1215, 1215, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_9_0_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l suffix1320 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.l ([1425428018380147210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_9_0_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r suffix1321 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.l T5_0.r.r ([0, 659, 659, 659, 215, 659, 659, 659, 659, 23, 23, 659, 659, 23, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 23, 23, 659, 659, 23, 23, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_9_0_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l suffix1354 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.l ([1884285230314826218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

theorem ok_root_9_0_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r suffix1355 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_9.l.r T4_0.l.r T5_0.r.r ([0, 659, 215, 659, 215, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_9_0_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l suffix1388 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.l ([2451589095163770690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_9_0_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r suffix1389 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.l T5_0.r.r ([0, 23, 1215, 1215, 1215, 23, 23, 659, 659, 23, 23, 3298160306353582574, 1215, 23, 23, 2641056827193381970, 1215, 23, 23, 1215, 1215, 23, 23, 23, 23, 23, 23, 1215, 1215, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_9_0_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l suffix1422 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.l ([3009257381272172330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_9_0_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r suffix1423 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.l T4_0.l.r T5_0.r.r ([0, 1215, 1215, 1215, 1215, 659, 659, 659, 659, 1215, 1215, 1215, 1215, 659, 1215, 1215, 1215, 1215, 659, 659, 659, 659, 1215, 1215, 1215, 1215, 1215, 1215, 1215] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_9_0_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.l ([1839644714630002906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_9_0_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r suffix1453 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.l T5_0.r.r ([0, 23, 23, 659, 659, 23, 23, 659, 659, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_9_0_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l suffix1486 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.l ([2289494727309965482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_9_0_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r suffix1487 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_9.l.r T4_0.l.r T5_0.r.r ([0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 23, 659, 659] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_9_0_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.r suffix1172 = some suffix1520 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_9.l T4_0.l T5_0.r suffix1173 = some suffix1520
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
            · exact ok_root_9_0_0_b17_b0
            · exact ok_root_9_0_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_9_0_0_b17_b2
            · exact ok_root_9_0_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
            · exact ok_root_9_0_0_b17_b4
            · exact ok_root_9_0_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
            · exact ok_root_9_0_0_b17_b6
            · exact ok_root_9_0_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1214)
            · exact ok_root_9_0_0_b17_b8
            · exact ok_root_9_0_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1215)
            · exact ok_root_9_0_0_b17_b10
            · exact ok_root_9_0_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1217)
            · exact ok_root_9_0_0_b17_b12
            · exact ok_root_9_0_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1219)
            · exact ok_root_9_0_0_b17_b14
            · exact ok_root_9_0_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_9_0_0_b17_b16
            · exact ok_root_9_0_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_9_0_0_b17_b18
            · exact ok_root_9_0_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
            · exact ok_root_9_0_0_b17_b20
            · exact ok_root_9_0_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_9_0_0_b17_b22
            · exact ok_root_9_0_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_9_0_0_b17_b24
            · exact ok_root_9_0_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
            · exact ok_root_9_0_0_b17_b26
            · exact ok_root_9_0_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_9_0_0_b17_b28
            · exact ok_root_9_0_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_9_0_0_b17_b30
            · exact ok_root_9_0_0_b17_b31

theorem ok_root_9_0_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_0.l suffix1520 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_9_0_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_0.r suffix1520 = some suffix1557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.l T4_0.r T5_0.r ([0, 2811639957388793266, 9, 9, 3116693248193259786, 3544420863927912290, 9, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 3107985116067498234, 4228888559034070022, 9, 3252566084589516434, 3886738415553529418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1557
  | decide +kernel

theorem ok_root_9_0_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_0.l suffix1557 = some suffix1558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_0.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1558
  | decide +kernel

theorem ok_root_9_0_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_0.r suffix1558 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_9.r T4_0.l T5_0.r ([0, 9, 9, 9, 9, 9, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 23, 23, 659, 659, 659, 659, 659, 659, 9, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 9, 9, 9, 0, 23, 23, 659, 659, 659, 23, 659, 23, 23, 23, 23, 23, 23, 659, 659, 23, 23, 23, 23, 23, 23, 23, 9, 0, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 659, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_9_0_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_0.r T5_0.l suffix1665 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_9.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_04
