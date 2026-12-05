import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_10.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.r suffix7069 = some suffix7172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.r ([0, 476282045071771370, 7419260497176546, 1088963944017570738, 458328333963676594, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1985550723677464434, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 845577214180304906, 0, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 1814157601304718266, 854759205568105478, 1273558752181537674, 1224978654108193266, 43729773069117442, 0, 507, 507, 507, 507, 485587443418958902, 1034973752680311722] ++ tail) = some tail from by
      intro tail
      rfl) suffix7172
  | decide +kernel

theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_6 T2_10 T3_7 T4_8 T5_1 suffix2479 = some suffix7172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_7 T4_8 T5_1 suffix2480 = some suffix7172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2622)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2896)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3412)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3933)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5828)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6683)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix7172 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_2 ([0, 3844221252027424774, 3663857961054175238, 3363378435552839234, 0, 2516429121213098138, 9, 2111263089287072578, 2156555155805505578] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix7181 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix7181 = some suffix7184 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_11 ([0, 645484682090763922, 1352276672257611682] ++ tail) = some tail from by
      intro tail
      rfl) suffix7184
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix621 = some suffix7184 := by
  have h12 : allH [] run_root_7_8 suffix7184 = some suffix7184 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

theorem ok_root_7_9 : run_root_7 T4_9 suffix7184 = some suffix7235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 256712424025749266, 0, 6169164577658954, 5869892283750274, 21, 0, 0, 490900330003805314, 518107074836558750, 1188958118079918782, 4934005967230050, 5066428084351814, 0, 464891106660307686, 0, 6081490907175034, 6477683738876074, 7453426584812498, 368014178275707890, 6424521388415074, 6715118338726002, 7444656580176706, 7796761622883314, 0, 6953127126776050, 935502821206870906, 7058560445003906, 575303022400859034, 1034670085608172354, 0, 5619997870675202, 5721573620724734, 21, 6143639972697218, 0, 0, 6661990188685394, 6882192742447186, 21, 7699996412210018, 21, 21, 21, 0, 7155240485734458, 152066061605899202, 719493097526233946, 7199143930652674, 7876158614432602, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7235
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix7235 = some suffix7237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([211677315647724322, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7237
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix7237 = some suffix7238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([2180208408297688302] ++ tail) = some tail from by
      intro tail
      rfl) suffix7238
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix314 = some suffix7238 := by
  have h12 : allH [] run_root_7 suffix7238 = some suffix7238 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_10.v).add T3_8.v).add v.v) T1_6 T2_10 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix7238 = some suffix7239 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([2164237731313142250] ++ tail) = some tail from by
      intro tail
      rfl) suffix7239
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix7239 = some suffix7277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 1994010645316671442, 0, 359052116018349746, 7488848693094786, 6970900567477582, 0, 1133851519107278018, 2020852992620561762, 0, 7977555698943874, 8329510401656410, 8003419765975138, 61647414877612498, 314024914919377218, 7172831673118070, 7480507530668722, 7682799706540746, 0, 143982907385615506, 8434234258540482, 1282130892724930658, 539230262097021546, 1516290770241517922, 2191304001031841930, 9, 0, 772486079756971022, 1272402894878083994, 87991713181224350, 538377779807473070, 9, 915906376223960894, 1551010036025822734, 0, 9, 1524656361511250898, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7277
  | decide +kernel

noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_8.v).add T4_2.v).add v.v) T1_6 T2_10 T3_8 T4_2 v

theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix7277 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_0 ([0, 1968070735066542766, 2525386859625744330, 3012905479567295014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix7281 = some suffix7281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7281
  | decide +kernel

theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix7281 = some suffix7286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_10 ([0, 8021270764660578, 2074448457052985266, 917128554125204282, 2056512017375697042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7286
  | decide +kernel

theorem ok_root_8_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.l T4_2.l T5_11.l suffix7287 = some suffix7290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.l T4_2.l T5_11.l ([0, 818696355778266242, 1161233809612210766] ++ tail) = some tail from by
      intro tail
      rfl) suffix7290
  | decide +kernel

theorem ok_root_8_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.l T4_2.l T5_11.r suffix7290 = some suffix7291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.l T4_2.l T5_11.r ([2192381334422028294] ++ tail) = some tail from by
      intro tail
      rfl) suffix7291
  | decide +kernel

theorem ok_root_8_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.l T4_2.r T5_11.l suffix7291 = some suffix7291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7291
  | decide +kernel

theorem ok_root_8_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.l T4_2.r T5_11.r suffix7291 = some suffix7291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7291
  | decide +kernel

theorem ok_root_8_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.r T4_2.l T5_11.l suffix7291 = some suffix7306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.r T4_2.l T5_11.l ([0, 8575716548830206, 189150623891923326, 8214578544019058, 8636623228994786, 477380146284405030, 80273142791087682, 269864131054265354, 225109611622355334, 981634496465297414, 7959852329748538, 8381935417878282, 8628382049473706, 351279738768433742, 8091741682403554] ++ tail) = some tail from by
      intro tail
      rfl) suffix7306
  | decide +kernel

theorem ok_root_8_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.r T4_2.l T5_11.r suffix7306 = some suffix7320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.r T4_2.l T5_11.r ([0, 927740438258507822, 369293539230245678, 1116890441207542334, 17, 909726699970380222, 1877674317869142430, 1733409452433981446, 243193186723095866, 1256502191569228834, 1143912469524340974, 1859948903855521798, 8478734686390330, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7320
  | decide +kernel

theorem ok_root_8_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.r T4_2.r T5_11.l suffix7320 = some suffix7322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.r T4_2.r T5_11.l ([0, 1175270885864710150] ++ tail) = some tail from by
      intro tail
      rfl) suffix7322
  | decide +kernel

theorem ok_root_8_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.r T4_2.r T5_11.r suffix7322 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.r T4_2.r T5_11.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.l T4_2.l T5_11.l suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.l T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.l T4_2.l T5_11.r suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.l T4_2.r T5_11.l suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.l T4_2.r T5_11.r suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.r T4_2.l T5_11.l suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.r T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.r T4_2.l T5_11.r suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.r T4_2.r T5_11.l suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.r T4_2.r T5_11.r suffix7324 = some suffix7324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7324
  | decide +kernel

theorem ok_root_8_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.l T4_2.l T5_11.l suffix7324 = some suffix7328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.l T4_2.l T5_11.l ([0, 1326851047197525970, 1669265355582359186, 1796030251492405646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7328
  | decide +kernel

theorem ok_root_8_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.l T4_2.l T5_11.r suffix7328 = some suffix7329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.l T4_2.l T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7329
  | decide +kernel

theorem ok_root_8_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.l T4_2.r T5_11.l suffix7329 = some suffix7330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.l T4_2.r T5_11.l ([2975748727651701030] ++ tail) = some tail from by
      intro tail
      rfl) suffix7330
  | decide +kernel

theorem ok_root_8_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.l T4_2.r T5_11.r suffix7330 = some suffix7330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7330
  | decide +kernel

theorem ok_root_8_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.r T4_2.l T5_11.l suffix7330 = some suffix7496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.r T4_2.l T5_11.l ([0, 763980258688858474, 1818996848339412598, 854654784664507874, 0, 440824996743599046, 531424746341322918, 143, 143, 369294791130829102, 143, 809341711251052338, 989683608187483586, 143, 143, 143, 143, 143, 16497069955873602, 0, 143, 143, 143, 143, 143, 143, 143, 143, 295368402939091962, 1163, 142721005218560490, 143, 1163, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 610206960113970526, 143, 143, 143, 439096562636828070, 143, 143, 143, 53225157443024834, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 7823958390098810, 8452854252157010, 1398222545547615234, 2601536651256740090, 1443759920083294586, 0, 1159936386318023178, 143, 143, 827285741217388482, 143, 1343959447890550006, 143, 1191373622963665562, 143, 853304582976929182, 0, 1163, 143, 143, 143, 143, 143, 143, 143, 916055910224375462, 9, 781317357817380134, 143, 762951115172064998, 143, 143, 143, 1586405935588839422, 9, 1352474065328263022, 143, 1478354660335546366, 143, 143, 143, 143, 9, 943033527724596950, 143, 862874733140532042, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 952418959444516086, 143, 817750775861336866, 143, 143, 143, 143, 143, 610646764031249894, 566173718687423370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7496
  | decide +kernel

theorem ok_root_8_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.r T4_2.l T5_11.r suffix7496 = some suffix7647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.r T4_2.l T5_11.r ([0, 1768502154783893370, 9, 0, 143, 143, 143, 143, 143, 143, 2580121210502250502, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 2056713680324802730, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 179237768476470154, 9, 144114841468331730, 1026819555833832834, 9, 0, 143, 143, 143, 143, 143, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 9, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 0, 143, 143, 143, 143, 143, 143, 143, 1326683224140647606, 737719521532570506, 1804706328202201530] ++ tail) = some tail from by
      intro tail
      rfl) suffix7647
  | decide +kernel

theorem ok_root_8_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.r T4_2.r T5_11.l suffix7647 = some suffix7697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.r T4_2.r T5_11.l ([0, 1327769785592713990, 1688374114299523078, 837000391215289506, 0, 657524566230642806, 143, 143, 143, 143, 143, 143, 143, 143, 143, 657463002278252830, 143, 143, 143, 1724507747821064198, 5, 3350404517286909074, 1399110265605199906, 0, 143, 143, 599, 143, 143, 143, 599, 143, 143, 143, 143, 143, 599, 143, 599, 143, 143, 143, 599, 143, 143, 143, 143, 143, 1949204192836981630, 998839868945602610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7697
  | decide +kernel

theorem ok_root_8_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.r T4_2.r T5_11.r suffix7697 = some suffix7749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.r T4_2.r T5_11.r ([0, 2237539812000776198, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 2463035275604361222, 17, 3985684090266882970, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 0, 143, 143, 143, 143, 143, 0, 143, 143, 918734063903323682, 1787927730195154034] ++ tail) = some tail from by
      intro tail
      rfl) suffix7749
  | decide +kernel

theorem ok_root_8_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.l T4_2.l T5_11.l suffix7749 = some suffix7749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.l T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7749
  | decide +kernel

theorem ok_root_8_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.l T4_2.l T5_11.r suffix7749 = some suffix7749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7749
  | decide +kernel

theorem ok_root_8_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.l T4_2.r T5_11.l suffix7749 = some suffix7749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7749
  | decide +kernel

theorem ok_root_8_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.l T4_2.r T5_11.r suffix7749 = some suffix7749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7749
  | decide +kernel

theorem ok_root_8_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.r T4_2.l T5_11.l suffix7749 = some suffix7749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.r T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7749
  | decide +kernel

theorem ok_root_8_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.r T4_2.l T5_11.r suffix7749 = some suffix7750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.r T4_2.l T5_11.r ([1489925048341875170] ++ tail) = some tail from by
      intro tail
      rfl) suffix7750
  | decide +kernel

theorem ok_root_8_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.r T4_2.r T5_11.l suffix7750 = some suffix7750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7750
  | decide +kernel

theorem ok_root_8_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.r T4_2.r T5_11.r suffix7750 = some suffix7750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7750
  | decide +kernel

theorem ok_root_8_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_8.v).add T4_2.v).add T5_11.v) T1_6 T2_10 T3_8 T4_2 T5_11 suffix7286 = some suffix7750 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_8 T4_2 T5_11 suffix7287 = some suffix7750
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7290)
            · exact ok_root_8_2_11_b0
            · exact ok_root_8_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
            · exact ok_root_8_2_11_b2
            · exact ok_root_8_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_8_2_11_b4
            · exact ok_root_8_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7322)
            · exact ok_root_8_2_11_b6
            · exact ok_root_8_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b8
            · exact ok_root_8_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b10
            · exact ok_root_8_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b12
            · exact ok_root_8_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b14
            · exact ok_root_8_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7328)
            · exact ok_root_8_2_11_b16
            · exact ok_root_8_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
            · exact ok_root_8_2_11_b18
            · exact ok_root_8_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7496)
            · exact ok_root_8_2_11_b20
            · exact ok_root_8_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7697)
            · exact ok_root_8_2_11_b22
            · exact ok_root_8_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_8_2_11_b24
            · exact ok_root_8_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_8_2_11_b26
            · exact ok_root_8_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_8_2_11_b28
            · exact ok_root_8_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
            · exact ok_root_8_2_11_b30
            · exact ok_root_8_2_11_b31

theorem ok_root_8_2 : run_root_8 T4_2 suffix7277 = some suffix7750 := by
  have h12 : allH [] run_root_8_2 suffix7750 = some suffix7750 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

theorem ok_root_8_3 : run_root_8 T4_3 suffix7750 = some suffix7752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7752
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix7752 = some suffix7753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([4501192731049259014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7753
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix7753 = some suffix7754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7754
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix7754 = some suffix7754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7754
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix7754 = some suffix7763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 2210132727400573290, 13, 0, 2670630795213245058, 3021752627132976278, 2931356926607797122, 0, 494643900931714390] ++ tail) = some tail from by
      intro tail
      rfl) suffix7763
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix7763 = some suffix7874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0, 8985729392295230, 7822098729716578, 8142229125225106, 1598087380020784374, 8309422341283406, 441163653524958686, 7856982915140594, 0, 0, 1778206895381728566, 2003237678176152678, 1318629151143611622, 1642800475053034582, 1125009646028008766, 1516726159665015966, 0, 980885910967503842, 1822825944820378362, 0, 8284674403576838, 0, 2102703030487821838, 2201580427546406158, 1589011868006042974, 1814077740683291830, 1967656751756676702, 17, 1417919182890077614, 1697019429232938238, 2553405280643182422, 2508088595371699702, 1940520804783336998, 2057456477737307462, 2445389447308808102, 2445099884908613206, 1805465747139047022, 1967437373417041302, 0, 2273523964432755822, 1967129905298517054, 1877084378339478662, 2480891522423606566, 2147423166276488374, 9, 17, 2075418434695892230, 2165411408434949278, 0, 1174522802110508278, 1489704493181439094, 962897711758323006, 1336608597209074870, 962739691321617542, 1498939892638551414, 1715007336384277718, 1106977578023243006, 1408648478801988734, 1309841622285987254, 1579952235790355734, 854837717570506046, 1210542992014863550, 1733012990340246782, 0, 9, 1588757434143312990, 1868059492409560166, 9, 9, 9, 1760017167717026990, 1904079647954168918, 1462683032856071270, 9, 1850045102489947318, 2156491285347831038, 2300334404425149454, 1859043239364021350, 2138068753275956178, 0, 1210806488258260478, 17, 1643397870643687102, 1868402265159077350, 0, 2021419314121682262, 0, 692725843430215062, 1151996299938147582, 21, 1098234149889617414, 1426873940593937758, 539656267017563534, 998926714935569670, 801058293163191910, 1237766856968506798, 701742070706056534, 0, 1453675928090487966, 1651974860204362990, 1832066128870509718, 1291590347740130470, 1525733556488121430, 1525918162772151606, 1088972473822547174, 1912928534714494046, 0, 2543458879415208618, 9, 1994037703609002890, 7091183405558090] ++ tail) = some tail from by
      intro tail
      rfl) suffix7874
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix7874 = some suffix7881 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0, 755481826795392198, 1669571736353491890, 7888927895923814, 890717681087401078, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7881
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix7881 = some suffix7881 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7881
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix7881 = some suffix7881 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7881
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix7238 = some suffix7881 := by
  have h12 : allH [] run_root_8 suffix7881 = some suffix7881 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_10.v).add T3_9.v).add v.v) T1_6 T2_10 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix7881 = some suffix7881 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7881
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix7881 = some suffix7921 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 1044321847786330754, 215763769098067358, 2020728245295594266, 1026051155693469582, 2444466695061993634, 0, 6960915758697662, 0, 0, 21, 7523907949210506, 21, 0, 8090585926453682, 7813791554137158, 881493796439186322, 7637312039824646, 8062873519398598, 21, 7812409954536542, 0, 6935183921589670, 6987856457420534, 21, 6969693724339910, 474579795273306110, 997005700693651454, 753872464607555582, 0, 925738977563848158, 1731891445531524166, 295287385668620286, 1236574093012524694, 70434014802341534, 1767305151693606382, 1316874579744657406, 1974584207589072430, 7118386347920774, 7680295934427086] ++ tail) = some tail from by
      intro tail
      rfl) suffix7921
  | decide +kernel

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_9.v).add T4_2.v).add v.v) T1_6 T2_10 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix7921 = some suffix7986 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([0, 1256500521514817458, 1976962077721360098, 1796932349052900326, 1116228608582744850, 1679160969382091202, 1697052223494580538, 0, 2263930897281219018, 2544124947911931258, 1966868174481652738, 2291369043895466058, 1328559115625478018, 962747198925536518, 873694587447138890, 2921438279460665730, 2470489201829272806, 2696213622471383802, 2047855567974664818, 9, 1633809433466518718, 2489590029495933290, 0, 2787556651966058822, 2516672171404735882, 17, 3156227297883174250, 2786496722362259426, 2867715447987127722, 2148213741386274418, 1778917511580023114, 17, 2751422300031678386, 0, 1876540898577775726, 2182935207591655858, 711256485446130766, 2308411472981294758, 2479829734867024722, 2668963326946802306, 13, 1281917462915637118, 1143162244003561334, 1957953136836140270, 1300344029265895038, 2156340219244583738, 0, 2399222339409381298, 1409270448187623538, 2606115243040835882, 13, 13, 13, 1715163378523974338, 2237220295292402122, 2066505722914957242, 1750787555624455018, 2048104296346003770, 2390307498267486746, 1489958987174251322, 1553738891295902130, 36025116558229414, 1481223070939569286, 765607724601372070, 1742545615158786914] ++ tail) = some tail from by
      intro tail
      rfl) suffix7986
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix7986 = some suffix7987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([2498913699121117226] ++ tail) = some tail from by
      intro tail
      rfl) suffix7987
  | decide +kernel

theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix7987 = some suffix7988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_2 ([2210746162988708166] ++ tail) = some tail from by
      intro tail
      rfl) suffix7988
  | decide +kernel

theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix7988 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_3 ([2227973802295447558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix7989 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix7989 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix7989 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix7989 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix7989 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix7989 = some suffix7989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7989
  | decide +kernel

theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix7989 = some suffix7994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_10 ([0, 7602678923921938, 7383163261648310, 1327016581108079418, 7215401923546622] ++ tail) = some tail from by
      intro tail
      rfl) suffix7994
  | decide +kernel

theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_9.l T4_2.l T5_11.l suffix7995 = some suffix8007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_9.l T4_2.l T5_11.l ([0, 21, 8979053236954030, 7770298369075578, 8446849675565282, 8293623608112890, 8829751390577986, 7866346580617818, 21, 8468647703553986, 21, 8328751684536242] ++ tail) = some tail from by
      intro tail
      rfl) suffix8007
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
