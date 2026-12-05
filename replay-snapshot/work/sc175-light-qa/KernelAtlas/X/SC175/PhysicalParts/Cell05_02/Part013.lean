import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_02.Part012

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_10_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_10.l T5_1.r suffix14003 = some suffix14010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_10.l T5_1.r ([0, 1182859004398590170, 1579325304329406362, 2136944824758479626, 1354501566618506602, 1769140595047731862, 2254583774065571674] ++ tail) = some tail from by
      intro tail
      rfl) suffix14010
  | decide +kernel

theorem ok_root_3_10_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_1.l suffix14010 = some suffix14011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_1.l ([4410497376579156074] ++ tail) = some tail from by
      intro tail
      rfl) suffix14011
  | decide +kernel

theorem ok_root_3_10_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_1.r suffix14011 = some suffix14012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.l T4_10.r T5_1.r ([3519717036244990298] ++ tail) = some tail from by
      intro tail
      rfl) suffix14012
  | decide +kernel

theorem ok_root_3_10_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_1.l suffix14012 = some suffix14256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_1.l ([0, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 0, 123, 123, 123, 13, 123, 123, 123, 123, 123, 123, 1289881067839466518, 123, 123, 123, 123, 123, 123, 123, 13, 123, 123, 123, 13, 123, 123, 123, 123, 123, 123, 123, 123, 4072186445280417306, 2857164524204836706, 2703888206019264814, 1893768038648251402, 3153012317086770874, 2379198023778224098, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 3056479498718511770, 4608557925204825386, 2964762628186130522, 3262588890194616326, 2434340730780025206, 4076030260057126018, 2892581992252499594, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1411, 1411, 123, 123, 1411, 1411, 123, 123, 1411, 123, 123, 123, 123, 123, 2633396316671775218, 4608778507329033058, 3362082254339216642, 2695574979979706374, 2110494743683645446, 3342810015401197982, 2505817783788684298, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1411, 123, 123, 123, 123, 0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 1246969021237399558, 123, 123, 123, 123, 123, 123, 123, 1976216942571429894, 123, 123, 123, 123, 0, 1411, 1411, 1411, 1411, 1411, 123, 1411, 1411, 1411, 1411, 1411, 123, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 3226631217908040366, 2956888765754613766, 2542830841451577350, 3797998276891353094, 3100380895012380950] ++ tail) = some tail from by
      intro tail
      rfl) suffix14256
  | decide +kernel

theorem ok_root_3_10_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_1.r suffix14256 = some suffix14273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_10.l T5_1.r ([0, 1272746279060064082, 1785426560406424074, 13, 13, 1678175797956601298, 2163737724414830930, 1732078256173147218, 2181602589578094554, 1444384443149734830, 1884954353858025274, 1507302896512918046, 1929823224381568450, 1867947108050624710, 2290357484571944306, 1966766643352346630, 2308204757448655838] ++ tail) = some tail from by
      intro tail
      rfl) suffix14273
  | decide +kernel

theorem ok_root_3_10_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_1.l suffix14273 = some suffix14290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.l.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_1.l ([0, 3431751321925856178, 2828885084857642022, 3287636151281773122, 2801713953688537818, 3859751125962541810, 3189348529678183250, 3742499438173292946, 3233997850046458450, 3814610454099134714, 2901408872751970690, 3607436075340506914, 2874211353220065282, 4607260970042140490, 3581285289841584218, 4309953292540454202, 3423544954010281602] ++ tail) = some tail from by
      intro tail
      rfl) suffix14290
  | decide +kernel

theorem ok_root_3_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_1.r suffix14290 = some suffix14293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_1.r.v) T1_5.r T2_2.r T3_3.r T4_10.r T5_1.r ([0, 2694863413859879202, 2685662700743608226] ++ tail) = some tail from by
      intro tail
      rfl) suffix14293
  | decide +kernel

theorem ok_root_3_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_3.v).add T4_10.v).add T5_1.v) T1_5 T2_2 T3_3 T4_10 T5_1 suffix12941 = some suffix14293 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_2 T3_3 T4_10 T5_1 suffix12942 = some suffix14293
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13322)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13063)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13023)
            · exact ok_root_3_10_1_b0
            · exact ok_root_3_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13025)
            · exact ok_root_3_10_1_b2
            · exact ok_root_3_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13061)
            · exact ok_root_3_10_1_b4
            · exact ok_root_3_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13063)
            · exact ok_root_3_10_1_b6
            · exact ok_root_3_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13216)
            · exact ok_root_3_10_1_b8
            · exact ok_root_3_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
            · exact ok_root_3_10_1_b10
            · exact ok_root_3_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13315)
            · exact ok_root_3_10_1_b12
            · exact ok_root_3_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13321)
            · exact ok_root_3_10_1_b14
            · exact ok_root_3_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13450)
            · exact ok_root_3_10_1_b16
            · exact ok_root_3_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13452)
            · exact ok_root_3_10_1_b18
            · exact ok_root_3_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13537)
            · exact ok_root_3_10_1_b20
            · exact ok_root_3_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
            · exact ok_root_3_10_1_b22
            · exact ok_root_3_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14003)
            · exact ok_root_3_10_1_b24
            · exact ok_root_3_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14011)
            · exact ok_root_3_10_1_b26
            · exact ok_root_3_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14256)
            · exact ok_root_3_10_1_b28
            · exact ok_root_3_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14290)
            · exact ok_root_3_10_1_b30
            · exact ok_root_3_10_1_b31

theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix14293 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_9 : run_root_3_10 T5_9 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix14294 = some suffix14294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14294
  | decide +kernel

theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix14294 = some suffix14296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_11 ([0, 4174842896641517242] ++ tail) = some tail from by
      intro tail
      rfl) suffix14296
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix11489 = some suffix14296 := by
  have h12 : allH [] run_root_3_10 suffix14296 = some suffix14296 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

theorem ok_root_3_11 : run_root_3 T4_11 suffix14296 = some suffix14298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14298
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix5433 = some suffix14298 := by
  have h12 : allH [] run_root_3 suffix14298 = some suffix14298 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add v.v) T1_5 T2_2 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix14298 = some suffix14298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14298
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix14298 = some suffix14298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14298
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix14298 = some suffix14302 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 4562154476848577806, 4608426464790525714, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14302
  | decide +kernel

noncomputable def run_root_4_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_4.v).add T4_3.v).add v.v) T1_5 T2_2 T3_4 T4_3 v

theorem ok_root_4_3_0 : run_root_4_3 T5_0 suffix14302 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_1 : run_root_4_3 T5_1 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_2 : run_root_4_3 T5_2 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_3 : run_root_4_3 T5_3 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_4 : run_root_4_3 T5_4 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix14303 = some suffix14303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14303
  | decide +kernel

theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix14303 = some suffix14309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_9 ([0, 2413936670210017410, 2251806972249564858, 2837847626357829638, 2424461340987518982, 2855984376087310398] ++ tail) = some tail from by
      intro tail
      rfl) suffix14309
  | decide +kernel

theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_10.l suffix14310 = some suffix14378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_10.l ([0, 17, 17, 0, 17, 17, 17, 17, 1199, 1199, 17, 1199, 17, 17, 1199, 1199, 17, 2882311482393512282, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 3197563721672094862, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1199, 1199, 1159, 1159, 1159, 1159, 17, 17, 1199, 1159, 1159, 1159, 17, 17, 0, 17, 1159, 1159, 1159, 17, 4485593240839603086] ++ tail) = some tail from by
      intro tail
      rfl) suffix14378
  | decide +kernel

theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_10.r suffix14378 = some suffix14591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.l T4_3.l T5_10.r ([0, 2918339639780666390, 3404728270636817678, 0, 763, 763, 763, 763, 763, 763, 763, 763, 17, 763, 17, 2603087314017242326, 2260813501919948062, 763, 17, 763, 763, 763, 763, 763, 763, 763, 17, 2828267638857022566, 17, 763, 0, 763, 763, 763, 67, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 0, 1159, 67, 67, 67, 67, 67, 67, 67, 1159, 3526326010314587066, 1159, 67, 3625405618686311202, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 4607742724154894950, 1159, 763, 1159, 67, 1159, 67, 3251606519019953050, 67, 763, 67, 67, 67, 67, 67, 3197563211830885282, 3431750469704596410, 1199, 763, 1159, 67, 1159, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 67, 67, 2639115913233370174, 3026425043091942766, 0, 4607245521754630406, 4607680631922268706, 1159, 1159, 1159, 1159, 17, 4607856970641586346, 1159, 4607980399051229126, 0, 4608036628788165422, 4608212790739204694, 67, 763, 4608305570966239438, 763, 2792238876072266690, 3224584328630189206, 4220452866936019178, 4293508378950375562, 0, 3472283205602794330, 763, 763, 763, 4076922739129063306, 67, 4184820168829966130, 67, 21, 3089476829372382122, 763, 4094783180307961826, 4176195358910584698, 4220620224572954554, 763, 3314657175703673730, 763, 4005164109065623426, 4022813650262693762, 175, 21, 4040643305132791786, 4113074646981547906, 0, 763, 763, 763, 763, 67, 67, 67, 67, 763, 763, 21, 67, 67, 763, 763, 21, 763, 763, 763, 4607976430886803150, 4608415801641072706] ++ tail) = some tail from by
      intro tail
      rfl) suffix14591
  | decide +kernel

theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.l suffix14591 = some suffix14718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.l ([0, 17, 0, 1199, 1199, 1199, 1199, 1199, 763, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 17, 1199, 1199, 1199, 1540237484341357434, 1531229838544333886, 2558051978206643042, 0, 1199, 1199, 1199, 1199, 1159, 1159, 1199, 1199, 1199, 1199, 1199, 1199, 1159, 1159, 1199, 1199, 1199, 1199, 1199, 1199, 1159, 1159, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1159, 1199, 1199, 779252267067897626, 0, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 17, 1837474544351824898, 17, 3828065938553292226, 1432150912871864338, 2860517258814289286, 17, 3958670608273265826, 1954568744456178466, 2305850459965130642, 0, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 17, 1199, 1199, 1199, 2801246436091378594, 1199, 3986134269121681122, 175, 1199, 4066759249366161370, 1199, 1648324536840803722, 1801446460500079550, 17, 17, 4400023709909353430, 2296842170024850906] ++ tail) = some tail from by
      intro tail
      rfl) suffix14718
  | decide +kernel

theorem ok_root_4_3_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.l suffix14719 = some suffix14752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.l ([0, 763, 763, 763, 763, 763, 763, 763, 763, 17, 763, 1199, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 17, 763, 1199, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14752
  | decide +kernel

theorem ok_root_4_3_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.r suffix14752 = some suffix14778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14778
  | decide +kernel

theorem ok_root_4_3_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.l suffix14778 = some suffix14779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.l ([1567257755346849198] ++ tail) = some tail from by
      intro tail
      rfl) suffix14779
  | decide +kernel

theorem ok_root_4_3_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.r suffix14779 = some suffix14780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.r ([1946447850425281910] ++ tail) = some tail from by
      intro tail
      rfl) suffix14780
  | decide +kernel

theorem ok_root_4_3_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.l suffix14780 = some suffix14813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.l ([0, 763, 67, 763, 763, 67, 67, 763, 67, 763, 763, 763, 763, 1159, 67, 1199, 763, 763, 763, 763, 763, 763, 67, 763, 175, 763, 763, 763, 763, 1159, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14813
  | decide +kernel

theorem ok_root_4_3_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.r suffix14813 = some suffix14846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.r ([0, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 67, 67, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 763, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix14846
  | decide +kernel

theorem ok_root_4_3_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.l suffix14846 = some suffix14879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.l ([0, 763, 763, 1199, 763, 763, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 763, 763, 763, 763, 763, 763, 1199, 763, 763, 763, 1199, 763, 1199, 763, 1199, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14879
  | decide +kernel

theorem ok_root_4_3_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.r suffix14879 = some suffix14910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14910
  | decide +kernel

theorem ok_root_4_3_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.l suffix14910 = some suffix14911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.l ([4607240085265480094] ++ tail) = some tail from by
      intro tail
      rfl) suffix14911
  | decide +kernel

theorem ok_root_4_3_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.r suffix14911 = some suffix14912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.r ([2684150410924666478] ++ tail) = some tail from by
      intro tail
      rfl) suffix14912
  | decide +kernel

theorem ok_root_4_3_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.l suffix14912 = some suffix14913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.l ([1918538457369357654] ++ tail) = some tail from by
      intro tail
      rfl) suffix14913
  | decide +kernel

theorem ok_root_4_3_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.r suffix14913 = some suffix14914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.r ([2234722206815653118] ++ tail) = some tail from by
      intro tail
      rfl) suffix14914
  | decide +kernel

theorem ok_root_4_3_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.l suffix14914 = some suffix14938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.l ([0, 1199, 1199, 1199, 763, 1159, 1199, 1199, 1199, 4566739255346329526, 4607719947722406122, 1199, 1199, 1199, 763, 1199, 763, 1199, 1199, 1199, 763, 4607909553662617502, 1199, 1199] ++ tail) = some tail from by
      intro tail
      rfl) suffix14938
  | decide +kernel

theorem ok_root_4_3_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.r suffix14938 = some suffix14959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 1732091459982268842, 763, 763, 763, 763, 763, 763, 763, 763, 4608661624077379986, 4608194700903684142, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14959
  | decide +kernel

theorem ok_root_4_3_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.l suffix14959 = some suffix14976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.l ([0, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 763, 1199, 1199, 1199, 763, 1199, 1199, 1199, 1199] ++ tail) = some tail from by
      intro tail
      rfl) suffix14976
  | decide +kernel

theorem ok_root_4_3_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.r suffix14976 = some suffix14990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.l T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 1199, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix14990
  | decide +kernel

theorem ok_root_4_3_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.l suffix14990 = some suffix15016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.l ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 17, 763, 17, 763, 1199, 763, 763, 17, 763, 2585073327665089678, 763, 2341878690198408382, 763, 763, 17, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15016
  | decide +kernel

theorem ok_root_4_3_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.r suffix15016 = some suffix15040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.l T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15040
  | decide +kernel

theorem ok_root_4_3_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.l suffix15040 = some suffix15061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.l ([0, 1846482121562910094, 763, 763, 763, 1199, 763, 763, 1199, 763, 1199, 763, 2044640797073780014, 763, 2026626364254948598, 763, 1567258669956238654, 763, 2089676733251570902, 763, 1675344726064483726] ++ tail) = some tail from by
      intro tail
      rfl) suffix15061
  | decide +kernel

theorem ok_root_4_3_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.r suffix15061 = some suffix15082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.l T4_3.r.r T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15082
  | decide +kernel

theorem ok_root_4_3_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.l suffix15082 = some suffix15115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.l ([0, 763, 763, 763, 175, 175, 175, 175, 175, 1199, 763, 763, 763, 1199, 763, 1199, 763, 4607484087075156818, 175, 175, 175, 175, 175, 175, 175, 2981390429734058922, 763, 1199, 763, 4247554033247590178, 763, 1199, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15115
  | decide +kernel

theorem ok_root_4_3_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.r suffix15115 = some suffix15148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.l T5_10.r.r ([0, 763, 763, 763, 763, 67, 67, 175, 67, 763, 763, 763, 763, 763, 67, 763, 763, 763, 763, 175, 763, 175, 175, 175, 175, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15148
  | decide +kernel

theorem ok_root_4_3_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.l suffix15148 = some suffix15181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.l ([0, 763, 763, 1199, 763, 175, 175, 1199, 175, 1199, 763, 1199, 763, 1199, 763, 1199, 763, 1199, 175, 1199, 763, 175, 175, 175, 175, 1199, 763, 1199, 763, 1199, 763, 1199, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15181
  | decide +kernel

theorem ok_root_4_3_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.r suffix15181 = some suffix15214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.l T3_4.l.r T4_3.r.r T5_10.r.r ([0, 763, 763, 763, 763, 175, 175, 175, 763, 763, 763, 763, 763, 763, 763, 763, 763, 175, 763, 763, 763, 175, 175, 175, 175, 763, 763, 763, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15214
  | decide +kernel

theorem ok_root_4_3_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.l suffix15214 = some suffix15215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.l ([4607671970138744642] ++ tail) = some tail from by
      intro tail
      rfl) suffix15215
  | decide +kernel

theorem ok_root_4_3_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.r suffix15215 = some suffix15216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.l T5_10.r.r ([2972381839116266694] ++ tail) = some tail from by
      intro tail
      rfl) suffix15216
  | decide +kernel

theorem ok_root_4_3_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.l suffix15216 = some suffix15217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.l ([4607327956924245446] ++ tail) = some tail from by
      intro tail
      rfl) suffix15217
  | decide +kernel

theorem ok_root_4_3_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.r suffix15217 = some suffix15218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.l T4_3.r.r T5_10.r.r ([2693157301168557438] ++ tail) = some tail from by
      intro tail
      rfl) suffix15218
  | decide +kernel

theorem ok_root_4_3_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.l suffix15218 = some suffix15234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.l ([0, 1199, 4607905328060061470, 1199, 763, 1199, 1199, 1199, 763, 1199, 1199, 1199, 1199, 4382978449246000970, 1199, 1199] ++ tail) = some tail from by
      intro tail
      rfl) suffix15234
  | decide +kernel

theorem ok_root_4_3_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.r suffix15234 = some suffix15249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.l T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 1199, 763, 763, 763, 763, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15249
  | decide +kernel

theorem ok_root_4_3_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.l suffix15249 = some suffix15270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.l.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.l ([0, 1199, 763, 1199, 1199, 1199, 763, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199] ++ tail) = some tail from by
      intro tail
      rfl) suffix15270
  | decide +kernel

theorem ok_root_4_3_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.r suffix15270 = some suffix15295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_10.r.r.v) T1_5.l.r T2_2.l.r T3_4.l.r T4_3.r.r T5_10.r.r ([0, 763, 763, 763, 763, 763, 763, 763, 763, 763, 763, 1199, 763, 763, 763, 763, 763, 763, 763, 763, 763, 1199, 763, 1199, 763] ++ tail) = some tail from by
      intro tail
      rfl) suffix15295
  | decide +kernel

theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.r suffix14718 = some suffix15295 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_4.l T4_3.r T5_10.r suffix14719 = some suffix15295
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14990)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14752)
            · exact ok_root_4_3_10_b3_b0
            · exact ok_root_4_3_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14779)
            · exact ok_root_4_3_10_b3_b2
            · exact ok_root_4_3_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14813)
            · exact ok_root_4_3_10_b3_b4
            · exact ok_root_4_3_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14879)
            · exact ok_root_4_3_10_b3_b6
            · exact ok_root_4_3_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14911)
            · exact ok_root_4_3_10_b3_b8
            · exact ok_root_4_3_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14913)
            · exact ok_root_4_3_10_b3_b10
            · exact ok_root_4_3_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14938)
            · exact ok_root_4_3_10_b3_b12
            · exact ok_root_4_3_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14976)
            · exact ok_root_4_3_10_b3_b14
            · exact ok_root_4_3_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15214)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15016)
            · exact ok_root_4_3_10_b3_b16
            · exact ok_root_4_3_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15061)
            · exact ok_root_4_3_10_b3_b18
            · exact ok_root_4_3_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15115)
            · exact ok_root_4_3_10_b3_b20
            · exact ok_root_4_3_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15181)
            · exact ok_root_4_3_10_b3_b22
            · exact ok_root_4_3_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15215)
            · exact ok_root_4_3_10_b3_b24
            · exact ok_root_4_3_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15217)
            · exact ok_root_4_3_10_b3_b26
            · exact ok_root_4_3_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15234)
            · exact ok_root_4_3_10_b3_b28
            · exact ok_root_4_3_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15270)
            · exact ok_root_4_3_10_b3_b30
            · exact ok_root_4_3_10_b3_b31

theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_10.l suffix15295 = some suffix15329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_10.l ([0, 4510799190860226806, 2947372332629319686, 0, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 3165554200581758982, 4400024726089188390, 3291584535328530558, 3997203798565781510] ++ tail) = some tail from by
      intro tail
      rfl) suffix15329
  | decide +kernel

theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_10.r suffix15329 = some suffix15513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_5.l T2_2.l T3_4.r T4_3.l T5_10.r ([0, 0, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 67, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 3575267400106418830, 9, 3327850672239952206, 3399907999989695190, 4195924310778070082, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 1159, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 3327674612940595782, 9, 4610080298184045318, 4610585652365915126, 0, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 1159, 67, 67, 1159, 67, 4591960707653702478, 175, 175, 4043712907762180102, 175, 4610309323044991518, 4215025666742157318, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 4610502690936779358, 67, 67, 67, 3755631459442933766, 3845799959787839870, 4610308618285777190, 4608666940756457190, 3764550577391042750, 3737555084437873262] ++ tail) = some tail from by
      intro tail
      rfl) suffix15513
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
