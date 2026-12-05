import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_01.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.l.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.l suffix6336 = some suffix6607 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.l suffix6337 = some suffix6607
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6471)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
            · exact ok_root_2_9_9_b30_b0
            · exact ok_root_2_9_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6372)
            · exact ok_root_2_9_9_b30_b2
            · exact ok_root_2_9_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6404)
            · exact ok_root_2_9_9_b30_b4
            · exact ok_root_2_9_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6438)
            · exact ok_root_2_9_9_b30_b6
            · exact ok_root_2_9_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6472)
            · exact ok_root_2_9_9_b30_b8
            · exact ok_root_2_9_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
            · exact ok_root_2_9_9_b30_b10
            · exact ok_root_2_9_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6530)
            · exact ok_root_2_9_9_b30_b12
            · exact ok_root_2_9_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
            · exact ok_root_2_9_9_b30_b14
            · exact ok_root_2_9_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_2_9_9_b30_b16
            · exact ok_root_2_9_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
            · exact ok_root_2_9_9_b30_b18
            · exact ok_root_2_9_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
            · exact ok_root_2_9_9_b30_b20
            · exact ok_root_2_9_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6602)
            · exact ok_root_2_9_9_b30_b22
            · exact ok_root_2_9_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
            · exact ok_root_2_9_9_b30_b24
            · exact ok_root_2_9_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
            · exact ok_root_2_9_9_b30_b26
            · exact ok_root_2_9_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
            · exact ok_root_2_9_9_b30_b28
            · exact ok_root_2_9_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
            · exact ok_root_2_9_9_b30_b30
            · exact ok_root_2_9_9_b30_b31

theorem ok_root_2_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.r suffix6607 = some suffix6619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_9.r.v) T1_8.r T2_1.r T3_2.r T4_9.r T5_9.r ([0, 2073538200380844802, 1497174205160069578, 1739664898048920362, 2063532645214079970, 2425628211274139794, 13, 2456959895390770982, 13, 13, 1262863879133813634, 1758989913332734250] ++ tail) = some tail from by
      intro tail
      rfl) suffix6619
  | decide +kernel

theorem ok_root_2_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_9.v).add T5_9.v) T1_8 T2_1 T3_2 T4_9 T5_9 suffix4890 = some suffix6619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_1 T3_2 T4_9 T5_9 suffix4891 = some suffix6619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
            · exact ok_root_2_9_9_b0
            · exact ok_root_2_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_2_9_9_b2
            · exact ok_root_2_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
            · exact ok_root_2_9_9_b4
            · exact ok_root_2_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_2_9_9_b6
            · exact ok_root_2_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
            · exact ok_root_2_9_9_b8
            · exact ok_root_2_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5564)
            · exact ok_root_2_9_9_b10
            · exact ok_root_2_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_2_9_9_b12
            · exact ok_root_2_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6034)
            · exact ok_root_2_9_9_b14
            · exact ok_root_2_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
            · exact ok_root_2_9_9_b16
            · exact ok_root_2_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
            · exact ok_root_2_9_9_b18
            · exact ok_root_2_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
            · exact ok_root_2_9_9_b20
            · exact ok_root_2_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6260)
            · exact ok_root_2_9_9_b22
            · exact ok_root_2_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6262)
            · exact ok_root_2_9_9_b24
            · exact ok_root_2_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
            · exact ok_root_2_9_9_b26
            · exact ok_root_2_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
            · exact ok_root_2_9_9_b28
            · exact ok_root_2_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6607)
            · exact ok_root_2_9_9_b30
            · exact ok_root_2_9_9_b31

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix6619 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([0, 3654046583065692274] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix3051 = some suffix6621 := by
  have h12 : allH [] run_root_2_9 suffix6621 = some suffix6621 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_1 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix6621 = some suffix6621 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6621
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix6621 = some suffix6622 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6622
  | decide +kernel

theorem ok_root_2_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_8.l suffix6623 = some suffix6632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_8.l ([0, 3020868233726006930, 3066010161001854146, 3575594217403486622, 1751900113368315914, 1553592333781460554, 2372517390442813298, 2445365859348358602, 2355364450293801950] ++ tail) = some tail from by
      intro tail
      rfl) suffix6632
  | decide +kernel

theorem ok_root_2_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_8.r suffix6632 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_10.l T5_8.r ([0, 5, 5, 3110117491699881834, 0, 299, 299, 299, 1455, 299, 299, 1455, 1455, 1455, 299, 299, 1455, 1455, 5, 5, 3493626992262125146, 5, 3646815693845828730, 0, 5, 299, 299, 5, 5, 5, 299, 299, 5, 5, 1455, 1455, 5, 299, 299, 5, 299, 5, 5, 5, 5, 299, 299, 5, 5, 5, 5, 2147143200035314274, 0, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 5, 5, 0, 1455, 1455, 5, 1455, 1455, 1455, 3591985668932244946, 1455, 1455, 1455, 5, 1455, 551, 551, 551, 551, 1455, 1455, 2741583861678208682, 1455, 1455, 551, 2687501083773318658, 1455, 1455, 551, 2994533013608248346, 1455, 551, 551, 551, 551, 0, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 299, 299, 551, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 551, 551, 551, 551, 2632921043668310354, 2803265615014402706, 2031121659255478694, 2318766485876513918, 3075052166117857338, 5, 0, 3575743458575298926, 551, 3908473561568146038, 5, 551, 551, 551, 551, 17, 3927041735796707630, 4241731137883533902, 551, 551, 551, 551, 551, 551, 3057706072657945382, 551, 551, 551, 551, 551, 17, 551, 17, 551, 551, 551, 551, 551, 0, 1455, 1455, 1455, 1455, 299, 299, 551, 551, 1455, 1455, 5, 1455, 299, 299, 551, 551, 551, 1455, 551, 1455, 551, 551, 551, 551, 551, 535, 551, 1455, 551, 535, 551, 551, 3174166894361974514, 2633201702701898470] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_2_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_8.l suffix6833 = some suffix6834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_8.l ([2345284274447456898] ++ tail) = some tail from by
      intro tail
      rfl) suffix6834
  | decide +kernel

theorem ok_root_2_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_8.r suffix6834 = some suffix6835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.l T4_10.r T5_8.r ([2533964327514282570] ++ tail) = some tail from by
      intro tail
      rfl) suffix6835
  | decide +kernel

theorem ok_root_2_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.l suffix6835 = some suffix6840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.l ([0, 2921780623855637294, 1391207660767487122, 2309335054398887474, 2229281450574635446] ++ tail) = some tail from by
      intro tail
      rfl) suffix6840
  | decide +kernel

theorem ok_root_2_10_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix6841 = some suffix6842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l ([3146067536232060418] ++ tail) = some tail from by
      intro tail
      rfl) suffix6842
  | decide +kernel

theorem ok_root_2_10_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix6842 = some suffix6864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix6864
  | decide +kernel

theorem ok_root_2_10_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix6864 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l ([3290006587590055754] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_10_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix6865 = some suffix6866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6866
  | decide +kernel

theorem ok_root_2_10_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix6866 = some suffix6867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l ([3001829469226112066] ++ tail) = some tail from by
      intro tail
      rfl) suffix6867
  | decide +kernel

theorem ok_root_2_10_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix6867 = some suffix6873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix6873
  | decide +kernel

theorem ok_root_2_10_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix6873 = some suffix6873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6873
  | decide +kernel

theorem ok_root_2_10_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix6873 = some suffix6874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r ([3352247579176867946] ++ tail) = some tail from by
      intro tail
      rfl) suffix6874
  | decide +kernel

theorem ok_root_2_10_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix6874 = some suffix6875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l ([3827083313818972558] ++ tail) = some tail from by
      intro tail
      rfl) suffix6875
  | decide +kernel

theorem ok_root_2_10_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix6875 = some suffix6908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix6908
  | decide +kernel

theorem ok_root_2_10_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix6908 = some suffix6909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l ([3718402937458791658] ++ tail) = some tail from by
      intro tail
      rfl) suffix6909
  | decide +kernel

theorem ok_root_2_10_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix6909 = some suffix6910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r ([3591641943345469210] ++ tail) = some tail from by
      intro tail
      rfl) suffix6910
  | decide +kernel

theorem ok_root_2_10_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix6910 = some suffix6911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l ([3529647732074229766] ++ tail) = some tail from by
      intro tail
      rfl) suffix6911
  | decide +kernel

theorem ok_root_2_10_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix6911 = some suffix6933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix6933
  | decide +kernel

theorem ok_root_2_10_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix6933 = some suffix6933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6933
  | decide +kernel

theorem ok_root_2_10_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix6933 = some suffix6934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.l T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r ([3735599059503683066] ++ tail) = some tail from by
      intro tail
      rfl) suffix6934
  | decide +kernel

theorem ok_root_2_10_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l suffix6934 = some suffix6966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.l ([0, 552742085603296926, 299, 3601028121245087034, 3528143231319545794, 2993525956478227390, 299, 3573179356400326474, 551, 299, 551, 551, 299, 299, 551, 299, 551, 551, 2624441892930893130, 551, 21, 551, 2543377099655226522, 551, 551, 551, 551, 551, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix6966
  | decide +kernel

theorem ok_root_2_10_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r suffix6966 = some suffix6999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.l T5_8.r.r ([0, 299, 299, 1455, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 551, 1455, 299, 299, 551, 299, 299, 299, 551, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix6999
  | decide +kernel

theorem ok_root_2_10_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l suffix6999 = some suffix7000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.l ([2587753389467236466] ++ tail) = some tail from by
      intro tail
      rfl) suffix7000
  | decide +kernel

theorem ok_root_2_10_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r suffix7000 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.l T4_10.l.r T5_8.r.r ([0, 5, 5, 5, 5, 551, 1455, 5, 5, 299, 299, 5, 5, 3306859653324872194, 1455, 5, 5, 3342844555752905162, 3297267273818970962, 3482588068332968234, 5, 551, 551, 551, 5, 551, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_2_10_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l suffix7029 = some suffix7040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.l ([0, 299, 299, 299, 299, 2713282433339864914, 551, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7040
  | decide +kernel

theorem ok_root_2_10_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r suffix7040 = some suffix7069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7069
  | decide +kernel

theorem ok_root_2_10_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l suffix7069 = some suffix7070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.l ([2452460682818950994] ++ tail) = some tail from by
      intro tail
      rfl) suffix7070
  | decide +kernel

theorem ok_root_2_10_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r suffix7070 = some suffix7086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.l T3_2.r.r T4_10.l.r T5_8.r.r ([0, 299, 299, 5, 299, 3369831072190699922, 3315211363705428802, 3482126067651582530, 3333155479353301818, 299, 299, 551, 551, 299, 299, 3644546131171481866] ++ tail) = some tail from by
      intro tail
      rfl) suffix7086
  | decide +kernel

theorem ok_root_2_10_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l suffix7086 = some suffix7118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.l ([0, 551, 299, 551, 299, 299, 299, 551, 299, 551, 299, 551, 551, 299, 299, 299, 551, 299, 551, 551, 551, 299, 551, 299, 551, 551, 551, 551, 551, 299, 551, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7118
  | decide +kernel

theorem ok_root_2_10_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r suffix7118 = some suffix7151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7151
  | decide +kernel

theorem ok_root_2_10_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l suffix7151 = some suffix7152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.l ([3101924608333739386] ++ tail) = some tail from by
      intro tail
      rfl) suffix7152
  | decide +kernel

theorem ok_root_2_10_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r suffix7152 = some suffix7185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.l T4_10.l.r T5_8.r.r ([0, 551, 299, 551, 5, 299, 299, 551, 551, 551, 299, 551, 551, 299, 299, 551, 299, 551, 551, 551, 551, 299, 299, 551, 551, 551, 551, 551, 551, 299, 299, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix7185
  | decide +kernel

theorem ok_root_2_10_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l suffix7185 = some suffix7203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.l ([0, 299, 299, 299, 299, 299, 299, 551, 299, 551, 299, 299, 299, 551, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7203
  | decide +kernel

theorem ok_root_2_10_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r suffix7203 = some suffix7236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.l T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7236
  | decide +kernel

theorem ok_root_2_10_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l suffix7236 = some suffix7237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.l.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.l ([2984659494401569798] ++ tail) = some tail from by
      intro tail
      rfl) suffix7237
  | decide +kernel

theorem ok_root_2_10_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r suffix7237 = some suffix7264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_1.l.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_8.r.r.v) T1_8.l.r T2_1.l.r T3_2.r.r T4_10.l.r T5_8.r.r ([0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 299, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix7264
  | decide +kernel

theorem ok_root_2_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.r suffix6840 = some suffix7264 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_1.l T3_2.r T4_10.l T5_8.r suffix6841 = some suffix7264
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6934)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6842)
            · exact ok_root_2_10_8_b5_b0
            · exact ok_root_2_10_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6865)
            · exact ok_root_2_10_8_b5_b2
            · exact ok_root_2_10_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
            · exact ok_root_2_10_8_b5_b4
            · exact ok_root_2_10_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
            · exact ok_root_2_10_8_b5_b6
            · exact ok_root_2_10_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_2_10_8_b5_b8
            · exact ok_root_2_10_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_2_10_8_b5_b10
            · exact ok_root_2_10_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6911)
            · exact ok_root_2_10_8_b5_b12
            · exact ok_root_2_10_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6933)
            · exact ok_root_2_10_8_b5_b14
            · exact ok_root_2_10_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7086)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6966)
            · exact ok_root_2_10_8_b5_b16
            · exact ok_root_2_10_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
            · exact ok_root_2_10_8_b5_b18
            · exact ok_root_2_10_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7040)
            · exact ok_root_2_10_8_b5_b20
            · exact ok_root_2_10_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7070)
            · exact ok_root_2_10_8_b5_b22
            · exact ok_root_2_10_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
            · exact ok_root_2_10_8_b5_b24
            · exact ok_root_2_10_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7152)
            · exact ok_root_2_10_8_b5_b26
            · exact ok_root_2_10_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_2_10_8_b5_b28
            · exact ok_root_2_10_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7237)
            · exact ok_root_2_10_8_b5_b30
            · exact ok_root_2_10_8_b5_b31

theorem ok_root_2_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_8.l suffix7264 = some suffix7264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7264
  | decide +kernel

theorem ok_root_2_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_8.r suffix7264 = some suffix7271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_2.r T4_10.r T5_8.r ([0, 2911845316619671754, 3001257113268787706, 3064052618964769218, 3299709158068205274, 3316993009244969090, 3442909321401210818] ++ tail) = some tail from by
      intro tail
      rfl) suffix7271
  | decide +kernel

theorem ok_root_2_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_8.l suffix7271 = some suffix7272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_8.l ([2904653993941619978] ++ tail) = some tail from by
      intro tail
      rfl) suffix7272
  | decide +kernel

theorem ok_root_2_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_8.r suffix7272 = some suffix7321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_10.l T5_8.r ([0, 4133995929407591294, 3908001670411326978, 4449556204498259982, 4133221504789779474, 5, 4611438629037134014, 3157022101908538650, 2963365940324301218, 3574863257246111698, 3102979091147899670, 0, 4224349516738466030, 535, 4548046255460192774, 5, 551, 535, 551, 551, 3900116310991036630, 4368490801119531254, 4278076173177196918, 4611061199692427846, 3846073124111392814, 535, 4296125799008538798, 4611061234077446550, 3093971466784088758, 535, 3737740717218255534, 4331961116465828742, 551, 535, 551, 551, 17, 535, 3593704384742416958, 4008018130072588918, 551, 535, 551, 551, 3444725498390426850, 3736975517891434122, 3719971385566602410, 3701957167538324118, 4070875053758583850] ++ tail) = some tail from by
      intro tail
      rfl) suffix7321
  | decide +kernel

theorem ok_root_2_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_8.l suffix7321 = some suffix7321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7321
  | decide +kernel

theorem ok_root_2_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_8.r suffix7321 = some suffix7322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.l T4_10.r T5_8.r ([3119801834445740410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7322
  | decide +kernel

theorem ok_root_2_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_8.l suffix7322 = some suffix7323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_8.l ([2805328615227367430] ++ tail) = some tail from by
      intro tail
      rfl) suffix7323
  | decide +kernel

theorem ok_root_2_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_8.r suffix7323 = some suffix7484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_10.l T5_8.r ([0, 3836450534157389830, 4484625884883456198, 4033593003858728122, 3426244470169395206, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 4321814944694669942, 4124627588512505862, 3655874875359805446, 3021914529884504238, 0, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 551, 551, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 299, 299, 551, 535, 551, 551, 299, 299, 299, 299, 3503325293442896606, 0, 551, 551, 551, 551, 299, 299, 551, 551, 551, 551, 5, 551, 299, 551, 551, 551, 551, 551, 299, 299, 551, 551, 551, 551, 551, 551, 551, 299, 551, 551, 2787269875618390022, 0, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 3521383895806427254, 0, 299, 299, 551, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 299, 299, 299, 299, 551, 299, 299, 299, 551, 299, 3274036544790405126, 3665928628335198214, 4206036076836073926, 3255494140961538054, 4043704214806953990] ++ tail) = some tail from by
      intro tail
      rfl) suffix7484
  | decide +kernel

theorem ok_root_2_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_8.l suffix7484 = some suffix7484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7484
  | decide +kernel

theorem ok_root_2_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_8.r suffix7484 = some suffix7487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_2.r T4_10.r T5_8.r ([0, 3745450914429802130, 3925515992385508634] ++ tail) = some tail from by
      intro tail
      rfl) suffix7487
  | decide +kernel

theorem ok_root_2_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_8.l suffix7487 = some suffix7488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_8.l ([171004204500503490] ++ tail) = some tail from by
      intro tail
      rfl) suffix7488
  | decide +kernel

theorem ok_root_2_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_8.r suffix7488 = some suffix7653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_2.l T4_10.l T5_8.r ([0, 8873884020878734, 656006134184640510, 1201968394749033798, 1831121336353693166, 0, 8855613424670906, 1455, 837668736136620042, 115954492671074270, 21, 1455, 729582473928959786, 79767366104055310, 954761137221510714, 1455, 1661827128659977634, 1463572430388070474, 551, 551, 551, 551, 21, 21, 8432405127477682, 45033694640159162, 21, 551, 666530778107336346, 551, 0, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 551, 551, 551, 551, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 1455, 551, 1455, 551, 551, 1026002674292218934, 1560536292247215774, 1346574536461379954, 1508584118332887038, 2084664352527403426, 2354616456353684558, 0, 17, 551, 2112186919590044762, 551, 551, 551, 551, 551, 17, 551, 551, 551, 551, 551, 551, 459364250800510858, 1089868954092930818, 551, 551, 551, 551, 17, 17, 551, 551, 551, 0, 551, 1455, 551, 1455, 551, 551, 551, 551, 551, 1455, 551, 551, 551, 535, 551, 551, 1455, 1455, 1455, 1455, 551, 551, 551, 551, 1455, 1455, 551, 1455, 551, 551, 551, 551, 1976534169984182434, 0, 3263900151554512818, 1455, 5, 5, 551, 551, 551, 551, 551, 2237657981938310862, 3719111270826448194, 5, 551, 551, 551, 551, 1589514379179198794, 1560896334675050494, 551, 551, 551, 551, 2175096430838908514, 2256020658441062714, 3192163459831863410, 551, 551, 551, 551, 7931895416204122, 7320120962215262, 8275861214350502, 7382732247936958, 8951017667145198, 8969713173641762, 8388458912439414, 990377024187378186, 431992036885769726] ++ tail) = some tail from by
      intro tail
      rfl) suffix7653
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_01
