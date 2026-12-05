import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_9_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.r suffix6709 = some suffix6710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_8.r.r T4_9.r.r T5_3.l.r ([2841197386752966662] ++ tail) = some tail from by
      intro tail
      rfl) suffix6710
  | decide +kernel

theorem ok_root_8_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.l suffix6439 = some suffix6710 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.l suffix6440 = some suffix6710
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6441)
            · exact ok_root_8_9_3_b30_b0
            · exact ok_root_8_9_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6475)
            · exact ok_root_8_9_3_b30_b2
            · exact ok_root_8_9_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
            · exact ok_root_8_9_3_b30_b4
            · exact ok_root_8_9_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6541)
            · exact ok_root_8_9_3_b30_b6
            · exact ok_root_8_9_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6575)
            · exact ok_root_8_9_3_b30_b8
            · exact ok_root_8_9_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6607)
            · exact ok_root_8_9_3_b30_b10
            · exact ok_root_8_9_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6633)
            · exact ok_root_8_9_3_b30_b12
            · exact ok_root_8_9_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6667)
            · exact ok_root_8_9_3_b30_b14
            · exact ok_root_8_9_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
            · exact ok_root_8_9_3_b30_b16
            · exact ok_root_8_9_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
            · exact ok_root_8_9_3_b30_b18
            · exact ok_root_8_9_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
            · exact ok_root_8_9_3_b30_b20
            · exact ok_root_8_9_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
            · exact ok_root_8_9_3_b30_b22
            · exact ok_root_8_9_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
            · exact ok_root_8_9_3_b30_b24
            · exact ok_root_8_9_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6707)
            · exact ok_root_8_9_3_b30_b26
            · exact ok_root_8_9_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6708)
            · exact ok_root_8_9_3_b30_b28
            · exact ok_root_8_9_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6709)
            · exact ok_root_8_9_3_b30_b30
            · exact ok_root_8_9_3_b30_b31

theorem ok_root_8_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.r suffix6710 = some suffix6722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_3.r ([0, 3853333884105834502, 3917118417112145926, 4403116128911630342, 4546967632066940934, 3209468001286242310, 1, 4037888049351458822, 1, 1, 3809014906097393670, 3237057109638299654] ++ tail) = some tail from by
      intro tail
      rfl) suffix6722
  | decide +kernel

theorem ok_root_8_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_3.v) T1_2 T2_1 T3_8 T4_9 T5_3 suffix4993 = some suffix6722 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_9 T5_3 suffix4994 = some suffix6722
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4998)
            · exact ok_root_8_9_3_b0
            · exact ok_root_8_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5167)
            · exact ok_root_8_9_3_b2
            · exact ok_root_8_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_8_9_3_b4
            · exact ok_root_8_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5499)
            · exact ok_root_8_9_3_b6
            · exact ok_root_8_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
            · exact ok_root_8_9_3_b8
            · exact ok_root_8_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_8_9_3_b10
            · exact ok_root_8_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
            · exact ok_root_8_9_3_b12
            · exact ok_root_8_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6137)
            · exact ok_root_8_9_3_b14
            · exact ok_root_8_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
            · exact ok_root_8_9_3_b16
            · exact ok_root_8_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_8_9_3_b18
            · exact ok_root_8_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_8_9_3_b20
            · exact ok_root_8_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
            · exact ok_root_8_9_3_b22
            · exact ok_root_8_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
            · exact ok_root_8_9_3_b24
            · exact ok_root_8_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6436)
            · exact ok_root_8_9_3_b26
            · exact ok_root_8_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6439)
            · exact ok_root_8_9_3_b28
            · exact ok_root_8_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6710)
            · exact ok_root_8_9_3_b30
            · exact ok_root_8_9_3_b31

theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix6722 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_4 ([0, 4041719105459789830] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_6 : run_root_8_9 T5_6 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix3154 = some suffix6724 := by
  have h12 : allH [] run_root_8_9 suffix6724 = some suffix6724 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_10.v).add v.v) T1_2 T2_1 T3_8 T4_10 v

theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix6724 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix6724 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_2.l suffix6726 = some suffix6735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_2.l ([0, 1161934908607766174, 1085434789419458558, 383268208921821182, 59177925051678590, 230837597205553150, 446408165537579006, 5886177647181102, 6219900817227254] ++ tail) = some tail from by
      intro tail
      rfl) suffix6735
  | decide +kernel

theorem ok_root_8_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_2.r suffix6735 = some suffix6936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_10.l T5_2.r ([0, 17, 17, 1990597472055291270, 0, 17, 17, 17, 17, 643, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1360093232522816758, 17, 1315056720995704374, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1819460309033733574, 17, 17, 17, 17, 17, 17, 17, 1170941271547260590, 271, 17, 17, 17, 17, 1297043944587181430, 0, 17, 17, 17, 17, 271, 271, 17, 17, 17, 17, 0, 1130409522505658350, 2715677967814552634, 17, 17, 1130664420149260286, 643, 1351085887330791358, 17, 365227825817952254, 2341878842554575866, 17, 17, 410509915056472062, 2580569180092173882, 779400851049304062, 1558251581984624342, 131952030984961846, 1945562896115281486, 671455991106125822, 1900526097814875710, 150326751321390998, 1864542014215933950, 716720505359413246, 1864497197716664030, 177629464115543230, 271, 5397531139432358, 905229815989915566, 204853152900447486, 271, 5546845660708854, 1742900413737746090, 0, 17, 17, 17, 643, 643, 643, 17, 271, 271, 17, 17, 271, 271, 17, 17, 2940858953852971414, 4021978227676289378, 17, 17, 643, 3986169264162740578, 2666139093278682266, 3422743695324437370, 271, 271, 2076167508321143438, 271, 271, 271, 271, 271, 1324065250746044150, 2197763922211949798, 1216418753974106510, 1796944083205728086, 490899019446558366, 17, 0, 5537534729674478, 271, 203115659972231166, 17, 5700021907283750, 271, 257308234446446590, 824164168741220350, 5, 271, 184854928218824702, 6174924972490174, 271, 5546185070419766, 239056290187730942, 177910643049888690, 271, 5973413298216422, 4948866478235606, 214079997126638570, 271, 6087564939025966, 271, 5, 271, 5, 271, 196188589501971282, 271, 6404086899252510, 271, 0, 271, 271, 17, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 364797877785173990, 1432152075594894334] ++ tail) = some tail from by
      intro tail
      rfl) suffix6936
  | decide +kernel

theorem ok_root_8_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_2.l suffix6936 = some suffix6937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_2.l ([788137221238587006] ++ tail) = some tail from by
      intro tail
      rfl) suffix6937
  | decide +kernel

theorem ok_root_8_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_2.r suffix6937 = some suffix6938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.l T4_10.r T5_2.r ([1711375084895718534] ++ tail) = some tail from by
      intro tail
      rfl) suffix6938
  | decide +kernel

theorem ok_root_8_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.l suffix6938 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.l ([0, 1234607297057062910, 519683227271184382, 590927630236229630, 105720712261533358] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_8_10_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l suffix6944 = some suffix6945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l ([2026625882560679686] ++ tail) = some tail from by
      intro tail
      rfl) suffix6945
  | decide +kernel

theorem ok_root_8_10_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r suffix6945 = some suffix6967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix6967
  | decide +kernel

theorem ok_root_8_10_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l suffix6967 = some suffix6968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l ([1909532644570418750] ++ tail) = some tail from by
      intro tail
      rfl) suffix6968
  | decide +kernel

theorem ok_root_8_10_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r suffix6968 = some suffix6969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6969
  | decide +kernel

theorem ok_root_8_10_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l suffix6969 = some suffix6970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l ([2117084422030397438] ++ tail) = some tail from by
      intro tail
      rfl) suffix6970
  | decide +kernel

theorem ok_root_8_10_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r suffix6970 = some suffix6976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r ([0, 11, 11, 643, 643, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix6976
  | decide +kernel

theorem ok_root_8_10_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l suffix6976 = some suffix6976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6976
  | decide +kernel

theorem ok_root_8_10_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r suffix6976 = some suffix6977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r ([2522022503188417958] ++ tail) = some tail from by
      intro tail
      rfl) suffix6977
  | decide +kernel

theorem ok_root_8_10_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l suffix6977 = some suffix6978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l ([1261091887313461246] ++ tail) = some tail from by
      intro tail
      rfl) suffix6978
  | decide +kernel

theorem ok_root_8_10_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r suffix6978 = some suffix7011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r ([0, 1918539423627038134, 17, 17, 17, 643, 11, 643, 643, 1432150084327788150, 1936553847948266846, 17, 17, 11, 11, 1531229443583127166, 17, 643, 643, 643, 643, 11, 11, 643, 643, 1094379803113189182, 1846481769501609382, 1351085458438106822, 1882510772603350446, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7011
  | decide +kernel

theorem ok_root_8_10_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l suffix7011 = some suffix7012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l ([1351085638340423446] ++ tail) = some tail from by
      intro tail
      rfl) suffix7012
  | decide +kernel

theorem ok_root_8_10_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r suffix7012 = some suffix7013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r ([2044640582132845894] ++ tail) = some tail from by
      intro tail
      rfl) suffix7013
  | decide +kernel

theorem ok_root_8_10_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l suffix7013 = some suffix7014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l ([1523074300703100838] ++ tail) = some tail from by
      intro tail
      rfl) suffix7014
  | decide +kernel

theorem ok_root_8_10_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r suffix7014 = some suffix7036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r ([0, 11, 11, 11, 11, 11, 11, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix7036
  | decide +kernel

theorem ok_root_8_10_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l suffix7036 = some suffix7036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7036
  | decide +kernel

theorem ok_root_8_10_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r suffix7036 = some suffix7037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r ([2107690667812458038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7037
  | decide +kernel

theorem ok_root_8_10_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l suffix7037 = some suffix7069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 77802162762702846, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7069
  | decide +kernel

theorem ok_root_8_10_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r suffix7069 = some suffix7102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.l T5_2.r.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 271, 643, 271, 643, 271, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7102
  | decide +kernel

theorem ok_root_8_10_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l suffix7102 = some suffix7103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.l ([1324196951581143038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7103
  | decide +kernel

theorem ok_root_8_10_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r suffix7103 = some suffix7132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_10.l.r T5_2.r.r ([0, 643, 643, 643, 643, 643, 643, 17, 17, 643, 643, 643, 643, 643, 643, 17, 17, 643, 643, 643, 643, 643, 643, 17, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7132
  | decide +kernel

theorem ok_root_8_10_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l suffix7132 = some suffix7143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7143
  | decide +kernel

theorem ok_root_8_10_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r suffix7143 = some suffix7172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.l T5_2.r.r ([0, 643, 643, 643, 643, 643, 11, 643, 643, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7172
  | decide +kernel

theorem ok_root_8_10_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l suffix7172 = some suffix7173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.l ([1459806008340877310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7173
  | decide +kernel

theorem ok_root_8_10_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r suffix7173 = some suffix7189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_10.l.r T5_2.r.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7189
  | decide +kernel

theorem ok_root_8_10_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l suffix7189 = some suffix7221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.l ([0, 104998969926369030, 643, 293486401821253630, 643, 643, 643, 643, 643, 168480373200551294, 271, 5655930091585374, 284250444311977982, 366805882463092006, 643, 643, 250249351203388446, 271, 6201699391585902, 643, 643, 643, 643, 643, 232322776403278714, 271, 6500646362430806, 271, 277464162550938538, 271, 6606001901845902, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7221
  | decide +kernel

theorem ok_root_8_10_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r suffix7221 = some suffix7254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.l T5_2.r.r ([0, 271, 271, 643, 271, 643, 11, 643, 643, 271, 271, 271, 271, 11, 11, 643, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 11, 271, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix7254
  | decide +kernel

theorem ok_root_8_10_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l suffix7254 = some suffix7255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.l ([572411657594142718] ++ tail) = some tail from by
      intro tail
      rfl) suffix7255
  | decide +kernel

theorem ok_root_8_10_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r suffix7255 = some suffix7288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_10.l.r T5_2.r.r ([0, 643, 643, 17, 17, 643, 643, 643, 643, 1188955957676633918, 1792438848708292102, 17, 17, 643, 643, 1351085621554409270, 643, 643, 271, 1549244485867646702, 17, 643, 643, 643, 643, 271, 271, 905229215445053422, 1639316521440161398, 643, 271, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7288
  | decide +kernel

theorem ok_root_8_10_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l suffix7288 = some suffix7306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.l ([0, 643, 643, 11, 11, 643, 11, 643, 643, 643, 643, 643, 643, 322614361971489746, 643, 643, 11, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7306
  | decide +kernel

theorem ok_root_8_10_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r suffix7306 = some suffix7339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.l.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.l T5_2.r.r ([0, 11, 11, 643, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 643, 643, 11, 11, 643, 11, 11, 11, 643, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix7339
  | decide +kernel

theorem ok_root_8_10_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l suffix7339 = some suffix7340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.l ([780069422121259006] ++ tail) = some tail from by
      intro tail
      rfl) suffix7340
  | decide +kernel

theorem ok_root_8_10_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r suffix7340 = some suffix7367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_10.l.r.v).add T5_2.r.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_10.l.r T5_2.r.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix7367
  | decide +kernel

theorem ok_root_8_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.r suffix6943 = some suffix7367 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_10.l T5_2.r suffix6944 = some suffix7367
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7037)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6945)
            · exact ok_root_8_10_2_b5_b0
            · exact ok_root_8_10_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6968)
            · exact ok_root_8_10_2_b5_b2
            · exact ok_root_8_10_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
            · exact ok_root_8_10_2_b5_b4
            · exact ok_root_8_10_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
            · exact ok_root_8_10_2_b5_b6
            · exact ok_root_8_10_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_8_10_2_b5_b8
            · exact ok_root_8_10_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_8_10_2_b5_b10
            · exact ok_root_8_10_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7014)
            · exact ok_root_8_10_2_b5_b12
            · exact ok_root_8_10_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7036)
            · exact ok_root_8_10_2_b5_b14
            · exact ok_root_8_10_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7189)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_8_10_2_b5_b16
            · exact ok_root_8_10_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7103)
            · exact ok_root_8_10_2_b5_b18
            · exact ok_root_8_10_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7143)
            · exact ok_root_8_10_2_b5_b20
            · exact ok_root_8_10_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_8_10_2_b5_b22
            · exact ok_root_8_10_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7221)
            · exact ok_root_8_10_2_b5_b24
            · exact ok_root_8_10_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
            · exact ok_root_8_10_2_b5_b26
            · exact ok_root_8_10_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_8_10_2_b5_b28
            · exact ok_root_8_10_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
            · exact ok_root_8_10_2_b5_b30
            · exact ok_root_8_10_2_b5_b31

theorem ok_root_8_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_2.l suffix7367 = some suffix7367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7367
  | decide +kernel

theorem ok_root_8_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_2.r suffix7367 = some suffix7374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_8.r T4_10.r T5_2.r ([0, 1333072304231665550, 2089677368130694598, 2134713304333340286, 662184961120120830, 1558252208668102214, 1585273600391163686] ++ tail) = some tail from by
      intro tail
      rfl) suffix7374
  | decide +kernel

theorem ok_root_8_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_2.l suffix7374 = some suffix7375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_2.l ([5582506707230126] ++ tail) = some tail from by
      intro tail
      rfl) suffix7375
  | decide +kernel

theorem ok_root_8_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_2.r suffix7375 = some suffix7424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_10.l T5_2.r ([0, 490897719057685910, 1486193927985826626, 310823158108127022, 1495200594874375230, 17, 779531960018828290, 77741273229818754, 1234371576405685886, 734093288120900806, 168164555397004334, 0, 271, 271, 121602146271993830, 271, 271, 271, 271, 271, 59945605211880574, 271, 5212088531885686, 238757378012946158, 271, 271, 5317426916597406, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 5257008818716254, 689056939810856382, 347948335044229394, 447352411040774586, 5036909507812654] ++ tail) = some tail from by
      intro tail
      rfl) suffix7424
  | decide +kernel

theorem ok_root_8_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_2.l suffix7424 = some suffix7424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7424
  | decide +kernel

theorem ok_root_8_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_2.r suffix7424 = some suffix7425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.l T4_10.r T5_2.r ([860194532529999094] ++ tail) = some tail from by
      intro tail
      rfl) suffix7425
  | decide +kernel

theorem ok_root_8_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_2.l suffix7425 = some suffix7426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_2.l ([664113826177359374] ++ tail) = some tail from by
      intro tail
      rfl) suffix7426
  | decide +kernel

theorem ok_root_8_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_2.r suffix7426 = some suffix7587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_10.l T5_2.r ([0, 987348255471254974, 1495199688963546606, 1504207974424956382, 1406803144992742598, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 599906746532978294, 11, 11, 11, 1504207351923126062, 1226131394967010242, 1605023101462059858, 276654905232456966, 0, 271, 271, 271, 271, 11, 11, 257210962555666430, 271, 271, 271, 50493980264881838, 271, 501834706702834710, 11, 266908654768881198, 271, 271, 271, 271, 271, 271, 11, 271, 271, 271, 271, 271, 271, 271, 11, 271, 271, 5493949334109998, 0, 572050207277010942, 1242999204803382982, 17, 17, 599186008213254142, 1224984651750584086, 824199181608071166, 1396121677991186134, 85968855603011582, 562955047226290110, 17, 122120634707156990, 581057234892484566, 851185638016970670, 271, 271, 374094279606296574, 1022322865944874838, 271, 271, 428225315814248446, 1022322737171328926, 271, 271, 5177024343072662, 346896743019872254, 5717648855432854, 271, 5212028385279950, 419050973821923326, 817517688467848382, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 249712292331846846, 11, 11, 11, 11, 11, 59866336942743550, 0, 643, 643, 833285425466101758, 643, 643, 11, 643, 248423665592860574, 590187416240791526, 815156677873168374, 11, 824242904551346174, 643, 271, 643, 643, 643, 11, 643, 643, 32844619347320494, 271, 14280611354583038, 464183598269837310, 231178924686122566, 11, 50414815460933630, 643, 322086545538341778, 573839524291934890, 5256154829250078, 1159729687932918450, 366023030901079614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7587
  | decide +kernel

theorem ok_root_8_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_2.l suffix7587 = some suffix7587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7587
  | decide +kernel

theorem ok_root_8_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_2.r suffix7587 = some suffix7590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_10.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_8.r T4_10.r T5_2.r ([0, 833172136484540174, 833224509483446270] ++ tail) = some tail from by
      intro tail
      rfl) suffix7590
  | decide +kernel

theorem ok_root_8_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_10.l T5_2.l suffix7590 = some suffix7591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_10.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_10.l T5_2.l ([6318824764612014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7591
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
