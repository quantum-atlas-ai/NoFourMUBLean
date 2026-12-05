import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_05.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_11_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.r T4_11.l T5_9.r suffix11197 = some suffix11198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.r T4_11.l T5_9.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11198
  | decide +kernel

theorem ok_root_10_11_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_9.l suffix11198 = some suffix11295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.l.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_9.l ([0, 4508452068534460998, 4608572965520753874, 4256153212687361450, 4608405290148472570, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 159, 159, 159, 159, 83, 83, 83, 83, 83, 83, 83, 83, 4607390909327753998, 4562152473864397906, 4609003861889161034, 4608863004011890674, 4608494174253077858, 21, 0, 159, 159, 83, 159, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 4608163904715122010, 159, 83, 83, 83, 83, 83, 83, 83, 83, 159, 159, 159, 159, 159, 159, 159, 159, 4481086544773109714, 4400084082241308130, 4255907304049420018, 4608836229525305594, 4608686584165910938, 4608326597673449266, 4608110990248273874] ++ tail) = some tail from by
      intro tail
      rfl) suffix11295
  | decide +kernel

theorem ok_root_10_11_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_9.r suffix11295 = some suffix11296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_9.r.v) T1_6.r T2_5.r T3_10.r T4_11.r T5_9.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11296
  | decide +kernel

theorem ok_root_10_11_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_11.v).add T5_9.v) T1_6 T2_5 T3_10 T4_11 T5_9 suffix10415 = some suffix11296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_5 T3_10 T4_11 T5_9 suffix10416 = some suffix11296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
            · exact ok_root_10_11_9_b0
            · exact ok_root_10_11_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10419)
            · exact ok_root_10_11_9_b2
            · exact ok_root_10_11_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
            · exact ok_root_10_11_9_b4
            · exact ok_root_10_11_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
            · exact ok_root_10_11_9_b6
            · exact ok_root_10_11_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_10_11_9_b8
            · exact ok_root_10_11_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_10_11_9_b10
            · exact ok_root_10_11_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
            · exact ok_root_10_11_9_b12
            · exact ok_root_10_11_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10423)
            · exact ok_root_10_11_9_b14
            · exact ok_root_10_11_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10760)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10552)
            · exact ok_root_10_11_9_b16
            · exact ok_root_10_11_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10590)
            · exact ok_root_10_11_9_b18
            · exact ok_root_10_11_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10710)
            · exact ok_root_10_11_9_b20
            · exact ok_root_10_11_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_10_11_9_b22
            · exact ok_root_10_11_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
            · exact ok_root_10_11_9_b24
            · exact ok_root_10_11_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
            · exact ok_root_10_11_9_b26
            · exact ok_root_10_11_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11197)
            · exact ok_root_10_11_9_b28
            · exact ok_root_10_11_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11295)
            · exact ok_root_10_11_9_b30
            · exact ok_root_10_11_9_b31

theorem ok_root_10_11_10 : run_root_10_11 T5_10 suffix11296 = some suffix11297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11297
  | decide +kernel

theorem ok_root_10_11_11 : run_root_10_11 T5_11 suffix11297 = some suffix11297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11297
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix4399 = some suffix11297 := by
  have h12 : allH [] run_root_10_11 suffix11297 = some suffix11297 := rfl
  have h11 := prepend (f := run_root_10_11) ok_root_10_11_11 h12
  have h10 := prepend (f := run_root_10_11) ok_root_10_11_10 h11
  have h9 := prepend (f := run_root_10_11) ok_root_10_11_9 h10
  have h8 := prepend (f := run_root_10_11) ok_root_10_11_8 h9
  have h7 := prepend (f := run_root_10_11) ok_root_10_11_7 h8
  have h6 := prepend (f := run_root_10_11) ok_root_10_11_6 h7
  have h5 := prepend (f := run_root_10_11) ok_root_10_11_5 h6
  have h4 := prepend (f := run_root_10_11) ok_root_10_11_4 h5
  have h3 := prepend (f := run_root_10_11) ok_root_10_11_3 h4
  have h2 := prepend (f := run_root_10_11) ok_root_10_11_2 h3
  have h1 := prepend (f := run_root_10_11) ok_root_10_11_1 h2
  have h0 := prepend (f := run_root_10_11) ok_root_10_11_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix2214 = some suffix11297 := by
  have h12 : allH [] run_root_10 suffix11297 = some suffix11297 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix11297 = some suffix11328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 0, 3800032069097455622, 4608639497262101674, 4043366924705366022, 3710011723665761458, 0, 4043323099194204166, 891347695818991762, 13, 13, 0, 4322395719250143498, 3538087687457622698, 0, 0, 0, 4610446549268149410, 4609972570140995790, 4006787505147385874, 3979317306140445074, 4375872393487324370, 4609443426399115010, 0, 4610068067632187042, 4609453316765991686, 3924966246995946130, 4608862686297516250, 4608501857157401162, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11328
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_5.v) T1_6 T2_5 L3 L4 L5 suffix0 = some suffix11328 := by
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
