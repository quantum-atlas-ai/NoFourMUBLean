import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_02.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_9_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.r T4_9.l T5_7.r suffix4949 = some suffix4949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.l.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.r T4_9.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4949
  | decide +kernel

theorem ok_root_8_9_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_7.l suffix4949 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.l.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_7.l ([0, 0, 0, 815, 815, 815, 815, 815, 815, 0, 815, 447, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 815, 2089738354533858870, 2660070486448272366, 0, 815, 815, 815, 815, 3959178848033044306] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_9_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_7.r suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_9.r.v).add T5_7.r.v) T1_11.r T2_2.r T3_8.r T4_9.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_9_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_9.v).add T5_7.v) T1_11 T2_2 T3_8 T4_9 T5_7 suffix4555 = some suffix4987 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_8 T4_9 T5_7 suffix4556 = some suffix4987
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4557)
            · exact ok_root_8_9_7_b0
            · exact ok_root_8_9_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
            · exact ok_root_8_9_7_b2
            · exact ok_root_8_9_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
            · exact ok_root_8_9_7_b4
            · exact ok_root_8_9_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_8_9_7_b6
            · exact ok_root_8_9_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_8_9_7_b8
            · exact ok_root_8_9_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
            · exact ok_root_8_9_7_b10
            · exact ok_root_8_9_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
            · exact ok_root_8_9_7_b12
            · exact ok_root_8_9_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
            · exact ok_root_8_9_7_b14
            · exact ok_root_8_9_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
            · exact ok_root_8_9_7_b16
            · exact ok_root_8_9_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4908)
            · exact ok_root_8_9_7_b18
            · exact ok_root_8_9_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_8_9_7_b20
            · exact ok_root_8_9_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_9_7_b22
            · exact ok_root_8_9_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_9_7_b24
            · exact ok_root_8_9_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_8_9_7_b26
            · exact ok_root_8_9_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_8_9_7_b28
            · exact ok_root_8_9_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
            · exact ok_root_8_9_7_b30
            · exact ok_root_8_9_7_b31

theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix212 = some suffix4987 := by
  have h12 : allH [] run_root_8_9 suffix4987 = some suffix4987 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_10.v).add v.v) T1_11 T2_2 T3_8 T4_10 v

theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_10_2 : run_root_8_10 T5_2 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_10_3 : run_root_8_10 T5_3 suffix4987 = some suffix4987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4987
  | decide +kernel

theorem ok_root_8_10_4 : run_root_8_10 T5_4 suffix4987 = some suffix4988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_4 ([4249297804310090678] ++ tail) = some tail from by
      intro tail
      rfl) suffix4988
  | decide +kernel

theorem ok_root_8_10_5 : run_root_8_10 T5_5 suffix4988 = some suffix4991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_5 ([0, 3092023359140008534, 3852497939801239622] ++ tail) = some tail from by
      intro tail
      rfl) suffix4991
  | decide +kernel

theorem ok_root_8_10_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_10.l T5_6.l suffix4992 = some suffix4995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_10.l T5_6.l ([0, 1299169744322778242, 2019077181884338766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4995
  | decide +kernel

theorem ok_root_8_10_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_10.l T5_6.r suffix4995 = some suffix4999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_10.l T5_6.r ([0, 1172523596272265170, 1892277102088496786, 1114539751837852046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4999
  | decide +kernel

theorem ok_root_8_10_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_10.r T5_6.l suffix4999 = some suffix4999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.l T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4999
  | decide +kernel

theorem ok_root_8_10_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_10.r T5_6.r suffix4999 = some suffix4999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.l T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4999
  | decide +kernel

theorem ok_root_8_10_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_10.l T5_6.l suffix4999 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_10.l T5_6.l ([0, 1615010584527377406, 1236260087186658882, 1768158861576902258, 1461606584193914938, 494349223870009734, 836529852164084906, 2245083438313017726, 2010105167328031754, 2272271581671593186, 2082549050464278282, 1731294744841033954, 1543137493963870214, 1957837369881563430, 1561309878692401742] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_8_10_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_10.l T5_6.r suffix5014 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_10.l T5_6.r ([0, 1114055966028634474, 1068487805397855234, 1006180681312648002, 969571341332897182, 295509142142703074, 204803830071953786, 106586656412317634, 24818174726503242, 1396133476232148598, 1238498477397514490, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 403, 1729742670174490622, 403, 403, 1720893731908128766, 403, 403, 1279725978646663022, 403, 19, 19, 403, 1068470212901019350, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 1460375577717382010, 1369613254447889894, 0, 403, 447, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 447, 403, 447, 447, 447, 403, 447, 403, 447, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 403, 447, 403, 690656027725348086, 19, 19, 403, 690700008190319966, 403, 447, 447, 815, 403, 19, 403, 815, 403, 403, 403, 403, 403, 19, 403, 403, 403, 403, 403, 815, 403, 403, 403, 403, 700296358405347410, 474421673975077770] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_8_10_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_10.r T5_6.l suffix5180 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.l T3_8.r T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_8_10_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_10.r T5_6.r suffix5180 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.l T3_8.r T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_8_10_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_10.l T5_6.l suffix5180 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_10.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_8_10_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_10.l T5_6.r suffix5180 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_10.l T5_6.r ([7260847292891430] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_10_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_10.r T5_6.l suffix5181 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.l T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_10_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_10.r T5_6.r suffix5181 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.l T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_10_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_10.l T5_6.l suffix5181 = some suffix5183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_10.l T5_6.l ([0, 1381811946714578950] ++ tail) = some tail from by
      intro tail
      rfl) suffix5183
  | decide +kernel

theorem ok_root_8_10_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_10.l T5_6.r suffix5183 = some suffix5233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_10.l T5_6.r ([0, 8127133928022790, 21, 8223710679635106, 7585941595318306, 701487662151196678, 5681352413181074, 0, 447, 447, 403, 403, 8303081825735938, 447, 403, 403, 403, 403, 403, 447, 9, 447, 0, 447, 447, 447, 447, 815, 815, 447, 447, 447, 447, 403, 447, 447, 447, 403, 403, 403, 815, 447, 447, 447, 447, 815, 815, 7181536588585010, 621099450862395398, 8249510373032830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5233
  | decide +kernel

theorem ok_root_8_10_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_10.r T5_6.l suffix5233 = some suffix5233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.l T2_2.r T3_8.r T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5233
  | decide +kernel

theorem ok_root_8_10_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_10.r T5_6.r suffix5233 = some suffix5233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.l T2_2.r T3_8.r T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5233
  | decide +kernel

theorem ok_root_8_10_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_10.l T5_6.l suffix5233 = some suffix5234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_10.l T5_6.l ([3171562412136357894] ++ tail) = some tail from by
      intro tail
      rfl) suffix5234
  | decide +kernel

theorem ok_root_8_10_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_10.l T5_6.r suffix5234 = some suffix5235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_10.l T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5235
  | decide +kernel

theorem ok_root_8_10_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_10.r T5_6.l suffix5235 = some suffix5235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.l T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5235
  | decide +kernel

theorem ok_root_8_10_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_10.r T5_6.r suffix5235 = some suffix5235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.l T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5235
  | decide +kernel

theorem ok_root_8_10_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_10.l T5_6.l suffix5235 = some suffix5249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_10.l T5_6.l ([0, 3019139100281983022, 3189014308198322622, 3055404846351192878, 3234471748137342266, 2343019000079849530, 2434312932349706246, 9, 2551573227974414574, 9, 3949664401968726430, 3779947189029007934, 4310013111895680034, 3424751864608571398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5249
  | decide +kernel

theorem ok_root_8_10_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_10.l T5_6.r suffix5249 = some suffix5400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_10.l T5_6.r ([0, 2891319033961416570, 17, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 2278829991926070154, 2269822310709095606, 0, 403, 403, 403, 403, 403, 403, 0, 403, 403, 403, 447, 403, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 1505552132219205330, 1288187822268365706, 17, 3616397315526133930, 17, 17, 3459422652712861702, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 403, 403, 403, 403, 403, 403, 403, 2765666412693173634, 2612095311771404730] ++ tail) = some tail from by
      intro tail
      rfl) suffix5400
  | decide +kernel

theorem ok_root_8_10_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_10.r T5_6.l suffix5400 = some suffix5400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.l T3_8.r T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5400
  | decide +kernel

theorem ok_root_8_10_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_10.r T5_6.r suffix5400 = some suffix5401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.l T3_8.r T4_10.r T5_6.r ([2287836242128447970] ++ tail) = some tail from by
      intro tail
      rfl) suffix5401
  | decide +kernel

theorem ok_root_8_10_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_10.l T5_6.l suffix5401 = some suffix5401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_10.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5401
  | decide +kernel

theorem ok_root_8_10_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_10.l T5_6.r suffix5401 = some suffix5401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_10.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5401
  | decide +kernel

theorem ok_root_8_10_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_10.r T5_6.l suffix5401 = some suffix5401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.l T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5401
  | decide +kernel

theorem ok_root_8_10_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_10.r T5_6.r suffix5401 = some suffix5401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.l T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5401
  | decide +kernel

theorem ok_root_8_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_10.l T5_6.l suffix5401 = some suffix5403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_10.l T5_6.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5403
  | decide +kernel

theorem ok_root_8_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_10.l T5_6.r suffix5403 = some suffix5455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_10.l T5_6.r ([0, 1858318252457787398, 617616095300764570, 0, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 0, 403, 403, 403, 815, 403, 403, 403, 403, 447, 447, 403, 447, 403, 815, 403, 403, 403, 403, 403, 403, 403, 403, 403, 9, 159635636512142882, 0, 815, 815, 2848801130704674822, 0, 403, 403, 403, 403, 403, 1892539667821675634] ++ tail) = some tail from by
      intro tail
      rfl) suffix5455
  | decide +kernel

theorem ok_root_8_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_10.r T5_6.l suffix5455 = some suffix5455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.l.v) T1_11.r T2_2.r T3_8.r T4_10.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5455
  | decide +kernel

theorem ok_root_8_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_10.r T5_6.r suffix5455 = some suffix5455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_6.r.v) T1_11.r T2_2.r T3_8.r T4_10.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5455
  | decide +kernel

theorem ok_root_8_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_8.v).add T4_10.v).add T5_6.v) T1_11 T2_2 T3_8 T4_10 T5_6 suffix4991 = some suffix5455 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_8 T4_10 T5_6 suffix4992 = some suffix5455
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4995)
            · exact ok_root_8_10_6_b0
            · exact ok_root_8_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
            · exact ok_root_8_10_6_b2
            · exact ok_root_8_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
            · exact ok_root_8_10_6_b4
            · exact ok_root_8_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_8_10_6_b6
            · exact ok_root_8_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_8_10_6_b8
            · exact ok_root_8_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
            · exact ok_root_8_10_6_b10
            · exact ok_root_8_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_8_10_6_b12
            · exact ok_root_8_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
            · exact ok_root_8_10_6_b14
            · exact ok_root_8_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5234)
            · exact ok_root_8_10_6_b16
            · exact ok_root_8_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
            · exact ok_root_8_10_6_b18
            · exact ok_root_8_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5249)
            · exact ok_root_8_10_6_b20
            · exact ok_root_8_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
            · exact ok_root_8_10_6_b22
            · exact ok_root_8_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
            · exact ok_root_8_10_6_b24
            · exact ok_root_8_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
            · exact ok_root_8_10_6_b26
            · exact ok_root_8_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5403)
            · exact ok_root_8_10_6_b28
            · exact ok_root_8_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
            · exact ok_root_8_10_6_b30
            · exact ok_root_8_10_6_b31

theorem ok_root_8_10_7 : run_root_8_10 T5_7 suffix5455 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_7 ([0, 0, 1005120750561390422, 51268025631231438, 1900527380625911550, 860785660580146230, 0, 815, 19, 1306791281641983998, 825412172414688950, 815, 815, 815, 815, 815, 815, 815, 1158067216140365798, 815, 815, 815, 815, 995550343324774398, 482826340111863286, 0, 21, 6522017513875666, 0, 815, 815, 815, 815, 815, 447, 815, 815, 815, 815, 815, 815, 815, 5932523874176470, 21, 0, 17, 17, 0, 815, 403, 815, 403, 815, 403, 815, 403, 403, 403, 815, 403, 1540239368509762934, 17, 0, 0, 815, 815, 815, 815, 815, 815, 815, 403, 815, 403, 815, 995303383171542726, 5391926590630818, 5622936597456302, 1252015934361564782] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_8_10_8 : run_root_8_10 T5_8 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_8_10_9 : run_root_8_10 T5_9 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_8_10_10 : run_root_8_10 T5_10 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_8_10_11 : run_root_8_10 T5_11 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix4987 = some suffix5534 := by
  have h12 : allH [] run_root_8_10 suffix5534 = some suffix5534 := rfl
  have h11 := prepend (f := run_root_8_10) ok_root_8_10_11 h12
  have h10 := prepend (f := run_root_8_10) ok_root_8_10_10 h11
  have h9 := prepend (f := run_root_8_10) ok_root_8_10_9 h10
  have h8 := prepend (f := run_root_8_10) ok_root_8_10_8 h9
  have h7 := prepend (f := run_root_8_10) ok_root_8_10_7 h8
  have h6 := prepend (f := run_root_8_10) ok_root_8_10_6 h7
  have h5 := prepend (f := run_root_8_10) ok_root_8_10_5 h6
  have h4 := prepend (f := run_root_8_10) ok_root_8_10_4 h5
  have h3 := prepend (f := run_root_8_10) ok_root_8_10_3 h4
  have h2 := prepend (f := run_root_8_10) ok_root_8_10_2 h3
  have h1 := prepend (f := run_root_8_10) ok_root_8_10_1 h2
  have h0 := prepend (f := run_root_8_10) ok_root_8_10_0 h1
  exact h0

theorem ok_root_8_11 : run_root_8 T4_11 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix168 = some suffix5534 := by
  have h12 : allH [] run_root_8 suffix5534 = some suffix5534 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add v.v) T1_11 T2_2 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix5534 = some suffix5534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5534
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix5534 = some suffix5535 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5535
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix5535 = some suffix5565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([5, 0, 5, 0, 3307905774079973634, 0, 3681256350379153410, 3771152601605740314, 5, 0, 5, 5, 3943124895352755834, 5, 5, 0, 3843685124176615090, 3996737392005354754, 4114305893619733690, 1, 3681326676131715090, 3780230135211366162, 3870838577403270810, 4059946064898167938, 3461186207717791882, 0, 3825450780693894802, 0, 3474495229733814278, 4446270412120158214] ++ tail) = some tail from by
      intro tail
      rfl) suffix5565
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix5565 = some suffix5576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0, 3110590742007912778, 0, 0, 3898528124287063490, 4033777117304524806, 3691274168482928426, 4186758398139699774, 0, 3308186854693158918] ++ tail) = some tail from by
      intro tail
      rfl) suffix5576
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix5576 = some suffix5577 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([3134503039022536514] ++ tail) = some tail from by
      intro tail
      rfl) suffix5577
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix5577 = some suffix5580 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([9, 2930794199994230474, 3030155785930149894] ++ tail) = some tail from by
      intro tail
      rfl) suffix5580
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix5580 = some suffix5584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([1976812827464366650, 2282959978114726298, 2868182720804983978, 2723681316384167578] ++ tail) = some tail from by
      intro tail
      rfl) suffix5584
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix5584 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([1238063292706208514, 2201099139673917930, 0, 3218961033686275690, 2975837021248649602, 2363567375220586402, 0, 2633094030840674954, 2048376972970506954, 2002975939423132626] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_9.v).add T4_9.v).add v.v) T1_11 T2_2 T3_9 T4_9 v

theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix5594 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix5594 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix5594 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_9_9_3 : run_root_9_9 T5_3 suffix5594 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix5594 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix5594 = some suffix5598 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_5 ([0, 4448874897502818310, 3520356633513301042, 4339588063421895654] ++ tail) = some tail from by
      intro tail
      rfl) suffix5598
  | decide +kernel

theorem ok_root_9_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.l T4_9.l T5_6.l suffix5599 = some suffix5716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_2.l T3_9.l T4_9.l T5_6.l ([0, 0, 323, 323, 323, 323, 323, 323, 0, 323, 323, 323, 323, 1063, 323, 0, 323, 19, 19, 19, 19, 323, 19, 323, 19, 323, 19, 19, 323, 19, 323, 19, 323, 19, 323, 19, 1063, 19, 323, 19, 323, 19, 323, 323, 323, 19, 0, 19, 19, 19, 19, 3228408038640701678, 2787012369318887430, 0, 323, 323, 323, 19, 323, 323, 19, 323, 323, 323, 323, 323, 323, 323, 19, 323, 323, 19, 323, 323, 323, 323, 323, 0, 323, 323, 3583018130272761330, 3709523541132468998, 0, 323, 323, 1063, 19, 323, 1063, 19, 323, 323, 323, 19, 323, 1063, 19, 1063, 1063, 403, 1063, 1063, 323, 1063, 323, 1063, 1063, 1063, 0, 1063, 1063, 1063, 1063, 3353756762178106294, 3399289824583614470, 3381024650974503478, 3119613562195641738] ++ tail) = some tail from by
      intro tail
      rfl) suffix5716
  | decide +kernel

theorem ok_root_9_9_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.l suffix5717 = some suffix5735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.l ([0, 19, 19, 323, 19, 323, 323, 323, 19, 323, 323, 323, 19, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix5735
  | decide +kernel

theorem ok_root_9_9_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.r suffix5735 = some suffix5736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.l T5_6.r.r ([3118647204709342042] ++ tail) = some tail from by
      intro tail
      rfl) suffix5736
  | decide +kernel

theorem ok_root_9_9_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.l suffix5736 = some suffix5769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix5769
  | decide +kernel

theorem ok_root_9_9_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.r suffix5769 = some suffix5799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.l T4_9.l.r T5_6.r.r ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix5799
  | decide +kernel

theorem ok_root_9_9_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.l suffix5799 = some suffix5800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.l ([3290477667068279450] ++ tail) = some tail from by
      intro tail
      rfl) suffix5800
  | decide +kernel

theorem ok_root_9_9_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.r suffix5800 = some suffix5801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.l T5_6.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5801
  | decide +kernel

theorem ok_root_9_9_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.l suffix5801 = some suffix5820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix5820
  | decide +kernel

theorem ok_root_9_9_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.r suffix5820 = some suffix5834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.l T3_9.l.r T4_9.l.r T5_6.r.r ([0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix5834
  | decide +kernel

theorem ok_root_9_9_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.l suffix5834 = some suffix5851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.l ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix5851
  | decide +kernel

theorem ok_root_9_9_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.r suffix5851 = some suffix5852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.l T5_6.r.r ([2903309248416971082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5852
  | decide +kernel

theorem ok_root_9_9_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.l suffix5852 = some suffix5885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.l ([0, 19, 19, 19, 19, 19, 19, 19, 19, 323, 323, 19, 19, 323, 323, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 323, 323, 19, 19, 323, 323, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix5885
  | decide +kernel

theorem ok_root_9_9_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.r suffix5885 = some suffix5918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_6.r.r.v) T1_11.l.l T2_2.l.r T3_9.l.l T4_9.l.r T5_6.r.r ([0, 19, 19, 19, 19, 19, 19, 19, 19, 323, 323, 19, 19, 323, 323, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 323, 323, 19, 19, 19, 323, 19, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix5918
  | decide +kernel

theorem ok_root_9_9_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.l.l T5_6.r.l suffix5918 = some suffix5919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_6.r.l.v) T1_11.l.l T2_2.l.r T3_9.l.r T4_9.l.l T5_6.r.l ([2840583898171406250] ++ tail) = some tail from by
      intro tail
      rfl) suffix5919
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
