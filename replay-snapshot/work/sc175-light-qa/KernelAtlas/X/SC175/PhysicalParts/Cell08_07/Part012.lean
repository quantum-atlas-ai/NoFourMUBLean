import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_07.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_11.l T5_4.l suffix12466 = some suffix12466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_11.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12466
  | decide +kernel

theorem ok_root_9_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_11.l T5_4.r suffix12466 = some suffix12466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_11.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12466
  | decide +kernel

theorem ok_root_9_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_11.r T5_4.l suffix12466 = some suffix12467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_9.r T4_11.r T5_4.l ([2291659435484902302] ++ tail) = some tail from by
      intro tail
      rfl) suffix12467
  | decide +kernel

theorem ok_root_9_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_11.r T5_4.r suffix12467 = some suffix12468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_9.r T4_11.r T5_4.r ([558257587435337466] ++ tail) = some tail from by
      intro tail
      rfl) suffix12468
  | decide +kernel

theorem ok_root_9_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_9.v).add T4_11.v).add T5_4.v) T1_8 T2_7 T3_9 T4_11 T5_4 suffix12111 = some suffix12468 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_9 T4_11 T5_4 suffix12112 = some suffix12468
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12137)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12112)
            · exact ok_root_9_11_4_b0
            · exact ok_root_9_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12114)
            · exact ok_root_9_11_4_b2
            · exact ok_root_9_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_9_11_4_b4
            · exact ok_root_9_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_9_11_4_b6
            · exact ok_root_9_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12120)
            · exact ok_root_9_11_4_b8
            · exact ok_root_9_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12122)
            · exact ok_root_9_11_4_b10
            · exact ok_root_9_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_11_4_b12
            · exact ok_root_9_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12136)
            · exact ok_root_9_11_4_b14
            · exact ok_root_9_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12138)
            · exact ok_root_9_11_4_b16
            · exact ok_root_9_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12140)
            · exact ok_root_9_11_4_b18
            · exact ok_root_9_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_9_11_4_b20
            · exact ok_root_9_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_9_11_4_b22
            · exact ok_root_9_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
            · exact ok_root_9_11_4_b24
            · exact ok_root_9_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12179)
            · exact ok_root_9_11_4_b26
            · exact ok_root_9_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
            · exact ok_root_9_11_4_b28
            · exact ok_root_9_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_9_11_4_b30
            · exact ok_root_9_11_4_b31

theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix12468 = some suffix12652 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_5 ([0, 0, 8864418007504634, 7976725592885826, 0, 21, 21, 21, 197646681208821666, 21, 21, 296312645617056162, 728464704388208714, 21, 21, 21, 21, 0, 8696743385196906, 270212921499297618, 21, 99075573772667466, 801636540716492850, 8432321335008526, 7593737028143914, 0, 21, 8152355395480322, 8424090572721010, 8169510236662778, 0, 8486160572598738, 21, 0, 743, 743, 279, 743, 743, 279, 743, 743, 743, 279, 743, 743, 279, 743, 687, 687, 279, 687, 743, 743, 279, 743, 743, 687, 279, 687, 743, 743, 279, 743, 8002642393566090, 8846079197223050, 8257951210003058, 21, 0, 743, 743, 279, 743, 743, 743, 279, 743, 743, 743, 279, 743, 743, 743, 279, 743, 743, 743, 279, 743, 743, 743, 279, 279, 743, 743, 279, 743, 743, 743, 279, 743, 7796397430934522, 21, 8538911000697146, 21, 8696443189930730, 8063751842000054, 0, 687, 687, 687, 687, 743, 743, 743, 743, 687, 687, 279, 687, 743, 743, 279, 743, 687, 687, 687, 687, 743, 687, 743, 687, 687, 687, 687, 687, 743, 687, 743, 687, 8089934490602854, 261204962647394586, 21, 8292561016212402, 7857481289788694, 0, 687, 687, 279, 687, 743, 743, 279, 743, 363, 743, 279, 687, 363, 743, 279, 743, 687, 687, 687, 687, 108083038636345898, 687, 743, 687, 363, 687, 363, 687, 363, 743, 363, 743, 7707982369705478, 8371373859244842, 8722788175948322, 8046125061712998, 7505964581800898, 7957837840599650] ++ tail) = some tail from by
      intro tail
      rfl) suffix12652
  | decide +kernel

theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix12652 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix12653 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix12653 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix12653 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix12653 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix12653 = some suffix12653 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12653
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix12109 = some suffix12653 := by
  have h12 : allH [] run_root_9_11 suffix12653 = some suffix12653 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix9625 = some suffix12653 := by
  have h12 : allH [] run_root_9 suffix12653 = some suffix12653 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix12653 = some suffix12706 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 1273322434139829490, 214537576393107818, 7012843084007786, 6977942489377346, 0, 0, 2713727205178167302, 0, 9, 0, 7030856327015010, 1875338194396912750, 3463274636719381838, 2947019301286494214, 9, 21, 3501251742943363078, 9, 4607426419462947970, 4375521344134058998, 3862329673992787154, 3952217905944335810, 3799228051829561090, 0, 0, 5, 0, 3503120360927140282, 3229077261802503162, 3228883989028674258, 3354378196370856482, 3400213395528629342, 3291705445252602594, 0, 0, 2903513257140558498, 3165007633522367050, 2336635341143809350, 2850643235552894246, 5, 2751115903155313458, 5, 3147563731324509310, 5, 2471229806126046246, 2759789854949645382, 5, 0, 0, 1905018722281819718, 1652817521760034094] ++ tail) = some tail from by
      intro tail
      rfl) suffix12706
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12706 = some suffix12726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7337345479575810, 1115046344094247506, 0, 0, 4607732551254851198, 7425134678124914, 872072107059567362, 0, 3307271236576353310, 4012713404263152886, 21, 4240738371783104538, 3398820748800825762, 0, 0, 0, 2976505526591978854, 0, 8705299646639262, 8793295037483754] ++ tail) = some tail from by
      intro tail
      rfl) suffix12726
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_7.v) T1_8 T2_7 L3 L4 L5 suffix0 = some suffix12726 := by
  have h12 : allH [] run_root suffix12726 = some suffix12726 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
