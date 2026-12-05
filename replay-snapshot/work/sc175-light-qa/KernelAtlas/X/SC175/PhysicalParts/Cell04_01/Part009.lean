import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_01.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_11.v) T1_4 T2_1 T3_4 T4_3 T5_11 suffix10540 = some suffix11305 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_1 T3_4 T4_3 T5_11 suffix10541 = some suffix11305
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
            · exact ok_root_4_3_11_b0
            · exact ok_root_4_3_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10544)
            · exact ok_root_4_3_11_b2
            · exact ok_root_4_3_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10545)
            · exact ok_root_4_3_11_b4
            · exact ok_root_4_3_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10546)
            · exact ok_root_4_3_11_b6
            · exact ok_root_4_3_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
            · exact ok_root_4_3_11_b8
            · exact ok_root_4_3_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
            · exact ok_root_4_3_11_b10
            · exact ok_root_4_3_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_4_3_11_b12
            · exact ok_root_4_3_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
            · exact ok_root_4_3_11_b14
            · exact ok_root_4_3_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10666)
            · exact ok_root_4_3_11_b16
            · exact ok_root_4_3_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10704)
            · exact ok_root_4_3_11_b18
            · exact ok_root_4_3_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_4_3_11_b20
            · exact ok_root_4_3_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
            · exact ok_root_4_3_11_b22
            · exact ok_root_4_3_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11008)
            · exact ok_root_4_3_11_b24
            · exact ok_root_4_3_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_4_3_11_b26
            · exact ok_root_4_3_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11218)
            · exact ok_root_4_3_11_b28
            · exact ok_root_4_3_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11304)
            · exact ok_root_4_3_11_b30
            · exact ok_root_4_3_11_b31

theorem ok_root_4_3 : run_root_4 T4_3 suffix4355 = some suffix11305 := by
  have h12 : allH [] run_root_4_3 suffix11305 = some suffix11305 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

theorem ok_root_4_4 : run_root_4 T4_4 suffix11305 = some suffix11317 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 1071853638048361226, 0, 6176243963107682, 1200745869787470218, 702390411175392338, 0, 1211349559287965474, 2390808876282120250, 2318025604838557970, 2129723242945947418, 2696921709237749810] ++ tail) = some tail from by
      intro tail
      rfl) suffix11317
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix11317 = some suffix11320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([657063757945899762, 8494605681158658, 8715563696007586] ++ tail) = some tail from by
      intro tail
      rfl) suffix11320
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix11320 = some suffix11323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([21, 8214169499543714, 323906912844237242] ++ tail) = some tail from by
      intro tail
      rfl) suffix11323
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix11323 = some suffix11323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11323
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix11323 = some suffix11323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11323
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix11323 = some suffix11323 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11323
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix11323 = some suffix11324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([2657131418935150626] ++ tail) = some tail from by
      intro tail
      rfl) suffix11324
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix11324 = some suffix11326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([2936354994198833474, 2485995177574394522] ++ tail) = some tail from by
      intro tail
      rfl) suffix11326
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2089 = some suffix11326 := by
  have h12 : allH [] run_root_4 suffix11326 = some suffix11326 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix11326 = some suffix11357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([9, 9, 0, 2724315975110141162, 3075006875237041690, 0, 1706861643726994402, 34431710716228070, 0, 1589769414833160942, 576459027147665918, 2192662503483732214, 2706125019086046242, 1454001496218365958, 2004099687073165726, 0, 2418431076127892906, 1598775309101548786, 3102467727896634906, 2661624485277197490, 3202055912246650546, 1486184751594281258, 0, 0, 1346573313465452830, 8267396337166706, 0, 8469843722922002, 1363683757510748266, 8425820518196818, 2657923988397721850] ++ tail) = some tail from by
      intro tail
      rfl) suffix11357
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix11357 = some suffix11359 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([9, 2416360708249536186] ++ tail) = some tail from by
      intro tail
      rfl) suffix11359
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix11359 = some suffix11366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 0, 2732281391980879878, 2120314832638877702, 2327185926975545350] ++ tail) = some tail from by
      intro tail
      rfl) suffix11366
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix11366 = some suffix11373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1, 2326921499537702918, 2588095196489547782, 1, 2588130260703191046, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11373
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix11373 = some suffix11399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([7154498759175254, 0, 887217653572840934, 0, 501064839107252134, 0, 0, 6433720712350942, 1, 0, 0, 4331084792690573430, 0, 3961427954355691526, 4609339893044019814, 0, 4142190960143626246, 4492852519691703302, 3371289773902875026, 0, 0, 9, 0, 0, 2999405061654269414, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix11399
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix11399 = some suffix11431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([890761955625671594, 1822588873297894162, 0, 2179750265951571326, 0, 2000661896345890814, 2911140691639094782, 7076223062646422, 0, 0, 1362228503466229758, 0, 3845542483230826502, 3426179394134598698, 0, 21, 0, 4151052225846321734, 4609760427229324378, 0, 0, 4609040224375679018, 4195359191867099802, 4051964561864313878, 0, 3969266173465487802, 3537386570239830674, 3326042697166391938, 0, 0, 3404729096870497462, 3127146034453760898] ++ tail) = some tail from by
      intro tail
      rfl) suffix11431
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix11431 = some suffix11447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1372194100127734370, 5, 52305965495663630, 1006655189031066710, 6855406665403050, 7338110075390042, 9, 1453405714509080266, 1822736338907715410, 3934729910216599962, 3466153238747408762, 21, 4186799547341794034, 3335443296261311154, 4456287384334961618, 1786516130525878770] ++ tail) = some tail from by
      intro tail
      rfl) suffix11447
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_1.v) T1_4 T2_1 L3 L4 L5 suffix0 = some suffix11447 := by
  have h12 : allH [] run_root suffix11447 = some suffix11447 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
