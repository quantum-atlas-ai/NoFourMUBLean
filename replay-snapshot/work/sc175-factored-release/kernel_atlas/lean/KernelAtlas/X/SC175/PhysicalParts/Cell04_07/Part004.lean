import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_7.v).add T5_4.v) T1_4 T2_7 T3_8 T4_7 T5_4 suffix380 = some suffix4594 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_7 T5_4 suffix381 = some suffix4594
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_8_7_4_b0
            · exact ok_root_8_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_8_7_4_b2
            · exact ok_root_8_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_8_7_4_b4
            · exact ok_root_8_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_8_7_4_b6
            · exact ok_root_8_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix761)
            · exact ok_root_8_7_4_b8
            · exact ok_root_8_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_8_7_4_b10
            · exact ok_root_8_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_8_7_4_b12
            · exact ok_root_8_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_8_7_4_b14
            · exact ok_root_8_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_7_4_b16
            · exact ok_root_8_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_8_7_4_b18
            · exact ok_root_8_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_8_7_4_b20
            · exact ok_root_8_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_8_7_4_b22
            · exact ok_root_8_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_8_7_4_b24
            · exact ok_root_8_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_8_7_4_b26
            · exact ok_root_8_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_8_7_4_b28
            · exact ok_root_8_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3697)
            · exact ok_root_8_7_4_b30
            · exact ok_root_8_7_4_b31

theorem ok_root_8_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_5.l suffix4595 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_5.l ([0, 4607442297124402698, 3879499242618795050, 3706985867767377110, 3163805133807568810, 3760512151078964042, 4607741176301013050] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_8_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_5.r suffix4602 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_8_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_5.l suffix4602 = some suffix4709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_5.l ([0, 4049383868141139010, 5, 4131551382224236886, 3564213174137778646, 4607724575301825126, 17, 3153360961188919682, 2855287521325416158, 1698364520457566954, 2414912149747923434, 0, 5, 443, 4257854920259440646, 2391636409652869650, 13, 443, 13, 5, 13, 443, 2319635290282306806, 2022569831022197702, 1805965778780945778, 13, 443, 1801884061358963746, 2821232494830741834, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 2569040191889078050, 2751705439081159582, 17, 17, 0, 17, 17, 4500882252144410630, 4167633999511171078, 17, 17, 17, 367, 17, 17, 2796740272002055250, 2549042365787647242, 2476985119038790550, 17, 367, 4140602469108917594, 2485991623129815786, 2265315357633338354, 367, 17, 367, 17, 367, 367, 367, 2693157940481805070, 3958669633415531242, 0, 443, 443, 443, 443, 443, 443, 443, 17, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 17, 17, 443, 443, 443, 443, 443, 443, 2049143687509003022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4709
  | decide +kernel

theorem ok_root_8_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_5.r suffix4709 = some suffix4710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_5.r ([3008410038192700422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4710
  | decide +kernel

theorem ok_root_8_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_5.l suffix4710 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_5.l ([0, 13, 3762643147241530746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_8_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_5.r suffix4713 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_8_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_5.l suffix4713 = some suffix4852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_5.l ([0, 3672931793951445446, 3708925663936212998, 3601182063152689230, 4527771504694669318, 4140471462378721286, 4608172510720667742, 4042139002796740710, 3888902789903306758, 4230876779506962438, 3038240905773487274, 13, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 1234764760533072398, 13, 3011491986876437214, 2777181661135029474, 0, 4168196052591943686, 3942963749441392646, 4258048228713201670, 3826186509425389574, 367, 4338665193957384198, 4608546783082520790, 4285166592216178694, 4095954229945860102, 4438016386654650374, 367, 13, 443, 3736026169882477166, 13, 3601340393199755462, 13, 367, 367, 367, 367, 367, 367, 367, 4267143063025238358, 3789136979684271882, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 367, 443, 443, 443, 443, 443, 443, 443, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 3555987737518351094, 3389169833603269994, 0, 443, 443, 443, 443, 3834991767731646470, 4042042778365886470, 443, 443, 3781150633368793094, 3682036497469583366, 443, 443, 443, 443, 443, 1319, 443, 443, 443, 443, 443, 443, 1319, 3727300445529145598, 443, 443, 0, 443, 443, 443, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix4852
  | decide +kernel

theorem ok_root_8_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_5.r suffix4852 = some suffix4854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_5.r ([0, 3707249751945742610] ++ tail) = some tail from by
      intro tail
      rfl) suffix4854
  | decide +kernel

theorem ok_root_8_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_5.l suffix4854 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_5.l ([0, 17, 4255907999120558362, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_8_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_5.r suffix4858 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_8_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_5.l suffix4858 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_5.l ([0, 4102785997721225122, 17, 4003707174590776890, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_8_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_5.r suffix4865 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_8_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_5.l suffix4865 = some suffix4866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_5.l ([4607661934070761514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4866
  | decide +kernel

theorem ok_root_8_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_5.r suffix4866 = some suffix4866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4866
  | decide +kernel

theorem ok_root_8_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_5.l suffix4866 = some suffix4949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_5.l ([0, 4607935776480240086, 4607839379811168350, 4455766996628234246, 4176500388590145542, 4607971321550069766, 0, 367, 367, 17, 367, 367, 4608511667580649758, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 4499101778415941810, 0, 17, 17, 443, 443, 4248531907747184646, 4608432755777855542, 443, 443, 17, 17, 17, 17, 17, 367, 367, 443, 443, 367, 367, 443, 443, 367, 367, 367, 17, 367, 367, 367, 17, 0, 443, 17, 443, 4608111553115767766, 443, 443, 17, 17, 4536998400635830550, 4419385978802169154, 4347742281096335366, 4608233989757682398, 4454066666142787066, 17, 4327966202461881554, 17, 4608102825356911326, 4607355527377893194, 4607936111487476078, 4571159973539947930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4949
  | decide +kernel

theorem ok_root_8_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_5.r suffix4949 = some suffix4952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_5.r ([0, 17, 4112521766777219026] ++ tail) = some tail from by
      intro tail
      rfl) suffix4952
  | decide +kernel

theorem ok_root_8_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_5.l suffix4952 = some suffix4991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_5.l ([0, 2316741942744948734, 2032056288336965630, 1987631157317565946, 3072155887692185598, 2751933381718949886, 2450738990652415998, 3397288628047847030, 3342832015879380830, 2577405969403486206, 1, 1, 926492751423819774, 1, 2289034871426805758, 1, 2245036244440686590, 0, 1, 1, 1, 13, 367, 1, 367, 367, 1, 367, 367, 367, 1, 1, 1, 1, 1, 1, 367, 1, 1659428589940432894] ++ tail) = some tail from by
      intro tail
      rfl) suffix4991
  | decide +kernel

theorem ok_root_8_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_5.r suffix4991 = some suffix4992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_5.r ([2397173588837355518] ++ tail) = some tail from by
      intro tail
      rfl) suffix4992
  | decide +kernel

theorem ok_root_8_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_5.l suffix4992 = some suffix5230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_5.l ([0, 1486910013220397054, 1262821730827620350, 1099715550017224150, 582866687862513662, 0, 13, 252197504580106690, 13, 13, 1937273524334468774, 1752406037651382182, 1535, 1346822727922614242, 13, 13, 1535, 1428507504437525966, 13, 8449954547412198, 13, 1627017803937968126, 593060408333496318, 1535, 88833566252453886, 13, 13, 1535, 8607473570918126, 1144815985408245758, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 5, 443, 443, 1535, 7795624278257262, 443, 443, 443, 443, 443, 443, 7635495537827790, 2238294917903380390, 1918609666450616318, 2108369728735206702, 1873839458347134974, 0, 367, 2202264889407442878, 1535, 1887013353222074098, 367, 2180248002712514082, 367, 1792529416291237554, 367, 367, 367, 2359891889516207518, 367, 367, 367, 367, 367, 1914751690786770942, 1535, 1594846832489635838, 367, 1833901839639920574, 367, 1446398920584650750, 367, 367, 367, 367, 367, 367, 367, 367, 1833128372036374526, 0, 443, 1576265421005159958, 443, 443, 443, 443, 443, 443, 1535, 17, 443, 443, 367, 443, 443, 443, 1535, 1198328046902059006, 443, 443, 443, 443, 443, 443, 367, 1670841416549834638, 1535, 1316409713908854190, 367, 367, 443, 443, 0, 1477186216632323746, 443, 443, 17, 17, 1882510204947574106, 443, 1193859683534094334, 241033912927965182, 1022845506612039678, 443, 1553747775063187450, 1158651726029115390, 1432211642878439422, 1382746865538052094, 443, 1067358882654085046, 484499799989702654, 1, 7338664806788982, 125068173969141758, 466906696004423678, 7922669537062382, 7680769004875582, 1861065801095237630, 1, 771913362453336062, 951951524825460734, 0, 1847861899562831870, 1, 1535, 1, 367, 710110061448044542, 367, 313899207521112062, 367, 367, 367, 1087261704247533566, 367, 367, 367, 367, 1, 1, 1, 1, 170016901296181246, 1, 7883336967679814, 1, 367, 1, 520283165530959870, 1, 367, 367, 367, 367, 1559486736359489534, 0, 1535, 142332528561057790, 1535, 7339171729878798, 1535, 1535, 443, 443, 1535, 772062888416776190, 1535, 402873734989557758, 367, 367, 1535, 443, 7505988779396870, 1, 7558953863556638, 1, 1535, 7698971008601942, 1535, 7707989995785830, 187140302763405310, 1, 70178885155155758, 151085237632208894, 367, 268433164049182718, 1535, 1535, 0, 1, 241692500515090430, 443, 1, 664011818994872318, 808451626113081342, 1, 466266358281605118, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5230
  | decide +kernel

theorem ok_root_8_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_5.r suffix5230 = some suffix5233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_5.r ([0, 1152927086922489794, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5233
  | decide +kernel

theorem ok_root_8_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_5.l suffix5233 = some suffix5242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_5.l ([0, 13, 3028934639962745074, 13, 13, 13, 2011604909284265206, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5242
  | decide +kernel

theorem ok_root_8_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_5.r suffix5242 = some suffix5242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5242
  | decide +kernel

theorem ok_root_8_7_5_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.l suffix5243 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.l ([2146941595858675730] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_8_7_5_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.r suffix5244 = some suffix5245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5245
  | decide +kernel

theorem ok_root_8_7_5_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.l suffix5245 = some suffix5266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.l ([0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5266
  | decide +kernel

theorem ok_root_8_7_5_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.r suffix5266 = some suffix5267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.r ([582468491676347646] ++ tail) = some tail from by
      intro tail
      rfl) suffix5267
  | decide +kernel

theorem ok_root_8_7_5_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.l suffix5267 = some suffix5268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5268
  | decide +kernel

theorem ok_root_8_7_5_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.r suffix5268 = some suffix5268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5268
  | decide +kernel

theorem ok_root_8_7_5_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.l suffix5268 = some suffix5269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.l ([2192201892471264698] ++ tail) = some tail from by
      intro tail
      rfl) suffix5269
  | decide +kernel

theorem ok_root_8_7_5_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.r suffix5269 = some suffix5270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.r ([1894880754432288754] ++ tail) = some tail from by
      intro tail
      rfl) suffix5270
  | decide +kernel

theorem ok_root_8_7_5_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.l suffix5270 = some suffix5303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.l ([0, 367, 13, 367, 1838330672955239510, 367, 13, 367, 13, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 1482999300839493110, 367, 13, 367, 13, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5303
  | decide +kernel

theorem ok_root_8_7_5_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.r suffix5303 = some suffix5313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.r ([0, 2335811306475514442, 13, 3100218994679028562, 3145993201342371882, 818753635403227134, 13, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5313
  | decide +kernel

theorem ok_root_8_7_5_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.l suffix5313 = some suffix5346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.l ([0, 443, 443, 443, 443, 443, 443, 443, 443, 367, 367, 443, 443, 367, 367, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 367, 367, 367, 443, 367, 367, 367, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5346
  | decide +kernel

theorem ok_root_8_7_5_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.r suffix5346 = some suffix5373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.r ([0, 443, 443, 443, 443, 443, 1666336895391464886, 443, 443, 443, 2767532837975865978, 443, 443, 443, 443, 443, 443, 443, 443, 443, 1229698691568111614, 443, 443, 443, 1471041803414150886, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5373
  | decide +kernel

theorem ok_root_8_7_5_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.l suffix5373 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.l ([2903282450868659666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_8_7_5_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.r suffix5374 = some suffix5375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.r ([2632934532153338042] ++ tail) = some tail from by
      intro tail
      rfl) suffix5375
  | decide +kernel

theorem ok_root_8_7_5_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.l suffix5375 = some suffix5408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.l ([0, 443, 443, 443, 443, 1319, 443, 443, 443, 367, 443, 443, 443, 1319, 1319, 443, 443, 443, 443, 443, 443, 1319, 1319, 443, 443, 367, 367, 443, 443, 1319, 1319, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5408
  | decide +kernel

theorem ok_root_8_7_5_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.r suffix5408 = some suffix5428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.r ([0, 443, 443, 443, 443, 443, 443, 13, 443, 443, 443, 443, 443, 443, 1840740854697237526, 443, 443, 13, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5428
  | decide +kernel

theorem ok_root_8_7_5_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.l suffix5428 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.l ([845968651455876190] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_8_7_5_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.r suffix5429 = some suffix5430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5430
  | decide +kernel

theorem ok_root_8_7_5_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.l suffix5430 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.l ([8625116568071270] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_8_7_5_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.r suffix5431 = some suffix5432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.r ([8255887330446902] ++ tail) = some tail from by
      intro tail
      rfl) suffix5432
  | decide +kernel

theorem ok_root_8_7_5_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.l suffix5432 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_8_7_5_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.r suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_8_7_5_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.l suffix5433 = some suffix5434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.l ([972271751111960930] ++ tail) = some tail from by
      intro tail
      rfl) suffix5434
  | decide +kernel

theorem ok_root_8_7_5_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.r suffix5434 = some suffix5434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5434
  | decide +kernel

theorem ok_root_8_7_5_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.l suffix5434 = some suffix5466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.l ([0, 367, 13, 367, 35506055308939262, 367, 13, 367, 13, 367, 367, 367, 367, 367, 367, 367, 367, 13, 13, 8361942856707678, 8142178237968326, 13, 13, 13, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5466
  | decide +kernel

theorem ok_root_8_7_5_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.r suffix5466 = some suffix5467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.r ([1079219924855685118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5467
  | decide +kernel

theorem ok_root_8_7_5_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.l suffix5467 = some suffix5500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.l ([0, 1535, 1535, 443, 443, 1535, 443, 443, 443, 367, 367, 367, 443, 367, 367, 367, 367, 1535, 8045841576775342, 1535, 1535, 8695897955454086, 8458554035580406, 1535, 443, 367, 367, 1535, 1535, 367, 367, 367, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5500
  | decide +kernel

theorem ok_root_8_7_5_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.r suffix5500 = some suffix5525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.r ([0, 35084671269335038, 443, 8686544543117118, 443, 1135919329736175614, 862802101494308862, 443, 443, 367, 764188364462374910, 443, 443, 1, 7883431507291838, 8282752668610350, 443, 367731709158793214, 1, 43578363462619134, 1, 215061668253450238, 467012730642546686, 443, 169863347700637694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5525
  | decide +kernel

theorem ok_root_8_7_5_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.l suffix5525 = some suffix5526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.l ([1957953139590072650] ++ tail) = some tail from by
      intro tail
      rfl) suffix5526
  | decide +kernel

theorem ok_root_8_7_5_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.r suffix5526 = some suffix5527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5527
  | decide +kernel

theorem ok_root_8_7_5_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.l suffix5527 = some suffix5559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.l ([0, 1319, 13, 443, 443, 1319, 13, 443, 443, 367, 367, 367, 443, 367, 1319, 443, 443, 13, 13, 9003469095201522, 443, 13, 1319, 13, 367, 367, 1319, 443, 1319, 1319, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix5559
  | decide +kernel

theorem ok_root_8_7_5_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.r suffix5559 = some suffix5575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.r ([0, 13, 443, 855107793299709334, 674770552090550270, 443, 443, 13, 443, 443, 443, 26542836875444222, 443, 443, 13, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix5575
  | decide +kernel

theorem ok_root_8_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.l suffix5242 = some suffix5575 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.l suffix5243 = some suffix5575
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_8_7_5_b22_b0
            · exact ok_root_8_7_5_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5266)
            · exact ok_root_8_7_5_b22_b2
            · exact ok_root_8_7_5_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
            · exact ok_root_8_7_5_b22_b4
            · exact ok_root_8_7_5_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5269)
            · exact ok_root_8_7_5_b22_b6
            · exact ok_root_8_7_5_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
            · exact ok_root_8_7_5_b22_b8
            · exact ok_root_8_7_5_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_8_7_5_b22_b10
            · exact ok_root_8_7_5_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5374)
            · exact ok_root_8_7_5_b22_b12
            · exact ok_root_8_7_5_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
            · exact ok_root_8_7_5_b22_b14
            · exact ok_root_8_7_5_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
            · exact ok_root_8_7_5_b22_b16
            · exact ok_root_8_7_5_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5431)
            · exact ok_root_8_7_5_b22_b18
            · exact ok_root_8_7_5_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
            · exact ok_root_8_7_5_b22_b20
            · exact ok_root_8_7_5_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
            · exact ok_root_8_7_5_b22_b22
            · exact ok_root_8_7_5_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5466)
            · exact ok_root_8_7_5_b22_b24
            · exact ok_root_8_7_5_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5500)
            · exact ok_root_8_7_5_b22_b26
            · exact ok_root_8_7_5_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5526)
            · exact ok_root_8_7_5_b22_b28
            · exact ok_root_8_7_5_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5559)
            · exact ok_root_8_7_5_b22_b30
            · exact ok_root_8_7_5_b22_b31

theorem ok_root_8_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.r suffix5575 = some suffix5580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.r ([0, 887328131544797066, 2029425794099817322, 691735229182681086, 530330097040482302] ++ tail) = some tail from by
      intro tail
      rfl) suffix5580
  | decide +kernel

theorem ok_root_8_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_5.l suffix5580 = some suffix5622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_5.l ([0, 3508311019149729422, 3296642196828913038, 3716117738163281238, 3679446031262186998, 3080996622750981806, 17, 3724483998790491050, 2801975910239051718, 2513587684829020158, 1, 2829669584934542998, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 1, 367, 1, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2271118390632390566, 3116498589665631862, 3225410852186234190, 3206869177482616422, 2747985817744973398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5622
  | decide +kernel

theorem ok_root_8_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_5.r suffix5622 = some suffix5623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_5.r ([3035520666851434494] ++ tail) = some tail from by
      intro tail
      rfl) suffix5623
  | decide +kernel

theorem ok_root_8_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_5.l suffix5623 = some suffix5871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_5.l ([0, 3098484173297945790, 17, 2936354976695602190, 17, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 3053447705734184774, 0, 367, 17, 17, 17, 367, 367, 367, 443, 367, 367, 367, 367, 367, 367, 367, 2369579357525797570, 17, 367, 367, 367, 367, 367, 367, 367, 17, 367, 367, 367, 367, 0, 17, 443, 17, 17, 367, 17, 1679848985620184558, 17, 367, 367, 17, 17, 3544340313798740698, 17, 3395721830418065954, 17, 2162272231178276862, 2045398341915451390, 1757001581328330750, 1766149141090848766, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2103872990719356926, 0, 367, 367, 1388528966497185094, 1158559736117628926, 367, 367, 367, 367, 367, 367, 367, 17, 367, 367, 367, 367, 367, 1, 609942723916746542, 681877010030219262, 367, 367, 367, 367, 367, 367, 1208174158729449254, 1244141177567367166, 367, 367, 367, 367, 0, 1, 1280266448485478398, 367, 1, 1131999101182857214, 1235634450563022846, 17, 17, 367, 17, 367, 17, 1, 1, 367, 1, 709170712020152318, 1, 1, 1, 367, 1, 367, 1, 2873304539854782006, 17, 2639117736388177454, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2621445695705456550, 0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 1828971618757685174, 367, 367, 367, 367, 367, 367, 2423138906197806470, 367, 367, 367, 367, 2387056646720806910] ++ tail) = some tail from by
      intro tail
      rfl) suffix5871
  | decide +kernel

theorem ok_root_8_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_5.r suffix5871 = some suffix5876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_5.r ([0, 17, 1, 1613540737780637694, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5876
  | decide +kernel

theorem ok_root_8_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_5.l suffix5876 = some suffix5893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_5.l ([0, 3942215601841519346, 4166999844923685410, 3234799720001969470, 3600759851570480818, 4490095017322363554, 3360351732646288526, 4365316850260318010, 3028530475476983150, 2767172300896738958, 2316725368871984806, 2849054537993439746, 3289045448798510158, 3261659156662197470, 2721460701284539774, 3546189466479647474, 2794010232622161054] ++ tail) = some tail from by
      intro tail
      rfl) suffix5893
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
