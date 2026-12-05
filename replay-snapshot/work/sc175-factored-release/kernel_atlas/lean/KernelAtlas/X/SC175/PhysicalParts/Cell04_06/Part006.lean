import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_06.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_2.r T4_6.r T5_1.l suffix7565 = some suffix7565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_2.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7565
  | decide +kernel

theorem ok_root_2_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_2.r T4_6.r T5_1.r suffix7565 = some suffix7565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_2.r T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7565
  | decide +kernel

theorem ok_root_2_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.l T4_6.l T5_1.l suffix7565 = some suffix7569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.l T4_6.l T5_1.l ([0, 3036348505956565430, 3045558517860766670, 1352438884295589958] ++ tail) = some tail from by
      intro tail
      rfl) suffix7569
  | decide +kernel

theorem ok_root_2_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.l T4_6.l T5_1.r suffix7569 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.l T4_6.l T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_2_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.l T4_6.r T5_1.l suffix7570 = some suffix7571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.l T4_6.r T5_1.l ([1714089191381639174] ++ tail) = some tail from by
      intro tail
      rfl) suffix7571
  | decide +kernel

theorem ok_root_2_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.l T4_6.r T5_1.r suffix7571 = some suffix7571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7571
  | decide +kernel

theorem ok_root_2_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.r T4_6.l T5_1.l suffix7571 = some suffix7737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.r T4_6.l T5_1.l ([0, 3225033420066693734, 1861763010213721306, 2198538645490049030, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 3341678297914966838, 0, 351, 351, 63, 63, 351, 351, 63, 63, 3580571104887415598, 3778782256459490302, 3008447333250671022, 3044458671227273790, 3589455124480189278, 3787648683866235946, 3026426470003196454, 3062455378657485510, 351, 351, 63, 63, 351, 351, 63, 63, 4013224120053515150, 4292552764166894714, 63, 63, 3995095355154981806, 4283413597747139738, 3535579080489108054, 3724774253893313294, 2405062199608991750, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 3490297510643115098, 2666139465996476726, 4076956220635550222, 4050409748804146474, 3171988237113442310, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4157603087840780966, 0, 351, 351, 63, 63, 351, 351, 63, 63, 4409857151473554414, 5, 63, 63, 4373713996655481866, 4608112145954403642, 3986272856673936062, 63, 4608758203231393210, 351, 63, 63, 351, 351, 63, 63, 63, 5, 4400929056926659366, 4608336403334943858, 3360703989206188038, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4382537465798587278, 3698034882666242054] ++ tail) = some tail from by
      intro tail
      rfl) suffix7737
  | decide +kernel

theorem ok_root_2_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.r T4_6.l T5_1.r suffix7737 = some suffix7888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.r T4_6.l T5_1.r ([0, 2910947189171689682, 5, 0, 63, 63, 63, 63, 63, 63, 1173297651694197362, 0, 351, 5, 63, 2342760210151512650, 351, 351, 351, 351, 4076072608423425330, 3116498904981734190, 3233592881738904842, 4111943032818439522, 5, 3134513148713141198, 3260614264528500146, 351, 63, 351, 351, 351, 63, 351, 5, 4013207017493189630, 5, 4607866164595529234, 5, 4058075836459963442, 4211629163183871674, 2848248469682920410, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 13, 63, 63, 1504721243816002746, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 0, 51936527858699098, 78993309667888190, 13, 13, 5, 63, 1426132075429568510, 5, 63, 2739129745303148746, 63, 3634668111547864786, 5, 2459413996463399986, 2270988488986367978, 5, 0, 63, 63, 63, 63, 63, 0, 63, 351, 63, 351, 63, 5, 351, 5, 63, 63, 5, 5, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 0, 63, 63, 63, 5, 63, 63, 63, 3896979867182307066, 3887476801596822206, 3280427170765215650] ++ tail) = some tail from by
      intro tail
      rfl) suffix7888
  | decide +kernel

theorem ok_root_2_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.r T4_6.r T5_1.l suffix7888 = some suffix7924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.l T3_2.r T4_6.r T5_1.l ([0, 1469540471242027014, 546426491608625238, 1586225154939351046, 816286227298971942, 87200066610999422, 1, 1318322970603597830, 2514515682338127878, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 1497221706680430598, 2640361879203168262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7924
  | decide +kernel

theorem ok_root_2_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.r T4_6.r T5_1.r suffix7924 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.l T3_2.r T4_6.r T5_1.r ([0, 222739063636616346, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 286132504889608490, 13, 1416676750390845782, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 1305199464550000022, 529441234791551294, 2505263562555490310, 2244679374564357338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.l T4_6.l T5_1.l suffix7969 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.l T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.l T4_6.l T5_1.r suffix7969 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.l T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.l T4_6.r T5_1.l suffix7969 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.l T4_6.r T5_1.r suffix7969 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.r T4_6.l T5_1.l suffix7969 = some suffix7969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.r T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7969
  | decide +kernel

theorem ok_root_2_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.r T4_6.l T5_1.r suffix7969 = some suffix7970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.r T4_6.l T5_1.r ([3226217201765717690] ++ tail) = some tail from by
      intro tail
      rfl) suffix7970
  | decide +kernel

theorem ok_root_2_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.r T4_6.r T5_1.l suffix7970 = some suffix7970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.r T2_6.r T3_2.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7970
  | decide +kernel

theorem ok_root_2_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.r T4_6.r T5_1.r suffix7970 = some suffix7970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.r T2_6.r T3_2.r T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7970
  | decide +kernel

theorem ok_root_2_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_2.v).add T4_6.v).add T5_1.v) T1_4 T2_6 T3_2 T4_6 T5_1 suffix7528 = some suffix7970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_6 T3_2 T4_6 T5_1 suffix7529 = some suffix7970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_2_6_1_b0
            · exact ok_root_2_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_2_6_1_b2
            · exact ok_root_2_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
            · exact ok_root_2_6_1_b4
            · exact ok_root_2_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_6_1_b6
            · exact ok_root_2_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b8
            · exact ok_root_2_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b10
            · exact ok_root_2_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b12
            · exact ok_root_2_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_2_6_1_b14
            · exact ok_root_2_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
            · exact ok_root_2_6_1_b16
            · exact ok_root_2_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_2_6_1_b18
            · exact ok_root_2_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7737)
            · exact ok_root_2_6_1_b20
            · exact ok_root_2_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_2_6_1_b22
            · exact ok_root_2_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_2_6_1_b24
            · exact ok_root_2_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_2_6_1_b26
            · exact ok_root_2_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_2_6_1_b28
            · exact ok_root_2_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_2_6_1_b30
            · exact ok_root_2_6_1_b31

theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix7970 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_2 ([0, 1371077803079957950, 2641610922719713978, 1696278157726112290] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix7974 = some suffix7974 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7974
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix7523 = some suffix7974 := by
  have h12 : allH [] run_root_2_6 suffix7974 = some suffix7974 := rfl
  have h11 := prepend (f := run_root_2_6) ok_root_2_6_11 h12
  have h10 := prepend (f := run_root_2_6) ok_root_2_6_10 h11
  have h9 := prepend (f := run_root_2_6) ok_root_2_6_9 h10
  have h8 := prepend (f := run_root_2_6) ok_root_2_6_8 h9
  have h7 := prepend (f := run_root_2_6) ok_root_2_6_7 h8
  have h6 := prepend (f := run_root_2_6) ok_root_2_6_6 h7
  have h5 := prepend (f := run_root_2_6) ok_root_2_6_5 h6
  have h4 := prepend (f := run_root_2_6) ok_root_2_6_4 h5
  have h3 := prepend (f := run_root_2_6) ok_root_2_6_3 h4
  have h2 := prepend (f := run_root_2_6) ok_root_2_6_2 h3
  have h1 := prepend (f := run_root_2_6) ok_root_2_6_1 h2
  have h0 := prepend (f := run_root_2_6) ok_root_2_6_0 h1
  exact h0

theorem ok_root_2_7 : run_root_2 T4_7 suffix7974 = some suffix7976 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7976
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix7976 = some suffix7977 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([8908108926685326] ++ tail) = some tail from by
      intro tail
      rfl) suffix7977
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix7977 = some suffix7978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7978
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix7978 = some suffix7978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7978
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix7978 = some suffix7987 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([3842053532831536714, 0, 2794495787971275578, 9, 0, 3020002195920771618, 3592310968501778306, 3452611300310390210, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7987
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix7365 = some suffix7987 := by
  have h12 : allH [] run_root_2 suffix7987 = some suffix7987 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_6.v).add T3_3.v).add v.v) T1_4 T2_6 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix7987 = some suffix7990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 2812993739487059974] ++ tail) = some tail from by
      intro tail
      rfl) suffix7990
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix7990 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([3334461595316132306] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix7991 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix7991 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix7991 = some suffix7991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7991
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix7991 = some suffix8032 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 3350684688852150282, 0, 0, 17, 3143519793153624338, 17, 0, 2576066819317320530, 3359692892745931782, 3198469302944538102, 3323663811999677394, 3598568441381945342, 17, 3017419105370876990, 0, 3760512349976749770, 4165836402254600450, 17, 3904627477520075074, 4607566607916176930, 4608156031493617826, 4607777653414877442, 0, 3887554483751754570, 3501014616199142470, 4346165070124817558, 3788866691438484894, 4111960813328144714, 3996445193225116258, 4338331522089098034, 3870581923294223422, 0, 17, 3985692801924660574, 0, 2901417127602822854, 3463452286499233790, 3172577916814892010, 3878834078820081358, 2488382982079913038] ++ tail) = some tail from by
      intro tail
      rfl) suffix8032
  | decide +kernel

noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_3.v).add T4_6.v).add v.v) T1_4 T2_6 T3_3 T4_6 v

theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix8032 = some suffix8037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_0 ([0, 2513015896531265418, 3535332763410981470, 2892835522473713670, 3359692068231980458] ++ tail) = some tail from by
      intro tail
      rfl) suffix8037
  | decide +kernel

theorem ok_root_3_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.l T4_6.l T5_1.l suffix8038 = some suffix8050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.l T4_6.l T5_1.l ([0, 17, 878254702304659178, 2531030518802433530, 2404930051077228450, 1828469548105212946, 1306052592201934250, 2558052176238831642, 17, 1711376146155447954, 17, 2080671247421088962] ++ tail) = some tail from by
      intro tail
      rfl) suffix8050
  | decide +kernel

theorem ok_root_3_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.l T4_6.l T5_1.r suffix8050 = some suffix8088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.l T4_6.l T5_1.r ([0, 1540239720680729258, 1351765980675059014, 671801602225121570, 17, 2224786718195993314, 2027402681727344342, 0, 338851889342060034, 13, 437825528002778666, 87173676930381906, 581870347552396730, 186235276688877650, 68895396284847538, 13, 671810398662555122, 267247293280819386, 140891417612899802, 6416557839554554, 1279119050197082966, 13, 1423146182836642726, 1076896870890759618, 13, 852732836797418426, 2485995041082460922, 2387224364023930878, 1297414922151954810, 1158704932126321822, 2711175006134888450, 2738197161841343162, 1783434212840457826, 13, 17, 2846283105953761994, 2080671367138903850, 1864727737980029362] ++ tail) = some tail from by
      intro tail
      rfl) suffix8088
  | decide +kernel

theorem ok_root_3_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.l T4_6.r T5_1.l suffix8088 = some suffix8089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.l T4_6.r T5_1.l ([1085393896834545018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8089
  | decide +kernel

theorem ok_root_3_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.l T4_6.r T5_1.r suffix8089 = some suffix8094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.l T4_6.r T5_1.r ([0, 249118545973147490, 13, 519105824961984490, 375650342952331930] ++ tail) = some tail from by
      intro tail
      rfl) suffix8094
  | decide +kernel

theorem ok_root_3_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.r T4_6.l T5_1.l suffix8094 = some suffix8096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.r T4_6.l T5_1.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8096
  | decide +kernel

theorem ok_root_3_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.r T4_6.l T5_1.r suffix8096 = some suffix8101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.r T4_6.l T5_1.r ([0, 17, 2756431168467701758, 1630311824017271362, 1505231414212472238] ++ tail) = some tail from by
      intro tail
      rfl) suffix8101
  | decide +kernel

theorem ok_root_3_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.r T4_6.r T5_1.l suffix8101 = some suffix8101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.l T3_3.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8101
  | decide +kernel

theorem ok_root_3_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.r T4_6.r T5_1.r suffix8101 = some suffix8102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.l T3_3.r T4_6.r T5_1.r ([1981891695614823186] ++ tail) = some tail from by
      intro tail
      rfl) suffix8102
  | decide +kernel

theorem ok_root_3_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.l T4_6.l T5_1.l suffix8102 = some suffix8102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.l T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8102
  | decide +kernel

theorem ok_root_3_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.l T4_6.l T5_1.r suffix8102 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.l T4_6.l T5_1.r ([2594081501194217898] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.l T4_6.r T5_1.l suffix8103 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.l T4_6.r T5_1.r suffix8103 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.r T4_6.l T5_1.l suffix8103 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.r T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.r T4_6.l T5_1.r suffix8103 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.r T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.r T4_6.r T5_1.l suffix8103 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_4.l T2_6.r T3_3.r T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.r T4_6.r T5_1.r suffix8103 = some suffix8103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_6.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_4.l T2_6.r T3_3.r T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8103
  | decide +kernel

theorem ok_root_3_6_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.l suffix8104 = some suffix8105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.l ([3251606081652049058] ++ tail) = some tail from by
      intro tail
      rfl) suffix8105
  | decide +kernel

theorem ok_root_3_6_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.r suffix8105 = some suffix8138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.r ([0, 351, 351, 351, 351, 695, 351, 695, 351, 3571361535338627990, 3787534300280538194, 3026426384011625118, 3062455275469292350, 17, 3706469455339349162, 17, 3062455189477737390, 351, 351, 351, 351, 351, 351, 351, 351, 3976966590256440278, 4256260041407845562, 3535464705510097542, 3733640689889993534, 3949830634693100534, 4238113684323284186, 3535359135214035638, 3733508722724954990] ++ tail) = some tail from by
      intro tail
      rfl) suffix8138
  | decide +kernel

theorem ok_root_3_6_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.l suffix8138 = some suffix8139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.l ([2558052370364416470] ++ tail) = some tail from by
      intro tail
      rfl) suffix8139
  | decide +kernel

theorem ok_root_3_6_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.r suffix8139 = some suffix8172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.r ([0, 63, 63, 63, 63, 695, 695, 695, 695, 2404930077674054054, 2242800714309501470, 63, 63, 2449965979391353382, 2305850988758106782, 1819462469512450366, 1450167652062564750, 63, 63, 63, 63, 695, 351, 63, 63, 63, 63, 63, 63, 695, 2972383351658414646, 695, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix8172
  | decide +kernel

theorem ok_root_3_6_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.l suffix8172 = some suffix8173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.l ([3206569921926505874] ++ tail) = some tail from by
      intro tail
      rfl) suffix8173
  | decide +kernel

theorem ok_root_3_6_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.r suffix8173 = some suffix8198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.r ([0, 695, 695, 695, 695, 695, 695, 695, 17, 17, 695, 695, 695, 351, 695, 695, 695, 695, 17, 4219976114741806330, 695, 695, 17, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix8198
  | decide +kernel

theorem ok_root_3_6_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.l suffix8198 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.l ([2666138507758207830] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_3_6_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.r suffix8199 = some suffix8230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.r ([0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix8230
  | decide +kernel

theorem ok_root_3_6_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.l suffix8230 = some suffix8230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8230
  | decide +kernel

theorem ok_root_3_6_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.r suffix8230 = some suffix8231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.r ([3350685634079942018] ++ tail) = some tail from by
      intro tail
      rfl) suffix8231
  | decide +kernel

theorem ok_root_3_6_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.l suffix8231 = some suffix8231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8231
  | decide +kernel

theorem ok_root_3_6_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.r suffix8231 = some suffix8232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.r ([2729189439495578406] ++ tail) = some tail from by
      intro tail
      rfl) suffix8232
  | decide +kernel

theorem ok_root_3_6_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.l suffix8232 = some suffix8232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8232
  | decide +kernel

theorem ok_root_3_6_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.r suffix8232 = some suffix8233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.r ([3251606235884774994] ++ tail) = some tail from by
      intro tail
      rfl) suffix8233
  | decide +kernel

theorem ok_root_3_6_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.l suffix8233 = some suffix8233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8233
  | decide +kernel

theorem ok_root_3_6_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.r suffix8233 = some suffix8234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.l T2_6.l.r T3_3.l.r T4_6.l.r T5_1.l.r ([2774225143459988594] ++ tail) = some tail from by
      intro tail
      rfl) suffix8234
  | decide +kernel

theorem ok_root_3_6_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.l suffix8234 = some suffix8235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.l ([4220213566304019254] ++ tail) = some tail from by
      intro tail
      rfl) suffix8235
  | decide +kernel

theorem ok_root_3_6_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.r suffix8235 = some suffix8268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.l T5_1.l.r ([0, 351, 351, 351, 63, 351, 351, 351, 351, 4337570841837417514, 4607971382729913674, 3968144091775386342, 351, 4301427687019349058, 4607813035909322066, 3950015326876844814, 4256321571109528550, 351, 351, 351, 351, 4608415061206824402, 351, 351, 351, 4608138310945805466, 4608476874317133322, 4364785902108582734, 4608208834241590402, 4607997556328019098, 4608344907185657354, 4328642747290510190, 4608068071017100426] ++ tail) = some tail from by
      intro tail
      rfl) suffix8268
  | decide +kernel

theorem ok_root_3_6_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.l suffix8268 = some suffix8269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.l ([3553822168693530630] ++ tail) = some tail from by
      intro tail
      rfl) suffix8269
  | decide +kernel

theorem ok_root_3_6_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.r suffix8269 = some suffix8302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.l T4_6.l.r T5_1.l.r ([0, 63, 63, 63, 63, 351, 63, 63, 63, 63, 63, 63, 63, 695, 1387, 63, 63, 63, 63, 63, 63, 695, 63, 63, 63, 63, 63, 63, 63, 3959224793321513502, 4283571824342737622, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix8302
  | decide +kernel

theorem ok_root_3_6_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.l suffix8302 = some suffix8303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.l ([4201864804506985454] ++ tail) = some tail from by
      intro tail
      rfl) suffix8303
  | decide +kernel

theorem ok_root_3_6_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.r suffix8303 = some suffix8334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.l T5_1.l.r ([0, 695, 351, 695, 351, 695, 695, 695, 695, 4265293328294290522, 4607663476591809890, 695, 695, 4598524310188823922, 695, 695, 695, 4608705198754871162, 695, 351, 695, 695, 695, 695, 21, 4608226134185326098, 695, 4607927307784221850, 21, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix8334
  | decide +kernel

theorem ok_root_3_6_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.l suffix8334 = some suffix8335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.l ([3706469463963902070] ++ tail) = some tail from by
      intro tail
      rfl) suffix8335
  | decide +kernel

theorem ok_root_3_6_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.r suffix8335 = some suffix8368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.l T3_3.l.r T4_6.l.r T5_1.l.r ([0, 695, 351, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 351, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix8368
  | decide +kernel

theorem ok_root_3_6_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.l suffix8368 = some suffix8368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8368
  | decide +kernel

theorem ok_root_3_6_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.r suffix8368 = some suffix8369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.l T5_1.l.r ([4418064782436455450] ++ tail) = some tail from by
      intro tail
      rfl) suffix8369
  | decide +kernel

theorem ok_root_3_6_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.l suffix8369 = some suffix8370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.l ([3544542625579261958] ++ tail) = some tail from by
      intro tail
      rfl) suffix8370
  | decide +kernel

theorem ok_root_3_6_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.r suffix8370 = some suffix8371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_4.r.r T2_6.l.r T3_3.l.l T4_6.l.r T5_1.l.r ([3850585481051324542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8371
  | decide +kernel

theorem ok_root_3_6_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.l suffix8371 = some suffix8371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_4.r.r T2_6.l.r T3_3.l.r T4_6.l.l T5_1.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8371
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_06
