import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_04.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_1.l suffix11501 = some suffix11516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_1.l ([0, 8784610186684602, 486385124697843642, 17, 8661336655391258, 423335317906130402, 1107881547302012218, 594472532555600970, 1211464716110373798, 8424494559578466, 54040054634170586, 8556718810916914, 198155542687319858, 450356422109840946, 1026816453475026330] ++ tail) = some tail from by
      intro tail
      rfl) suffix11516
  | decide +kernel

theorem ok_root_9_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_1.r suffix11516 = some suffix11527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_1.r ([0, 17, 17, 1706657558487409970, 2120663268763501978, 1697852772124762982, 17, 765608044755650594, 17, 17, 1643448833912571322] ++ tail) = some tail from by
      intro tail
      rfl) suffix11527
  | decide +kernel

theorem ok_root_9_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_1.l suffix11527 = some suffix11624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_1.l ([0, 2849815400016216470, 2894772231385375454, 2903973133456039942, 2957980955751014702, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 2624609030602777690, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 2642843331236979302, 3299819353006399494, 3290935067159109894, 1, 3236962472034918406, 3137601840269476158, 3191776719495012950, 3047644565720227846, 3219049014299500550, 2534633794685076222, 2660637827177718710, 2633862520001773910, 2732792178197176934, 2111436167401628762, 2363488212868957426, 2147676070494151310, 2399648951182902150, 2930809824589914446, 2948780242525094494, 1, 3029968181086757078, 2669627434741179014, 9, 2750903334149349462, 2822837782758924758] ++ tail) = some tail from by
      intro tail
      rfl) suffix11624
  | decide +kernel

theorem ok_root_9_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_1.r suffix11624 = some suffix11625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_1.r ([2778180018736496886] ++ tail) = some tail from by
      intro tail
      rfl) suffix11625
  | decide +kernel

theorem ok_root_9_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_1.l suffix11625 = some suffix11640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_1.l ([0, 1, 3003052350935695366, 2471795201395335174, 2715173612556075014, 1, 1, 1, 1, 1, 2841001714523054294, 2229031134689234974, 2471873670887924174, 1, 2904043373552369670] ++ tail) = some tail from by
      intro tail
      rfl) suffix11640
  | decide +kernel

theorem ok_root_9_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_1.r suffix11640 = some suffix11641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_1.r ([2696869733174960134] ++ tail) = some tail from by
      intro tail
      rfl) suffix11641
  | decide +kernel

theorem ok_root_9_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_1.l suffix11641 = some suffix11809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_1.l ([0, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 2102209366937618154, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 1985643241543402594, 728577434383121010, 1462567008599341538, 7611385950811778, 1008301391582296170, 0, 275, 275, 275, 275, 275, 275, 275, 275, 9, 275, 275, 275, 275, 275, 9, 9, 9, 0, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 1, 275, 9, 275, 3672967623796170758, 3537991293036462510, 275, 275, 275, 275, 275, 275, 275, 275, 9, 275, 1, 1, 9, 9, 3029743881192431982, 9, 2804590666210476678, 9, 9, 0, 9, 275, 272691137227932202, 939, 9, 9, 674152063965338662, 1426199781042272962, 9, 9, 889257598356734390, 9, 9, 9, 9, 9, 9, 1418268853306738234, 1859269773051217570, 9, 9, 9, 9, 9, 9, 2146854740230469162, 1328144084184532578, 1850280165823268522, 1184380739561702506, 1814444882658297122, 21, 21, 729534932918265818, 9, 9, 2192632962688877030, 2453665758935180086, 9, 9, 1345868941827196266, 1805156629743969754] ++ tail) = some tail from by
      intro tail
      rfl) suffix11809
  | decide +kernel

theorem ok_root_9_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_1.r suffix11809 = some suffix11820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_1.r ([0, 9, 2354656935834789170, 2561699373240468922, 1697167073019074594, 9, 2930774743782490982, 9, 2165505751175226778, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix11820
  | decide +kernel

theorem ok_root_9_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_1.l suffix11820 = some suffix11869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_1.l ([0, 193156029774499846, 1932039858887688550, 1589539154804641798, 2021989306644455430, 8179055381746674, 720572478112966138, 81062956844868658, 855680899824903126, 0, 939, 275, 939, 939, 939, 939, 939, 939, 1, 939, 1, 1, 939, 2282933592611758430, 939, 939, 1, 1, 1, 2795851893419810822, 1, 1, 1193002805004877830, 940019219827167622, 1561964296826224646, 1949545453601497094, 1238485902283260590, 1787695963576918846, 1805939206215598358, 21, 720572039934461498, 792630028493399210, 2237757288732049414, 2489958438585917654, 1, 972773851465392646, 1616559410276803350, 1089868089340575750, 1598774018870608014] ++ tail) = some tail from by
      intro tail
      rfl) suffix11869
  | decide +kernel

theorem ok_root_9_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_1.r suffix11869 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_1.r ([0, 2336897623771865902, 2534844901059593242, 2355237477488853166, 2535056007124779606, 1400615240681612738, 1976750391421978138, 1436644423493526470, 1886968669634593782, 2958148082054766766, 2967049728000156238, 1, 2985301620870709278, 2354587099859248070, 2588791572020733042, 2292125940037173254, 2562279915665490262, 2165672876800418842, 2192905580663349838, 1319453544026957338, 1310543333296432242, 2633871316387832406, 2706157608735694878, 2769040877667377558, 2057718427750638582, 2022050270328095062, 2327943201125581526] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_9_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_4.v).add T5_1.v) T1_1 T2_4 T3_9 T4_4 T5_1 suffix7682 = some suffix11896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_9 T4_4 T5_1 suffix7683 = some suffix11896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11441)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_9_4_1_b0
            · exact ok_root_9_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8985)
            · exact ok_root_9_4_1_b2
            · exact ok_root_9_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9459)
            · exact ok_root_9_4_1_b4
            · exact ok_root_9_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
            · exact ok_root_9_4_1_b6
            · exact ok_root_9_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
            · exact ok_root_9_4_1_b8
            · exact ok_root_9_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10610)
            · exact ok_root_9_4_1_b10
            · exact ok_root_9_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11089)
            · exact ok_root_9_4_1_b12
            · exact ok_root_9_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
            · exact ok_root_9_4_1_b14
            · exact ok_root_9_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11467)
            · exact ok_root_9_4_1_b16
            · exact ok_root_9_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11483)
            · exact ok_root_9_4_1_b18
            · exact ok_root_9_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
            · exact ok_root_9_4_1_b20
            · exact ok_root_9_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11516)
            · exact ok_root_9_4_1_b22
            · exact ok_root_9_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11624)
            · exact ok_root_9_4_1_b24
            · exact ok_root_9_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
            · exact ok_root_9_4_1_b26
            · exact ok_root_9_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11809)
            · exact ok_root_9_4_1_b28
            · exact ok_root_9_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11869)
            · exact ok_root_9_4_1_b30
            · exact ok_root_9_4_1_b31

theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix11896 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_2 ([0, 2931311201840506058, 2841679013944844574, 2157220699046802450, 2940266371610591238, 2661624128297758806, 2661042447431434990, 1914025666518934594, 2904351357041688582, 2409421866299490518] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_9 : run_root_9_4 T5_9 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix11906 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix11906 = some suffix11907 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_4 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11907
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix5552 = some suffix11907 := by
  have h12 : allH [] run_root_9_4 suffix11907 = some suffix11907 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

theorem ok_root_9_5 : run_root_9 T4_5 suffix11907 = some suffix11990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 395797793566970798, 1795559110392520710, 0, 2309552780750839814, 2507868687313608710, 0, 1116890492373930798, 17, 1642968627319370086, 1940635979907182598, 818634343016699362, 594473966113993566, 17, 17, 1544731959458410678, 8733717312165394, 477379560383423690, 0, 17, 17, 17, 17, 2211079557554782214, 2409421873846181998, 1247494539114390358, 17, 17, 17, 1950055020622708966, 17, 17, 17, 1832725485762174982, 1, 1, 0, 1, 1669238966784799366, 1805036547958841350, 1, 1, 648175148397744286, 1211396154515918854, 1, 1, 0, 1, 1, 2093687776303554566, 2319297680462856198, 1, 1, 1, 1715868445698515078, 2076155656278335822, 1, 17, 1, 1, 1, 2030531287507066886, 2426900045877567494, 297235679273550486, 1202458062844412374, 1, 2660586420307410950, 1706000328939683846, 2057465105261731846, 1, 0, 2679277460979474438, 1995091416943673806, 17, 1, 2426944872391712774, 1, 2697308867878428678, 1832961285216584174, 2795905047348027398, 2327926781054599174, 1, 3229076688605823286] ++ tail) = some tail from by
      intro tail
      rfl) suffix11990
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix11990 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 2525532160805609478] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix11992 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix11992 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix11992 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix11992 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix11992 = some suffix11992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11992
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3039 = some suffix11992 := by
  have h12 : allH [] run_root_9 suffix11992 = some suffix11992 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix11992 = some suffix12157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 1159293380308507106, 214504251740256474, 0, 1911657863604869562, 908225402294589746, 6952008860658058, 0, 7401214674414146, 7656395107043642, 177615106909464714, 367003786344257706, 0, 13, 13, 7155618730789730, 1163780279086975178, 7296159925082434, 7523798455879610, 7708863534761554, 0, 7933284604451450, 1345400346985372010, 0, 7708802096376894, 8046975623670862, 8275621974903506, 7322486992637134, 7770513174985982, 7647958889581314, 8144251843398274, 21, 8152262846176170, 7924246003157618, 8337048899144202, 333264829588567946, 0, 1812042569182354494, 1262630515517693134, 5, 2216632791964064514, 2415269772628335218, 1200273823069379662, 322389168997014782, 1142140178098297770, 2019374750068906706, 1605079339827731074, 2001676864938056202, 1984339851205417082, 0, 961241441098357594, 1096674362339105634, 934633258952157498, 493905018887215330, 88457907230137390, 2009788506297923898, 2190090486906100034, 13, 1956413813931570722, 13, 7489347117857634, 8029582158470026, 7779806252788034, 8363935721138322, 7620911335218470, 7832008257403722, 1015346210267388130, 1524638850306021522, 1078845204688741922, 620388439795733414, 493043002583890990, 1114749947279842122, 13, 160497909769583242, 0, 5, 809899048558401538, 5, 5, 2191172003061306682, 1043821255964236346, 315249658144896962, 1143911019488630594, 8310842089298778, 2011299370082768986, 1453948302021219326, 2084389663589823754, 926310984644041146, 7762473591511330, 1097641494728153242, 7932412630837610, 8038068281641082, 8776365345122242, 143128483760215946, 1201526579826530242, 0, 21, 8494718494079546, 21, 8635695742314586, 7976840178907138, 737769987246413762, 8241198441325882, 135106094058185726, 313961881037445978, 8012066850658746, 21, 459143974013097794, 324256264737318154, 432343627193512994, 7743996651583642, 8311345166424186, 0, 5, 2021366575411500514, 1445652821688030386, 0, 0, 8004029051701202, 719190552995890158, 0, 8628114244462154, 0, 17, 17, 17, 17, 17, 8715762563659818, 494938560162054366, 1062848407113089150, 1255879298303549446, 1526296783639076870, 8065843616294650, 8892522436785658, 279222608058417950, 8214152831231834, 8925992900666842, 8601701311267438, 594473410526445926, 1017556928569737222, 7884802356701034, 8416803253343906, 8636791009207418, 0, 1238487461065155850, 17, 1688847827860206038, 1724736007067910150, 1116548366042404434, 17, 17, 1355580991822053886, 1427542120396144646, 342272157902124522, 17, 2535427370945352986, 1346425996297125894, 1526630777567993862, 1932041863726227814, 2661230027360403462, 99076574257513658, 981781508491629406, 8318246162516018, 585366803370489770] ++ tail) = some tail from by
      intro tail
      rfl) suffix12157
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12157 = some suffix12181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7348292598966674, 7832619064498546, 7532829786892490, 8056489554884642, 1026212760859449386, 2327453079558953162, 2076155827735730154, 8399313316865602, 297236384048952762, 17, 2058141592518604834, 17, 17, 8556204027340610, 17, 1097774406110525490, 5, 21, 8607739550218386, 13, 1399665114389690818, 2011534539522484962, 2470241994872613990, 2173189137461709846] ++ tail) = some tail from by
      intro tail
      rfl) suffix12181
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_4.v) T1_1 T2_4 L3 L4 L5 suffix0 = some suffix12181 := by
  have h12 : allH [] run_root suffix12181 = some suffix12181 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
