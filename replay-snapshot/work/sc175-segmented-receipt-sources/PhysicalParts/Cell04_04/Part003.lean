import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_04.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_2_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.r T4_2.l T5_3.r suffix3692 = some suffix3693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.r T4_2.l T5_3.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3693
  | decide +kernel

theorem ok_root_7_2_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_3.l suffix3693 = some suffix3785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_3.l ([0, 1524961062524931774, 412749410217500670, 1912402571655974390, 2596307599924481010, 0, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 0, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1885724021687004598, 971574047357804094, 1427478646210520386, 603224561831892674, 1760516036430694234, 837508027031730274, 0, 1491, 1031, 13, 2884291685127695582, 13, 1491, 13, 13, 1491, 1491, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1491, 1031, 13, 1031, 1491, 1031, 13, 1031, 1560857944735203326, 2749808219271531290, 2065612920440184478, 2489421876399539666, 1598334120282432994, 13, 1895562452759705546] ++ tail) = some tail from by
      intro tail
      rfl) suffix3785
  | decide +kernel

theorem ok_root_7_2_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_3.r suffix3785 = some suffix3787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_4.r T2_4.r T3_7.r T4_2.r T5_3.r ([0, 997795991023263190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3787
  | decide +kernel

theorem ok_root_7_2_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_7.v).add T4_2.v).add T5_3.v) T1_4 T2_4 T3_7 T4_2 T5_3 suffix3030 = some suffix3787 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_4 T3_7 T4_2 T5_3 suffix3031 = some suffix3787
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_7_2_3_b0
            · exact ok_root_7_2_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
            · exact ok_root_7_2_3_b2
            · exact ok_root_7_2_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_7_2_3_b4
            · exact ok_root_7_2_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_7_2_3_b6
            · exact ok_root_7_2_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
            · exact ok_root_7_2_3_b8
            · exact ok_root_7_2_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
            · exact ok_root_7_2_3_b10
            · exact ok_root_7_2_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
            · exact ok_root_7_2_3_b12
            · exact ok_root_7_2_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_7_2_3_b14
            · exact ok_root_7_2_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3124)
            · exact ok_root_7_2_3_b16
            · exact ok_root_7_2_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
            · exact ok_root_7_2_3_b18
            · exact ok_root_7_2_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
            · exact ok_root_7_2_3_b20
            · exact ok_root_7_2_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_7_2_3_b22
            · exact ok_root_7_2_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
            · exact ok_root_7_2_3_b24
            · exact ok_root_7_2_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3517)
            · exact ok_root_7_2_3_b26
            · exact ok_root_7_2_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3692)
            · exact ok_root_7_2_3_b28
            · exact ok_root_7_2_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_7_2_3_b30
            · exact ok_root_7_2_3_b31

theorem ok_root_7_2_4 : run_root_7_2 T5_4 suffix3787 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_5 : run_root_7_2 T5_5 suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_6 : run_root_7_2 T5_6 suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_7 : run_root_7_2 T5_7 suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_8 : run_root_7_2 T5_8 suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_9 : run_root_7_2 T5_9 suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_10 : run_root_7_2 T5_10 suffix3788 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_7_2_11 : run_root_7_2 T5_11 suffix3788 = some suffix3789 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_11 ([2444669633097863174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3789
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix1184 = some suffix3789 := by
  have h12 : allH [] run_root_7_2 suffix3789 = some suffix3789 := rfl
  have h11 := prepend (f := run_root_7_2) ok_root_7_2_11 h12
  have h10 := prepend (f := run_root_7_2) ok_root_7_2_10 h11
  have h9 := prepend (f := run_root_7_2) ok_root_7_2_9 h10
  have h8 := prepend (f := run_root_7_2) ok_root_7_2_8 h9
  have h7 := prepend (f := run_root_7_2) ok_root_7_2_7 h8
  have h6 := prepend (f := run_root_7_2) ok_root_7_2_6 h7
  have h5 := prepend (f := run_root_7_2) ok_root_7_2_5 h6
  have h4 := prepend (f := run_root_7_2) ok_root_7_2_4 h5
  have h3 := prepend (f := run_root_7_2) ok_root_7_2_3 h4
  have h2 := prepend (f := run_root_7_2) ok_root_7_2_2 h3
  have h1 := prepend (f := run_root_7_2) ok_root_7_2_1 h2
  have h0 := prepend (f := run_root_7_2) ok_root_7_2_0 h1
  exact h0

theorem ok_root_7_3 : run_root_7 T4_3 suffix3789 = some suffix3810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([2976040027189933330, 0, 0, 1687117045023412222, 2011447015906258942, 1669595219275607718, 2758753845380197638, 2587872146581711714, 0, 1, 2353350714699673406, 1633198305004011518, 962720061998014462, 2623725064923447294, 2299414640184008174, 2299879265460718934, 1903563671099940318, 2191434265999187102, 2126845958900420614, 2767807692183371782, 2930517493635485702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3810
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix3810 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([2047721666491207366, 926335152035782654, 7381797513645470] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix3813 = some suffix3816 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([449119720711638918, 7653814931156070, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3816
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix3816 = some suffix3819 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([575114956835462486, 7991635433602018, 7922336186198410] ++ tail) = some tail from by
      intro tail
      rfl) suffix3819
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix3819 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([7913204801214778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix3820 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([7913986108020442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix3821 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix3821 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix3821 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix333 = some suffix3821 := by
  have h12 : allH [] run_root_7 suffix3821 = some suffix3821 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix3821 = some suffix3860 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 486139397460545542, 8266114667422406, 0, 1192984660611691086, 0, 1949412132797027458, 0, 1017694776271770438, 8801688851399678, 1850025077855881226, 594330023262054434, 2579375121217873194, 1913356948517667582, 2354177547755120490, 0, 8063838853228234, 8502930857838930, 639050331453670110, 1481169714282104634, 1255429448169705478, 1742238457599619598, 2236960811227560154, 0, 0, 2173903986920353798, 7618561806298090, 0, 8017654471662410, 8062833215477842, 8195135371003834, 152247397563496634, 8274093949720114, 476367108465226994, 8362776275260190, 1079731819210821638, 647830492275200006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3860
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3860 = some suffix3886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 1026622809829521050, 0, 0, 6098856290358882, 637069293489336326, 52322050001334846, 0, 7751542525883522, 8563768321324274, 0, 0, 6670379048637890, 6986625996502826, 655628796463411206, 7488312620749374, 8379171209982678, 881832363367206918, 8634476359062850, 575990288636441850, 864616368605549874, 647908747091341318, 882184240839897094, 1741620072712269830, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3886
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_4.v).add T3_10.v).add v.v) T1_4 T2_4 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix3886 = some suffix3887 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3887
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix3887 = some suffix3995 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 2921543139219474282, 0, 1711374837160006922, 2856454667484692486, 4436728519873126766, 0, 0, 2252289744898659326, 2162718223415424466, 1767856375396858034, 2306436771261647122, 13, 0, 0, 896813652181446662, 419906706747683374, 2918646705327948286, 3117340555389920134, 2838056926828085566, 2919635333784814286, 1505445714748706822, 1856858452919513094, 1478802271674765318, 3324586629895225350, 3815930978852593670, 3225960453954289670, 3591190995324526598, 0, 42135977359045826, 3001464441824413106, 898303837637373958, 0, 1131, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1989407980046513546, 3833042754301064850, 0, 4166758175705343122, 4077490501129651858, 4149135254874711046, 4104749593505924618, 4554924838473565778, 13, 4608370655851463174, 4609161616483247210, 4599759332330430854, 0, 839, 1131, 1131, 1131, 839, 839, 1131, 1131, 1131, 1131, 1131, 627, 1131, 1131, 1131, 839, 839, 1131, 1131, 1131, 1131, 1131, 4608977439913255994, 1131, 4608906796173903186, 4447331027988522706, 4609179543768433930, 4546586141734749818, 4609073853532586606, 0, 13, 4204382938384123578, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1423, 1131, 1131, 1131, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3995
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix3995 = some suffix4201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 2444385879560029826, 1679073010694882634, 13, 3137663145411872626, 13, 0, 1104497049718886886, 3063996537586476506, 2641302068826423302, 4204102564147748870, 0, 0, 2054580039347790654, 1856882638878377242, 1442903544514454634, 800075037275240386, 151557795168326714, 7776072472172282, 0, 3653888717776225650, 3582367221161854754, 3483490339641730706, 1339860479768058482, 2542959296989955858, 2470919294710433834, 0, 906370461103468550, 150047039709770030, 6310075052200134, 2730423586101256326, 2712900914102493726, 2541668328966463494, 2425022574945108342, 1, 1479136454489903110, 1434346705870983174, 3136275515177172998, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 3010456269222969350, 3181988286686060550, 3582254336604028934, 0, 6467854505096314, 2749579522325619874, 13, 2299518841667462062, 844577292959748102, 151769947960242630, 763741215332413446, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1589440821696455786, 3592562305476190214, 3381143398543819922, 4186157795640336390, 3889122830920343558, 2128893753248055302, 1580416221099835430, 0, 4122491940649804670, 4141033477339751794, 4032727923027157750, 4141270972002149570, 4609258330874836466, 4222326968589281122, 9, 4285526897029150482, 4591130425204908302, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 4537395196011241622, 4609909525134078678, 4609443503851500746, 4609812501386540594, 4609654695983174786, 4609962129482175986, 4609320212881637886, 4609548988659769710, 4609548636052841722, 4609715847719441594, 0, 3799111748759816026, 3781246883949020914, 13, 13, 13, 0, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 1131, 13, 4394017908230952282, 4069837899448870706, 4303769993508525946, 4393956335348905786, 13, 4447568522827392082, 13, 4510777247402238926, 13, 13, 13, 0, 4024370947461088230, 4321678839450941114, 4610103108084429270, 4610076564640994714, 0, 3664294031285077618, 13, 4403192233437516962, 4466110686497986290, 4465890784424343002, 3407861531661549750, 3574266018834269626, 3475406729542067498] ++ tail) = some tail from by
      intro tail
      rfl) suffix4201
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix4201 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0, 0, 2957831422235747650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix4204 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3886 = some suffix4204 := by
  have h12 : allH [] run_root_10 suffix4204 = some suffix4204 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix4204 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1895193015407061362, 2472049592147445698, 0, 0, 3835070176921421738, 13, 0, 0, 0, 3263200985313994970, 3146380074020071562, 13, 3871547574856009498, 3511321176944650226, 3889905021202667154, 3511461914625697706, 3452783178066462522, 0, 0, 0, 3362913495821838162, 0, 0, 1318459583876500434, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_4.v) T1_4 T2_4 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_04
