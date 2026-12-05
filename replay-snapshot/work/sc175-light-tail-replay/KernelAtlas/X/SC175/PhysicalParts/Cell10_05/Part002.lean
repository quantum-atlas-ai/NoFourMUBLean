import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_0_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_9.r suffix2615 = some suffix2678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_9.r ([0, 3787535963406943986, 17, 2630110744069313746, 17, 17, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 0, 639, 639, 639, 639, 639, 639, 639, 3828068317959222230, 3305649628322941170, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2678
  | decide +kernel

theorem ok_root_7_0_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_0.v).add T5_9.v) T1_10 T2_5 T3_7 T4_0 T5_9 suffix820 = some suffix2678 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_7 T4_0 T5_9 suffix821 = some suffix2678
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix825)
            · exact ok_root_7_0_9_b0
            · exact ok_root_7_0_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
            · exact ok_root_7_0_9_b2
            · exact ok_root_7_0_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_7_0_9_b4
            · exact ok_root_7_0_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
            · exact ok_root_7_0_9_b6
            · exact ok_root_7_0_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_7_0_9_b8
            · exact ok_root_7_0_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix969)
            · exact ok_root_7_0_9_b10
            · exact ok_root_7_0_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_7_0_9_b12
            · exact ok_root_7_0_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_7_0_9_b14
            · exact ok_root_7_0_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_7_0_9_b16
            · exact ok_root_7_0_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
            · exact ok_root_7_0_9_b18
            · exact ok_root_7_0_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_7_0_9_b20
            · exact ok_root_7_0_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_7_0_9_b22
            · exact ok_root_7_0_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
            · exact ok_root_7_0_9_b24
            · exact ok_root_7_0_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_7_0_9_b26
            · exact ok_root_7_0_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_7_0_9_b28
            · exact ok_root_7_0_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
            · exact ok_root_7_0_9_b30
            · exact ok_root_7_0_9_b31

theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix2678 = some suffix2684 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_10 ([0, 2738926020622021706, 3108955173112772154, 3932010614418829950, 3188555190130788998, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2684
  | decide +kernel

theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix2684 = some suffix2684 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2684
  | decide +kernel

theorem ok_root_7_0 : run_root_7 T4_0 suffix159 = some suffix2684 := by
  have h12 : allH [] run_root_7_0 suffix2684 = some suffix2684 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

theorem ok_root_7_1 : run_root_7 T4_1 suffix2684 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 0, 3982426715360669814, 3571363196601013190] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix2688 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix2688 = some suffix2688 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2688
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix2688 = some suffix2690 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2690
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix2690 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([0, 0, 4609102553951740430, 4608104669534143546, 4529365342344397774, 4015269422144374306, 0, 21, 4607876439790838558, 0, 4610148679009223866, 4232835457288234898, 21, 4610636072024498878, 0, 9, 4609806601025242194, 3190540219894482466, 9, 9, 4609339584572098466, 4608434702772570274, 4133237373307013682, 9, 4212627397878890502, 3491265250516357126, 4610654358959915398, 3164318280616883166, 21, 4607435987556229758, 4610024777885435314, 4609533063148758506, 4300945033690335250, 0, 4608354559869172346, 4276662102440094974, 21, 4609118874927401218, 4166523054696570886, 4087458160773267462, 0, 4608371680592486414, 0, 0, 3625405634509596442, 0, 3387216942860650970, 9, 3091135070139803562, 17, 4607329813746539230, 4336974070407410270, 4476584112537925354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix2743 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0, 0, 3863320445648725522, 0, 9, 9, 4295990584849377370, 9, 4609254530241436694, 4611198227045183678, 0, 4608726585157253210, 0, 0, 3545662508363902230, 4608432533732071850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix2759 = some suffix2760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([3201887815657986194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2760
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix2760 = some suffix2761 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([1832116231791675866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2761
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix2761 = some suffix2763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([17, 162125238487509546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2763
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix2763 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([8802306122475498, 21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

noncomputable def run_root_7_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_11.v).add v.v) T1_10 T2_5 T3_7 T4_11 v

theorem ok_root_7_11_0 : run_root_7_11 T5_0 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_1 : run_root_7_11 T5_1 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_2 : run_root_7_11 T5_2 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_3 : run_root_7_11 T5_3 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_4 : run_root_7_11 T5_4 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_5 : run_root_7_11 T5_5 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_6 : run_root_7_11 T5_6 suffix2767 = some suffix2767 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2767
  | decide +kernel

theorem ok_root_7_11_7 : run_root_7_11 T5_7 suffix2767 = some suffix2769 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_7 ([0, 63049893574550534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2769
  | decide +kernel

theorem ok_root_7_11_8 : run_root_7_11 T5_8 suffix2769 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_8 ([0, 21, 71740303336920250, 8786941343535702, 459050240657896022, 7304396491822850, 8513549562177146, 423038271320479330, 8729694431602334, 0, 1490690239758480038, 9, 1896014494001078638, 2102977564798427742, 828661163422462806, 1202345428456387526, 1319553956546773478, 1652617803924972206, 1571737311974003614, 9, 1986068774044451462, 2183980648000815990, 981783378912228434, 1346425251771331786, 1481683379881141030, 1805713609702728678, 1116891350687953518, 1391610824618308278, 1535726395197600022, 1760906277521887598, 21, 576459318002176910, 702560661878952374, 1008805324510409198, 1202459563168904054, 1481673840642003902, 1634805436617007670, 1859958900622623390, 396315212933231738, 756603045373596842, 900718817807774478, 196917709293329126, 7849191417022586, 7933119858829186, 0, 8760733058839358, 350849534751265718, 162093045011576330, 171136498377925754, 655172586918628694, 6336672252275522, 21, 21, 8003444979275074, 8310453486303018, 8223197211162130, 0, 823, 823, 823, 675537814329947330, 823, 823, 823, 875, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 6362300800576258, 8329295499440798, 21, 8328389328082706, 0, 999797769427440078, 21, 0, 981783061278151326, 1107884254806069462, 1364589313047097638, 26870329762640914, 8953272551109094, 288229113976517102, 765610133361849222, 1089869194603328446, 1211466822846804502, 1472675472125268582, 21, 90069940182144266, 189149733489038142, 7879737073608990, 909725484755751190, 8565634946265958, 747595726581273134, 1035825965059175030, 21, 8776371694179410, 0, 7585008516019850, 21, 7743071826884474, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_7_11_9 : run_root_7_11 T5_9 suffix2878 = some suffix3070 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_9 ([0, 1336521194625889810, 1316291336160122530, 2092303437197137442, 123404508393896010, 1513551685476153994, 1552799212028073778, 0, 9, 9, 1958554461927293894, 9, 9, 9, 9, 2003889362155172462, 9, 1017671180577600530, 1436374365304664822, 1787329457459360778, 9, 2102906800917382030, 9, 1193302520843719978, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 639, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 1949485183215424810, 0, 9, 9, 79906921657317762, 0, 1115810070894286170, 1271567283220917818, 9, 4942534349278966, 8213859319936658, 16913938163692954, 691824630779868978, 5592780125674386, 17537417024108410, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 1388281696640839326, 5574870187371822, 490898959216263062, 1793434203715206106, 0, 1499697404729536598, 1751749295544602926, 648103684948881894, 1026168378571616958, 1642013976348841138, 6530091433113610, 860802114249554418, 0, 1292531332219065062, 1625797988086968710, 1886821885245051494, 459154166435017818, 693473734886945374, 1116600787259085622, 1391610266297889798, 1733884129993667270, 1994872860001448878, 513408141610702154, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 1355335178607359154, 1211466530680533350, 5, 386797462863475638, 782973303403836482, 1328559803139281606, 1607782833747350318, 441051360763311290, 864275170141926730, 0, 1490021075222705266, 1724295873178498498, 1228864180568716826, 0, 7479369249085162, 268336097547778010, 5974937960610578, 5090716098649382, 7922833103272050, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 322695479752128794, 5965806960720958, 5072634412105406, 7276604413310906, 7056470050814058, 7425751422482602, 25299042917415314, 21, 5692484163534166, 0, 754073645805992306, 880569735282948762, 511282855934950066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3070
  | decide +kernel

theorem ok_root_7_11_10 : run_root_7_11 T5_10 suffix3070 = some suffix3071 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3071
  | decide +kernel

theorem ok_root_7_11_11 : run_root_7_11 T5_11 suffix3071 = some suffix3072 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_11 T5_11 ([2918339355224295834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3072
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix2767 = some suffix3072 := by
  have h12 : allH [] run_root_7_11 suffix3072 = some suffix3072 := rfl
  have h11 := prepend (f := run_root_7_11) ok_root_7_11_11 h12
  have h10 := prepend (f := run_root_7_11) ok_root_7_11_10 h11
  have h9 := prepend (f := run_root_7_11) ok_root_7_11_9 h10
  have h8 := prepend (f := run_root_7_11) ok_root_7_11_8 h9
  have h7 := prepend (f := run_root_7_11) ok_root_7_11_7 h8
  have h6 := prepend (f := run_root_7_11) ok_root_7_11_6 h7
  have h5 := prepend (f := run_root_7_11) ok_root_7_11_5 h6
  have h4 := prepend (f := run_root_7_11) ok_root_7_11_4 h5
  have h3 := prepend (f := run_root_7_11) ok_root_7_11_3 h4
  have h2 := prepend (f := run_root_7_11) ok_root_7_11_2 h3
  have h1 := prepend (f := run_root_7_11) ok_root_7_11_1 h2
  have h0 := prepend (f := run_root_7_11) ok_root_7_11_0 h1
  exact h0

theorem ok_root_7 : run_root T3_7 suffix159 = some suffix3072 := by
  have h12 : allH [] run_root_7 suffix3072 = some suffix3072 := rfl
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

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add v.v) T1_10 T2_5 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix3072 = some suffix3102 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([17, 0, 301749403341221494, 5425990065130542, 0, 0, 1756410695791570246, 2359893096648551394, 0, 1148424557328059902, 1666338368262196614, 1945561897346026750, 2188756131086175422, 21, 1067359377547349582, 1342079367074688406, 1747403204546391358, 0, 17, 17, 1576266066552868302, 17, 17, 0, 17, 1972583538051534022, 2179748991977745550, 2504008199110142762, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3102
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix3102 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix3103 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix3103 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix3103 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

noncomputable def run_root_8_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_8.v).add T4_5.v).add v.v) T1_10 T2_5 T3_8 T4_5 v

theorem ok_root_8_5_0 : run_root_8_5 T5_0 suffix3105 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_8_5_1 : run_root_8_5 T5_1 suffix3105 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_8_5_2 : run_root_8_5 T5_2 suffix3105 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_8_5_3 : run_root_8_5 T5_3 suffix3105 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_8_5_4 : run_root_8_5 T5_4 suffix3105 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_8_5_5 : run_root_8_5 T5_5 suffix3105 = some suffix3106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_5 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3106
  | decide +kernel

theorem ok_root_8_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_6.l suffix3107 = some suffix3108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_6.l ([4609455094345158702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3108
  | decide +kernel

theorem ok_root_8_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_6.r suffix3108 = some suffix3109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_5.l T5_6.r ([4608365095835427046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3109
  | decide +kernel

theorem ok_root_8_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.l suffix3109 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.l ([0, 4610113658256569378, 4611357762756015890, 4610166581195518870, 4611296345218176658, 4609822958142600938, 4610820746695440698, 4609911073942926994, 4610794530579552490, 4528441763905044486, 4610552672735117862, 4384423479040450566, 4610561623782179222, 21, 21, 4609462319335691022, 4610244569606223122] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_8_5_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.l suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.l ([4609762887434846998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_8_5_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.r suffix3128 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.r ([3145337725136503914] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_8_5_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.l suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.l ([4033561224001168738] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_8_5_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.r suffix3130 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.r ([3168184597291337330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_5_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.l suffix3131 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.l ([4609877439073300958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_8_5_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.r suffix3132 = some suffix3154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.r ([0, 890045553066313794, 763901092356384594, 3189384163046015502, 655, 2281771637376067986, 655, 3306495345929322766, 655, 655, 603, 603, 603, 603, 3134970742549299206, 655, 603, 655, 603, 655, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3154
  | decide +kernel

theorem ok_root_8_5_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.l suffix3154 = some suffix3155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.l ([3917448986471195482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3155
  | decide +kernel

theorem ok_root_8_5_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.r suffix3155 = some suffix3187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.r ([0, 9, 9, 9, 603, 385905805145168506, 9, 9, 3393919286569948630, 655, 9, 9, 3205247914537526498, 655, 9, 655, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3187
  | decide +kernel

theorem ok_root_8_5_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.l suffix3187 = some suffix3188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.l ([4609089514195162674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3188
  | decide +kernel

theorem ok_root_8_5_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.r suffix3188 = some suffix3189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.r ([4608241725655889526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3189
  | decide +kernel

theorem ok_root_8_5_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.l suffix3189 = some suffix3190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.l ([4609713443419207614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3190
  | decide +kernel

theorem ok_root_8_5_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.r suffix3190 = some suffix3191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.r ([4037110477600389302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3191
  | decide +kernel

theorem ok_root_8_5_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.l suffix3191 = some suffix3192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.l ([4609578161490400442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3192
  | decide +kernel

theorem ok_root_8_5_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.r suffix3192 = some suffix3193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.r ([4189944140949968158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3193
  | decide +kernel

theorem ok_root_8_5_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.l suffix3193 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.l ([4610474666372044418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_8_5_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.r suffix3194 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.r ([0, 3943213004926154534, 655, 9, 655, 655, 655, 2516858798330883478, 655, 4115583185406926518, 655, 9, 655, 655, 655, 3345793190174629662, 655, 603, 655, 603, 655, 603, 603, 603, 603, 4609221695575922450, 655, 3971863550640840366, 655, 655, 655, 4161058672656522934, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_8_5_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.l suffix3227 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.l ([3987482747213078534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_8_5_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.r suffix3228 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.l T5_6.r.r ([4368975419889971238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_8_5_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.l suffix3229 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.l ([4610544657433428006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_8_5_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.r suffix3230 = some suffix3250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.l T4_5.r.r T5_6.r.r ([0, 603, 603, 603, 603, 2965545360207564830, 9, 9, 603, 603, 603, 603, 603, 603, 4608249581052445298, 3074149531642417158, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3250
  | decide +kernel

theorem ok_root_8_5_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.l suffix3250 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.l ([4262493449365434374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_8_5_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.r suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.l T5_6.r.r ([3478155497979580586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_5_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.l suffix3252 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.l ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_8_5_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.r suffix3285 = some suffix3318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.l.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.l T3_8.l.r T4_5.r.r T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3318
  | decide +kernel

theorem ok_root_8_5_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.l suffix3318 = some suffix3326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.l ([0, 21, 21, 21, 603, 1335, 21, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3326
  | decide +kernel

theorem ok_root_8_5_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.r suffix3326 = some suffix3327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.l T5_6.r.r ([4607915639638922306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3327
  | decide +kernel

theorem ok_root_8_5_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.l suffix3327 = some suffix3349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.l ([0, 21, 21, 21, 4611101650089458322, 603, 603, 21, 603, 21, 21, 21, 21, 21, 21, 603, 603, 603, 603, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3349
  | decide +kernel

theorem ok_root_8_5_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.r suffix3349 = some suffix3382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.l T4_5.r.r T5_6.r.r ([0, 4608552857303184778, 2694414812472341382, 9, 9, 603, 4428053519168001242, 603, 3910732654054401658, 21, 4608108658904700722, 4608855613851031502, 9, 1335, 1335, 4609053697830483806, 4505005125360252890, 4608345904711185530, 4607757021301249078, 4608627009914164526, 2731190495580516830, 603, 603, 603, 603, 21, 4607945691064391166, 21, 4608174023987435234, 1335, 1335, 4608807218658670118, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix3382
  | decide +kernel

theorem ok_root_8_5_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.l suffix3382 = some suffix3403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.l ([0, 603, 603, 603, 603, 603, 603, 21, 21, 4608318922675811126, 21, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3403
  | decide +kernel

theorem ok_root_8_5_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.r suffix3403 = some suffix3436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.l T5_6.r.r ([0, 3958899947765309462, 3116498707204694078, 603, 603, 603, 655, 603, 603, 4490508880581984766, 3895620888898019702, 1335, 655, 4490640847747006942, 655, 603, 655, 603, 3089538463174246406, 603, 603, 603, 603, 603, 603, 21, 3625475211305984270, 603, 1335, 4076265770283786566, 3634579193353699550, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3436
  | decide +kernel

theorem ok_root_8_5_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.l suffix3436 = some suffix3468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.l ([0, 603, 603, 603, 603, 603, 603, 603, 603, 21, 603, 21, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3468
  | decide +kernel

theorem ok_root_8_5_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.r suffix3468 = some suffix3501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.l.r.v).add T3_8.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_10.l.r T2_5.l.r T3_8.l.r T4_5.r.r T5_6.r.r ([0, 603, 603, 603, 603, 603, 603, 603, 603, 603, 655, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix3501
  | decide +kernel

theorem ok_root_8_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.l.v).add T4_5.r.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.r suffix3126 = some suffix3501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_5.l T3_8.l T4_5.r T5_6.r suffix3127 = some suffix3501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_8_5_6_b3_b0
            · exact ok_root_8_5_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_8_5_6_b3_b2
            · exact ok_root_8_5_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_8_5_6_b3_b4
            · exact ok_root_8_5_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_8_5_6_b3_b6
            · exact ok_root_8_5_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
            · exact ok_root_8_5_6_b3_b8
            · exact ok_root_8_5_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
            · exact ok_root_8_5_6_b3_b10
            · exact ok_root_8_5_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_8_5_6_b3_b12
            · exact ok_root_8_5_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_8_5_6_b3_b14
            · exact ok_root_8_5_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_8_5_6_b3_b16
            · exact ok_root_8_5_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_8_5_6_b3_b18
            · exact ok_root_8_5_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3251)
            · exact ok_root_8_5_6_b3_b20
            · exact ok_root_8_5_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_8_5_6_b3_b22
            · exact ok_root_8_5_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_8_5_6_b3_b24
            · exact ok_root_8_5_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_8_5_6_b3_b26
            · exact ok_root_8_5_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
            · exact ok_root_8_5_6_b3_b28
            · exact ok_root_8_5_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3468)
            · exact ok_root_8_5_6_b3_b30
            · exact ok_root_8_5_6_b3_b31

theorem ok_root_8_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_6.l suffix3501 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_6.l ([4393704761271226374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_8_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_6.r suffix3502 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.l.v).add T5_6.r.v) T1_10.l T2_5.l T3_8.r T4_5.l T5_6.r ([4221891277413232646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_8_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_5.r T5_6.l suffix3503 = some suffix3510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_8.r.v).add T4_5.r.v).add T5_6.l.v) T1_10.l T2_5.l T3_8.r T4_5.r T5_6.l ([0, 4610254671293166350, 4611252511251297786, 4358443675940821114, 4267453154399043590, 4610610157214277894, 4610315101768529090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3510
  | decide +kernel

theorem ok_root_8_5_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.l suffix3511 = some suffix3512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.l ([4610079904367964326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3512
  | decide +kernel

theorem ok_root_8_5_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.r suffix3512 = some suffix3525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.l.l.v).add T3_8.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_10.l.l T2_5.l.l T3_8.r.l T4_5.r.l T5_6.r.r ([0, 2678212408963524458, 655, 983, 655, 603, 603, 3144320852076560390, 655, 603, 603, 603, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix3525
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
