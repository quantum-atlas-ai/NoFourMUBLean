import MUB6Joint.FirstArithmetic.Parts.Slab07_02.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_1_8_b12_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r suffix3664 = some suffix3678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r ([0, 5, 21, 5, 7145818565432198, 5, 5, 7418303613277802, 5, 214064840077996934, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3678
  | decide +kernel

theorem ok_root_10_1_8_b12_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l suffix3678 = some suffix3678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3678
  | decide +kernel

theorem ok_root_10_1_8_b12_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r suffix3678 = some suffix3683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r ([0, 709065078678220846, 1658884090893431174, 3018288931830386694, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3683
  | decide +kernel

theorem ok_root_10_1_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.r T4_1.l T5_8.l suffix3391 = some suffix3683 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.l T2_2.r T3_10.r T4_1.l T5_8.l suffix3392 = some suffix3683
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3476)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3471)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3450)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3406)
            · exact ok_root_10_1_8_b12_b0
            · exact ok_root_10_1_8_b12_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3437)
            · exact ok_root_10_1_8_b12_b2
            · exact ok_root_10_1_8_b12_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3469)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3451)
            · exact ok_root_10_1_8_b12_b4
            · exact ok_root_10_1_8_b12_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3470)
            · exact ok_root_10_1_8_b12_b6
            · exact ok_root_10_1_8_b12_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3474)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3473)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3472)
            · exact ok_root_10_1_8_b12_b8
            · exact ok_root_10_1_8_b12_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3473)
            · exact ok_root_10_1_8_b12_b10
            · exact ok_root_10_1_8_b12_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3475)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3474)
            · exact ok_root_10_1_8_b12_b12
            · exact ok_root_10_1_8_b12_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3475)
            · exact ok_root_10_1_8_b12_b14
            · exact ok_root_10_1_8_b12_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3636)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3571)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3540)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3507)
            · exact ok_root_10_1_8_b12_b16
            · exact ok_root_10_1_8_b12_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3541)
            · exact ok_root_10_1_8_b12_b18
            · exact ok_root_10_1_8_b12_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3572)
            · exact ok_root_10_1_8_b12_b20
            · exact ok_root_10_1_8_b12_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3606)
            · exact ok_root_10_1_8_b12_b22
            · exact ok_root_10_1_8_b12_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3663)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3661)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3637)
            · exact ok_root_10_1_8_b12_b24
            · exact ok_root_10_1_8_b12_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3662)
            · exact ok_root_10_1_8_b12_b26
            · exact ok_root_10_1_8_b12_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3678)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3664)
            · exact ok_root_10_1_8_b12_b28
            · exact ok_root_10_1_8_b12_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3678)
            · exact ok_root_10_1_8_b12_b30
            · exact ok_root_10_1_8_b12_b31

theorem ok_root_10_1_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.r T4_1.l T5_8.r suffix3683 = some suffix3873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.r T4_1.l T5_8.r ([0, 0, 9, 21, 9, 9, 6344993477511898, 9, 9, 7215230352140994, 7039360211299298, 6748634638666426, 9, 6248884533536842, 9, 21, 21, 6494681234106266, 6766535684795178, 0, 9, 9, 7764088871053162, 21, 97478569159071810, 7099451829488322, 6459333578041226, 411070499560293554, 21, 6818891396453938, 0, 465262996739767526, 258220627902193190, 1838337008747031282, 7147890650536826, 6898142030228998, 1827, 600774609407585854, 5765056844917138, 5949491338554210, 1013810155291830354, 1827, 6705452215348010, 6546066957019606, 6071996858821490, 1388117620289117798, 996528959238135582, 2657648474825145398, 2036433467512413558, 1823, 475034356131160062, 1827, 1487675172663975782, 1823, 122519538457550142, 1774522126965393826, 9, 1827, 6441294831758566, 1859, 537051983523441958, 6071241070357990, 0, 2379115116921219738, 1450939780511754074, 3562528638766336682, 3315612506325003210, 2568077004881587598, 13, 9, 2432275134030055666, 9, 9, 9, 0, 7957400197868758, 7557479006866822, 52917303421070902, 7327969606864654, 8502469649140910, 21, 143758953063992654, 13, 7470333575948778, 21, 7042436001285846, 6959903283317570, 21, 7948956007705034, 21, 269349732636094462, 196725452559503358, 1033712461610134694, 1024859263007567870, 297048465583017734, 8308329065312238, 13, 13, 1827, 7197294350683286, 1827, 6730483712732606, 8168754800929682, 21, 8229361453931522, 7636089651326278, 6958889922931990, 0, 1767882763926653770, 997512253346893422, 13, 13, 13, 13, 13, 42530359596840994, 6352432697166738, 2000865722350020122, 7930492514203922, 7381188069428066, 1182766656015226666, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1595716835816082026, 1032776443108371734, 3162446138480166922, 9, 1255035355526134394, 439584756668435934, 13, 13, 637004269104950486, 0, 5809526517335914, 21, 320001864087242186, 6618173787170762, 21, 5941081416410730, 6046299616946426, 21, 5189556896729178, 5514531352095362, 1103390137634506530, 9, 6327868458338466, 6345216074050146, 5145026877777738, 5487640755145306, 185615153946175154, 21, 788332244357162354, 6257963411457794, 21, 5347989349238066, 5593756084668458, 5878619790461762, 0, 608381112454693914, 9, 1540238532808328650, 9, 9, 968282466482520958, 0, 21, 6890410222528290, 21, 21, 7127766875588850, 21, 60294502375487174, 6529367125748306, 21, 7558079481723034, 21, 21, 6442337692517898, 21, 5, 6616864132623106, 5780046719408154, 6009204404783858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3873
  | decide +kernel

theorem ok_root_10_1_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.r T4_1.r T5_8.l suffix3873 = some suffix3878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.r T4_1.r T5_8.l ([0, 2542827355420152254, 4292656130778518206, 3172618819117151594, 2910751098648129814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3878
  | decide +kernel

theorem ok_root_10_1_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.r T4_1.r T5_8.r suffix3878 = some suffix3885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.r T4_1.r T5_8.r ([0, 1551727574654117402, 9, 2487869366032230458, 9, 1829416305841419650, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3885
  | decide +kernel

theorem ok_root_10_1_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.l T4_1.l T5_8.l suffix3885 = some suffix3930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.l T4_1.l T5_8.l ([0, 21, 4608994601339820938, 4607593861946500810, 17, 0, 21, 21, 4608977463917717770, 21, 21, 4607786817907304202, 21, 4608864114815862018, 1839, 21, 21, 21, 21, 21, 4608432814702716914, 21, 0, 4608102537102088882, 4608713220944821058, 4464351468027510190, 21, 4608304022838574094, 4607267651583809922, 4093778086787890138, 17, 4608005805647751690, 4607319221918064182, 4607979408837757138, 4607530499580943202, 21, 17, 4608049863195806306, 4607556904880045446, 21, 17, 21, 4607618477125871874, 21, 4607381836557208514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3930
  | decide +kernel

theorem ok_root_10_1_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.l T4_1.l T5_8.r suffix3930 = some suffix3931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.l T4_1.l T5_8.r ([3774501466413211262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3931
  | decide +kernel

theorem ok_root_10_1_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.l T4_1.r T5_8.l suffix3931 = some suffix3932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.l T4_1.r T5_8.l ([4463071756490254530] ++ tail) = some tail from by
      intro tail
      rfl) suffix3932
  | decide +kernel

theorem ok_root_10_1_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.l T4_1.r T5_8.r suffix3932 = some suffix3932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3932
  | decide +kernel

theorem ok_root_10_1_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.r T4_1.l T5_8.l suffix3932 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.r T4_1.l T5_8.l ([0, 4411759625924249954, 3754049363104140026, 21, 13, 13, 13, 0, 4609848112887121778, 4609654144093751690, 21, 21, 4511454543336785906, 4042763523458230714, 13, 13, 4609637654914090274, 1839, 4609294534837880074, 4609003886330734330, 4610573815195546994, 4367145841331996722, 4610015281290339642, 4600778868744873818, 21, 21, 21, 4294815568917244418, 21, 4609453022876558874, 4609179927930054730, 21, 21, 9, 4610058857868699858, 4609795525018641954, 4609575167916943370, 0, 4177106253141953354, 3807652754509311182, 13, 13, 13, 13, 13, 13, 1823, 3879164991123676590, 4608669205919418698, 4338180309524884426, 1839, 3227137002887015614, 4078088633756780946, 3663563954528652122, 4429167094685617034, 4068738387493792982, 21, 13, 1, 13, 13, 4608862762453994234, 4284330627711262142, 4608616583829064106, 4590289529508899846, 4096358118443690762, 3618756656304245958, 4339130286284483066, 3942646393828158338, 4608985821740705474, 3969245779371272554, 3979801089031448746, 0, 13, 13, 13, 13, 3227959436486519474, 2831400777340128326, 13, 13, 13, 13, 13, 13, 3574529899524033258, 3209509631908793414, 13, 13, 13, 13, 13, 13, 4608995467108690170, 4608458090199575718, 21, 4581159184281905818, 4609927036112062906, 3771940615347432410, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_10_1_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.r T4_1.l T5_8.r suffix4033 = some suffix4041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.r T4_1.l T5_8.r ([0, 2938070998762073614, 3397200666259540818, 2470549857876708438, 13, 3842630418412384118, 3109744345220181254, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4041
  | decide +kernel

theorem ok_root_10_1_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.r T4_1.r T5_8.l suffix4041 = some suffix4042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.l.v) T1_7.r T2_2.l T3_10.r T4_1.r T5_8.l ([3361163072703981890] ++ tail) = some tail from by
      intro tail
      rfl) suffix4042
  | decide +kernel

theorem ok_root_10_1_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.r T4_1.r T5_8.r suffix4042 = some suffix4043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.r.v) T1_7.r T2_2.l T3_10.r T4_1.r T5_8.r ([2910926255512316458] ++ tail) = some tail from by
      intro tail
      rfl) suffix4043
  | decide +kernel

theorem ok_root_10_1_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.r T3_10.l T4_1.l T5_8.l suffix4043 = some suffix4113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.r T3_10.l T4_1.l T5_8.l ([0, 17, 17, 0, 4607585658257900094, 17, 17, 4608354929120960974, 1839, 4608244591897485942, 4607743000450425938, 17, 17, 17, 3914568447911096326, 3886614731278844158, 17, 17, 21, 17, 4608297617035191174, 4607752036591715762, 21, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 1823, 3350684646312434394, 4517116648600864450, 3895619831765125474, 17, 17, 17, 17, 1839, 2467980244369827930, 17, 17, 17, 17, 17, 4427044879043348642, 3733490408212036442, 17, 17, 17, 17, 17, 17, 17, 17, 4607364759869424582, 3769519196218877786, 17, 3386715189703230150, 2377908470157780786, 17, 17, 17, 21, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4113
  | decide +kernel

theorem ok_root_10_1_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.r.v) T1_7.r T2_2.r T3_10.l T4_1.l T5_8.r suffix4113 = some suffix4121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.r.v) T1_7.r T2_2.r T3_10.l T4_1.l T5_8.r ([0, 2323864446366559146, 17, 1693361215559920106, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4121
  | decide +kernel

theorem ok_root_10_1_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.l.v) T1_7.r T2_2.r T3_10.l T4_1.r T5_8.l suffix4121 = some suffix4122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.l.v) T1_7.r T2_2.r T3_10.l T4_1.r T5_8.l ([3449763356186969994] ++ tail) = some tail from by
      intro tail
      rfl) suffix4122
  | decide +kernel

theorem ok_root_10_1_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.r T2_2.r T3_10.l T4_1.r T5_8.r suffix4122 = some suffix4122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.r T2_2.r T3_10.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4122
  | decide +kernel

theorem ok_root_10_1_8_b28_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l suffix4123 = some suffix4156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l ([0, 4609313195519496558, 1839, 4608961043361731118, 4608512099623822386, 4006780359155421950, 1839, 4609831323211149830, 4609505322870223922, 3717311280839143430, 3743581049238163462, 4140297364562079750, 4472706092668129286, 5, 3200126840496714102, 5, 4212750103724658694, 4609128400340153198, 4607663782069553450, 4608837855084364718, 4608450501118764442, 4231705219466302522, 4609857337383163410, 4609593863134458806, 4609276744748131778, 4365521780668485638, 4607779445786841342, 4608390173295988878, 4607778630719787622, 3736037560824738334, 3816811885479334646, 5, 4608802764703289870] ++ tail) = some tail from by
      intro tail
      rfl) suffix4156
  | decide +kernel

theorem ok_root_10_1_8_b28_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r suffix4156 = some suffix4189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r ([0, 1823, 1823, 1839, 1823, 1835, 1823, 1855, 1855, 1835, 1823, 1867, 1867, 1835, 1835, 1835, 1835, 1839, 1823, 4607979545748842490, 4607363356273519394, 1839, 1839, 1839, 1839, 1839, 1839, 4345980265821627722, 3598382547955730578, 1835, 1835, 1839, 1839] ++ tail) = some tail from by
      intro tail
      rfl) suffix4189
  | decide +kernel

theorem ok_root_10_1_8_b28_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l suffix4189 = some suffix4190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l ([4608243445217375182] ++ tail) = some tail from by
      intro tail
      rfl) suffix4190
  | decide +kernel

theorem ok_root_10_1_8_b28_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r suffix4190 = some suffix4223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r ([0, 4607944318771168866, 4607389804900526314, 4607997095371236882, 4607592217926461426, 4608713229083412122, 4293117924784253282, 13, 13, 4481088066108900206, 3796540802954471090, 17, 17, 4607962120967197358, 4300942848849299018, 4608014846211818326, 4607363545270085034, 17, 17, 21, 17, 4608642997652162458, 4545227144747223546, 13, 13, 17, 17, 17, 17, 4608014845800752378, 4607293064567236578, 4608023582024066298, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4223
  | decide +kernel

theorem ok_root_10_1_8_b28_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l suffix4223 = some suffix4224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l ([3871460340684207626] ++ tail) = some tail from by
      intro tail
      rfl) suffix4224
  | decide +kernel

theorem ok_root_10_1_8_b28_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r suffix4224 = some suffix4257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r ([0, 2940230436803295658, 1827, 1855, 1855, 2472383840869743122, 1940545669398506558, 13, 13, 1835, 1835, 1835, 1835, 5, 675536237967817522, 5, 1859278565950503346, 3565799776407472706, 2903370410020334774, 4006426863049926890, 3474720632806304522, 3048466361147808370, 2561690574212615230, 13, 13, 2786454075891914618, 1835, 4195402502687946154, 1847, 2390713238027704402, 1598606511414213718, 5, 2714439127598864962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4257
  | decide +kernel

theorem ok_root_10_1_8_b28_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l suffix4257 = some suffix4258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l ([4483263065910768754] ++ tail) = some tail from by
      intro tail
      rfl) suffix4258
  | decide +kernel

theorem ok_root_10_1_8_b28_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r suffix4258 = some suffix4290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 4366116999823094494, 1855, 4608871687314150174, 4338189105212950034, 5, 2876208075079186466, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4609038743724586258, 3031617816420678030, 4608757432509863170, 4590298325158971234, 5, 3398300176336546018, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4290
  | decide +kernel

theorem ok_root_10_1_8_b28_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l suffix4290 = some suffix4291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l ([3441373844370092286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4291
  | decide +kernel

theorem ok_root_10_1_8_b28_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r suffix4291 = some suffix4324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r ([0, 1991127594953732686, 1835, 3017419909210624382, 2368901245624010074, 1397835268462997910, 1835, 2721052871289155590, 1835, 1622245841872863910, 1050051195238458618, 17, 17, 5, 411239337010779298, 5, 1162386099209114222, 2630110907546522414, 1843, 17, 17, 2226013651158954638, 1835, 3643666035770388686, 1867, 17, 17, 17, 17, 1613621271750840934, 825152688142538058, 5, 1819462794810258318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4324
  | decide +kernel

theorem ok_root_10_1_8_b28_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l suffix4324 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l ([4310197990842044422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_10_1_8_b28_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r suffix4325 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r ([0, 17, 17, 3679914272088510470, 3089476348418233238, 4328221040061067270, 3787533818272768886, 17, 2314858350555427254, 17, 17, 4400023710140526870, 3571361113153750370, 17, 17, 17, 5, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_10_1_8_b28_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l suffix4343 = some suffix4344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4344
  | decide +kernel

theorem ok_root_10_1_8_b28_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r suffix4344 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r ([0, 5, 1835, 5, 1835, 5, 5, 5, 5, 1894311887420519562, 1835, 5, 1835, 575860161265006874, 5, 6636520106579242, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_10_1_8_b28_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l suffix4361 = some suffix4362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4362
  | decide +kernel

theorem ok_root_10_1_8_b28_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r suffix4362 = some suffix4376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r ([0, 5, 2703195140964479718, 4157030344178004230, 5, 5, 5, 3850979065620067394, 5, 4607372418065363918, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4376
  | decide +kernel

theorem ok_root_10_1_8_b28_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l suffix4376 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l ([4608121239040448322] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_10_1_8_b28_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r suffix4377 = some suffix4408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r ([0, 4608076538407872962, 4607345926872137214, 17, 17, 4609188405663074922, 4176481730201996830, 4608766254120200442, 4572349897169947602, 3697462330245438234, 1839, 17, 17, 3423019304910163210, 1839, 4608094216116872866, 3467777594499153154, 17, 17, 4608986473497258618, 4608563600407596598, 4608652162533312842, 17, 17, 17, 17, 17, 4608279474049190042, 4607196885610860166, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4408
  | decide +kernel

theorem ok_root_10_1_8_b28_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l suffix4408 = some suffix4409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l ([4607909481101117018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4409
  | decide +kernel

theorem ok_root_10_1_8_b28_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r suffix4409 = some suffix4410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r ([4273921387513268594] ++ tail) = some tail from by
      intro tail
      rfl) suffix4410
  | decide +kernel

theorem ok_root_10_1_8_b28_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l suffix4410 = some suffix4411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l ([4032966018844596250] ++ tail) = some tail from by
      intro tail
      rfl) suffix4411
  | decide +kernel

theorem ok_root_10_1_8_b28_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r suffix4411 = some suffix4433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r ([0, 4114944261645699778, 3443538482362977510, 4393507732455041394, 3852820691248360274, 3029827440821595222, 13, 13, 3362518986829101138, 1847, 4609346751990085394, 3130266242896625594, 9, 2489756364989185126, 3799789353832069106, 3317587226022374066, 4230920749656877986, 9, 3942875424793292350, 4609083238708746226, 4608598698428566394, 3844244499432581922] ++ tail) = some tail from by
      intro tail
      rfl) suffix4433
  | decide +kernel

theorem ok_root_10_1_8_b28_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l suffix4433 = some suffix4434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l ([4608854248652191450] ++ tail) = some tail from by
      intro tail
      rfl) suffix4434
  | decide +kernel

theorem ok_root_10_1_8_b28_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r suffix4434 = some suffix4435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r ([4265445414133406726] ++ tail) = some tail from by
      intro tail
      rfl) suffix4435
  | decide +kernel

theorem ok_root_10_1_8_b28_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l suffix4435 = some suffix4436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l ([4066758388174484650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4436
  | decide +kernel

theorem ok_root_10_1_8_b28_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r suffix4436 = some suffix4461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r ([0, 17, 17, 17, 17, 3162159823554868102, 1847, 4246901794375611102, 17, 17, 17, 17, 2117676984060916494, 1342609248251606554, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4461
  | decide +kernel

theorem ok_root_10_1_8_b28_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l suffix4461 = some suffix4462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4462
  | decide +kernel

theorem ok_root_10_1_8_b28_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r suffix4462 = some suffix4463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4463
  | decide +kernel

theorem ok_root_10_1_8_b28_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l suffix4463 = some suffix4464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l ([3433504634339726898] ++ tail) = some tail from by
      intro tail
      rfl) suffix4464
  | decide +kernel

theorem ok_root_10_1_8_b28_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r suffix4464 = some suffix4482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r ([0, 2569534965901104570, 1847, 3708179853564965870, 2157230571136593362, 1588668511142099386, 2704957797568608402, 663731022323512850, 2090364213615653986, 5, 9, 2613770260011440786, 4419352718586311898, 4607267313760950578, 9, 3501699038439020906, 1424320466608191250, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4482
  | decide +kernel

theorem ok_root_10_1_8_b28_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l suffix4482 = some suffix4483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4483
  | decide +kernel

theorem ok_root_10_1_8_b28_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r suffix4483 = some suffix4497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.r.r T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r ([0, 5, 4607293278293440026, 17, 5, 5, 5, 5, 17, 17, 17, 4608748257332140034, 5, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4497
  | decide +kernel

theorem ok_root_10_1_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_8.l.v) T1_7.r T2_2.r T3_10.r T4_1.l T5_8.l suffix4122 = some suffix4497 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.r T2_2.r T3_10.r T4_1.l T5_8.l suffix4123 = some suffix4497
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4376)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4290)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4223)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4189)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4156)
            · exact ok_root_10_1_8_b28_b0
            · exact ok_root_10_1_8_b28_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4190)
            · exact ok_root_10_1_8_b28_b2
            · exact ok_root_10_1_8_b28_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4257)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4224)
            · exact ok_root_10_1_8_b28_b4
            · exact ok_root_10_1_8_b28_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4258)
            · exact ok_root_10_1_8_b28_b6
            · exact ok_root_10_1_8_b28_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4343)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4324)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4291)
            · exact ok_root_10_1_8_b28_b8
            · exact ok_root_10_1_8_b28_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4325)
            · exact ok_root_10_1_8_b28_b10
            · exact ok_root_10_1_8_b28_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4361)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4344)
            · exact ok_root_10_1_8_b28_b12
            · exact ok_root_10_1_8_b28_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4362)
            · exact ok_root_10_1_8_b28_b14
            · exact ok_root_10_1_8_b28_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4435)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4410)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4408)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4377)
            · exact ok_root_10_1_8_b28_b16
            · exact ok_root_10_1_8_b28_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4409)
            · exact ok_root_10_1_8_b28_b18
            · exact ok_root_10_1_8_b28_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4433)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4411)
            · exact ok_root_10_1_8_b28_b20
            · exact ok_root_10_1_8_b28_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4434)
            · exact ok_root_10_1_8_b28_b22
            · exact ok_root_10_1_8_b28_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4463)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4461)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4436)
            · exact ok_root_10_1_8_b28_b24
            · exact ok_root_10_1_8_b28_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4462)
            · exact ok_root_10_1_8_b28_b26
            · exact ok_root_10_1_8_b28_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4482)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4464)
            · exact ok_root_10_1_8_b28_b28
            · exact ok_root_10_1_8_b28_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4483)
            · exact ok_root_10_1_8_b28_b30
            · exact ok_root_10_1_8_b28_b31

theorem ok_root_10_1_8_b29_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.r.l suffix4498 = some suffix4531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.r.l ([0, 2315436329766674406, 1703325373212966910, 3449929637240298854, 2675689098404511302, 1823, 1389044787110043646, 1823, 2361126694238838782, 1121456415279484166, 806732026555915830, 2504008036869630602, 1936739210623949966, 1823, 5965885387870198, 1823, 1369839098471296598, 3107911280779231230, 2360701127311532030, 4030726614094159342, 3260875235683401478, 2712908807038636030, 1, 3572577169032129990, 3054509280885211134, 1823, 1450394611721223982, 17, 17, 1823, 1032548710502858750, 1823, 2189089125042208638] ++ tail) = some tail from by
      intro tail
      rfl) suffix4531
  | decide +kernel

theorem ok_root_10_1_8_b29_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.r.r suffix4531 = some suffix4532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.r.r ([779832440038789118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4532
  | decide +kernel

theorem ok_root_10_1_8_b29_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.r.l suffix4532 = some suffix4554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.r.l ([0, 4129805874691672962, 3761504053328628698, 3279434175808011822, 13, 17, 9, 9, 3332668998329182794, 2540352402575699054, 4021719629446482098, 9, 17, 4076712046519372794, 3680263338384747982, 13, 17, 17, 3886611537378167554, 3242596859861249366, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4554
  | decide +kernel

theorem ok_root_10_1_8_b29_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.r.r suffix4554 = some suffix4555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.r.r ([2170872021257235926] ++ tail) = some tail from by
      intro tail
      rfl) suffix4555
  | decide +kernel

theorem ok_root_10_1_8_b29_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.r.l suffix4555 = some suffix4586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.r.l ([0, 1543362488389390166, 1133201118043910142, 1827, 2037896431176920838, 1435869832999570990, 13, 13, 13, 1827, 7108775242280734, 1827, 690907319472099326, 8537318494113302, 7895599686987422, 1133781212552088814, 394909399583485926, 2353667373511954118, 3046667562568699086, 13, 2138088327149104590, 13, 1, 1847, 763449195957334014, 1847, 1794007409301663742, 783085380955795390, 575256235287236606, 2128619333229300926, 1587949884170858222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4586
  | decide +kernel

theorem ok_root_10_1_8_b29_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.r.r suffix4586 = some suffix4587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.r.r ([375716746157600766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4587
  | decide +kernel

theorem ok_root_10_1_8_b29_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.r.l suffix4587 = some suffix4617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.r.l ([0, 13, 13, 13, 13, 13, 13, 13, 1770811863152036374, 2099754956270292566, 3707434469371029818, 13, 2317436266589399754, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2540395235049360626, 2910367704304741838, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4617
  | decide +kernel

theorem ok_root_10_1_8_b29_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.r.r suffix4617 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_7.r.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.r.r ([1811959986119994622] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_02
