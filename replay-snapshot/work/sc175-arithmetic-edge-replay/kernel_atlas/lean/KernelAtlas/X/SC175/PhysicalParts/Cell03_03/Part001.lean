import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix664 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([0, 4607425971802178586] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0 : run_root_2 T4_0 suffix83 = some suffix666 := by
  have h12 : allH [] run_root_2_0 suffix666 = some suffix666 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

theorem ok_root_2_1 : run_root_2 T4_1 suffix666 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix669 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix669 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix669 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([7037431772589246] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix670 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([7469766934284618] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix671 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([936745699489814426, 1418630374911972826] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix673 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([1634679417747479282, 2426831378955879610, 2418396046392750086] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix676 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([2705632532365854314, 3138303560625324838] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix678 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 1850326929653803810, 1184444778529909394, 783273099878656738, 0, 0, 4025631563320219266, 9, 4474949124610806882, 9, 2544364756738540438, 0, 17, 3647913671504291122, 450129752496925266, 1625111729554921090, 17, 17, 17, 17, 0, 3754868932154077190, 3119884412988887294, 17, 2661316811554435078, 1733127906485905410, 2867762299340301150, 3057898774955975690, 3862780577822728198, 0, 4609339893044019814, 3961427954355691526] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_3 T3_2 T4_11 v

theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix710 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix710 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix710 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix710 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix710 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix710 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_5 ([0, 1697143416984444542, 999762319405751622, 8935778584685982, 179492298340441822] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_6.l suffix716 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_6.l ([0, 1133705306355130366, 4210033020779895026, 3619260832786946838, 710279301754064342, 3353883461156694194, 3371497912449113054] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_6.r suffix723 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.l T4_11.l T5_6.r ([0, 4607612410379749194, 21, 4282930944199744074, 21, 3850586164572039962, 4400024829846185906, 0, 4610689754231822326, 21, 4610769339413870574, 21, 21, 0, 3913635933761645010, 21, 5, 4138815516234971370, 5, 21, 5, 21, 4596977065831438742, 4610131318276769882, 5, 4609863016224426454, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4029137068383139558, 4608416930442826262, 0, 9, 9, 3296643196843408386, 3850585607522101546, 9, 191, 9, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4574156465350256810, 4535132553239020930, 3697463160455715434, 4192858831771215818, 9, 9, 3296643411206310666, 3904628948794591250, 0, 21, 21, 21, 191, 191, 21, 191, 191, 191, 191, 191, 191, 191, 191, 21, 21, 21, 21, 191, 21, 4607339273648855058, 21, 4354988877137971266, 4607365893060502850] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_6.l suffix813 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_6.l ([0, 5, 2441970500864319230, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_6.r suffix817 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.l T4_11.r T5_6.r ([0, 3895621265238793210, 4174844210107537834, 3526326580270701654, 3913635839004273098, 3634412581014092610, 3806094115507018650, 4607312422033201338, 5, 4111951785055230746, 0, 3233592587873369318, 3661434294784367258, 3526326246160448434, 2810254771859856830, 3368700773584349962, 2864297710268603942, 3287635808970669050, 3152668326296034758, 191, 5, 3634412435764476966, 191, 191, 2693310338052398870, 191, 5, 3967678782043445594, 5, 3269621496301804530, 3733491965930711434, 5, 3616398272908540570, 0, 4030729270972360850, 21, 3832570853284723186, 21, 3805549671243933898, 4174844643195594466, 3634412774128503314, 3949664584861149282, 191, 191, 4039736187438012882, 4400023985812600754, 191, 191, 191, 191, 21, 21, 4084772192192903394, 21, 4111794124235491202, 21, 3922642871476406490, 21, 3278988790621805862, 3895621127942691586, 21, 3940657411635501626, 4264916322805385154, 3967678713399425402] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_6.l suffix881 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_6.l ([0, 9, 1344249253834255694] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_6.r suffix884 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.r T4_11.l T5_6.r ([0, 9, 9, 2541494228230744658, 3923382397892953658, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_6.l suffix893 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_6.l ([0, 1514594649846439934, 1991496549535924222, 853286740454960878] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_6.r suffix897 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_3.l T2_3.l T3_2.r T4_11.r T5_6.r ([0, 3035443737247870366, 3625405994426641002, 3386714948713687946, 0, 9, 9, 2387030944898678510, 2954369882534349982, 9, 2468298047698398454, 191, 191, 2098976465021812734, 191, 191, 191, 1532156255707344710, 191, 2837276523941268694, 3440758461893782018, 2927348164988722478, 3377707835727121138, 9, 3053449125717011354, 3886614730065693002, 2891319410918948606, 3535333642271263546, 1838906521419984062, 2910125490220640754, 2018228356013879078, 3044441994649373758, 3607391527981279906, 4048743930829449194, 3490297637784746858, 3778527786261768562, 3571362524896537010] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.l suffix934 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.l ([0, 495393718598688374, 3841511324068615974, 3349646898448308622, 8689165950217646, 0, 9, 3183859046205626726, 1223, 9, 9, 9, 1223, 1223, 1223, 1223, 17, 1223, 1223, 1223, 1223, 1223, 305187965008117758, 0, 5, 1223, 5, 5, 7550531767275302, 191, 5, 191, 1223, 1223, 1223, 1223, 1223, 191, 259, 191, 3759497334174521562, 5, 3597372763553224934, 1874183528724840446, 1223, 1223, 5, 1223, 5, 1223, 17, 3148013748879832550, 5, 54041066442820654, 0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 5, 0, 1223, 1223, 1223, 259, 1223, 259, 259, 1223, 1223, 1223, 1223, 1223, 259, 259, 1223, 1223, 1223, 1223, 259, 259, 1223, 1223, 1223, 1223, 259, 259, 3934767511781775386, 5, 3832004181233952254, 3475441073818441874, 3733482181222221002, 3391209369088853154, 3187795157386794782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_2_11_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l suffix1042 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l ([0, 4611208414721406714, 21, 4611631030033118534, 4159005658532909062, 1223, 4610839111673984526, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_11_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r ([4610429763110515886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_11_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l suffix1058 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l ([0, 5, 21, 5, 5, 1223, 191, 5, 191, 1223, 1223, 1223, 5, 1223, 191, 1223, 191, 4507041417469630394, 21, 5, 4607461723984336674, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_2_11_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r suffix1083 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r ([0, 21, 21, 21, 191, 21, 191, 21, 21, 21, 191, 21, 191, 191, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_2_11_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l suffix1102 = some suffix1126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l ([0, 9, 9, 191, 191, 9, 191, 191, 1223, 1223, 191, 191, 1223, 191, 191, 191, 4511892973000537622, 4610567153975801186, 9, 9, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1126
  | decide +kernel

theorem ok_root_2_11_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r suffix1126 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r ([4285098029468471302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_2_11_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l suffix1127 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4538646324546901926, 4610316478465066662, 4105799229014808874, 4610039397516339218, 4074573690615314322, 191, 4065263073659722058, 191, 1223, 1223, 1223, 191, 1223, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_2_11_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r suffix1160 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 21, 21, 191, 21, 191, 191, 191, 191, 191, 21, 191, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_2_11_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l suffix1193 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l ([3990186393795814354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_2_11_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r suffix1194 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r ([4033756909888167942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_2_11_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l suffix1195 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l ([0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_2_11_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r ([4609847686019637614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_2_11_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l suffix1210 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l ([0, 1223, 1223, 1223, 191, 1223, 1223, 191, 191, 1223, 1223, 1223, 1223, 1223, 1223, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_2_11_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r suffix1234 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r ([3673408143606427654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_2_11_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l suffix1235 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l ([0, 191, 191, 191, 191, 191, 191, 191, 191, 1223, 191, 1223, 191, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 1223, 191, 1223, 191, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_2_11_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r suffix1268 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 1223, 1223, 191, 191, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_2_11_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l suffix1301 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.l ([4610668125024257218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_2_11_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r suffix1302 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.l T5_6.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_2_11_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l suffix1303 = some suffix1304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.l ([4610237125516924586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1304
  | decide +kernel

theorem ok_root_2_11_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r suffix1304 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.l.r T5_6.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_2_11_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l suffix1305 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.l ([4610734928060797946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_2_11_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r suffix1306 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.l T5_6.r.r ([4608636387043663942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_2_11_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l suffix1307 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.l ([0, 21, 3679448984907442570, 4210873388901263050, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_2_11_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r suffix1319 = some suffix1328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.r T4_11.l.r T5_6.r.r ([0, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1328
  | decide +kernel

theorem ok_root_2_11_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l suffix1328 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.l ([4611512142339084982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_2_11_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r suffix1329 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_2_11_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l suffix1329 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.l ([4345135638454998302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_2_11_6_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r suffix1330 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.l T4_11.l.r T5_6.r.r ([4608986780939133526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_2_11_6_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l suffix1331 = some suffix1332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.l ([4481080070677070274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1332
  | decide +kernel

theorem ok_root_2_11_6_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r suffix1332 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.l T5_6.r.r ([4006015367392329734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_2_11_6_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l suffix1333 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.l ([0, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_2_11_6_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r suffix1351 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.r T3_2.l.r T4_11.l.r T5_6.r.r ([0, 1223, 1223, 21, 1223, 21, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.r suffix1041 = some suffix1367 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_3.r T3_2.l T4_11.l T5_6.r suffix1042 = some suffix1367
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_2_11_6_b9_b0
            · exact ok_root_2_11_6_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_2_11_6_b9_b2
            · exact ok_root_2_11_6_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
            · exact ok_root_2_11_6_b9_b4
            · exact ok_root_2_11_6_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
            · exact ok_root_2_11_6_b9_b6
            · exact ok_root_2_11_6_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_2_11_6_b9_b8
            · exact ok_root_2_11_6_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
            · exact ok_root_2_11_6_b9_b10
            · exact ok_root_2_11_6_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
            · exact ok_root_2_11_6_b9_b12
            · exact ok_root_2_11_6_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
            · exact ok_root_2_11_6_b9_b14
            · exact ok_root_2_11_6_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1328)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_2_11_6_b9_b16
            · exact ok_root_2_11_6_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
            · exact ok_root_2_11_6_b9_b18
            · exact ok_root_2_11_6_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1306)
            · exact ok_root_2_11_6_b9_b20
            · exact ok_root_2_11_6_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_2_11_6_b9_b22
            · exact ok_root_2_11_6_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
            · exact ok_root_2_11_6_b9_b24
            · exact ok_root_2_11_6_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_2_11_6_b9_b26
            · exact ok_root_2_11_6_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_2_11_6_b9_b28
            · exact ok_root_2_11_6_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_2_11_6_b9_b30
            · exact ok_root_2_11_6_b9_b31

theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.l T4_11.r T5_6.l suffix1367 = some suffix1391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_3.l T2_3.r T3_2.l T4_11.r T5_6.l ([0, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 1223, 259, 259, 5, 259, 259, 259, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1391
  | decide +kernel

theorem ok_root_2_11_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l suffix1392 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l ([3536761389655792330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_2_11_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r suffix1393 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r ([4608138327630534458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_2_11_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l suffix1394 = some suffix1395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1395
  | decide +kernel

theorem ok_root_2_11_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.r suffix1395 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.r ([4022591580610239002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_2_11_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.l suffix1396 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.l ([0, 191, 191, 5, 191, 191, 191, 191, 191, 191, 191, 5, 191, 191, 191, 191, 191, 5, 4201865671053187386, 5, 3242599838717959374, 191, 5, 3724484505378486978, 1223, 1223, 5, 1223, 191, 5, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_2_11_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.r suffix1427 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4607215802432636594, 21, 4327966289001248914, 21, 191, 191, 191, 191, 191, 191, 4607329705723705370, 21, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_2_11_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.l suffix1460 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.l ([3027525516660841566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_2_11_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.r suffix1461 = some suffix1494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.l T3_2.l.r T4_11.r.r T5_6.r.r ([0, 3805926827029961458, 4508109982507620602, 5, 3949971577742826114, 191, 191, 3432102047342664718, 4012714469804350090, 3698358855982389866, 4580641878843643946, 5, 3914390883520223714, 191, 191, 3333479797346016146, 4076133759739501034, 5, 21, 5, 5, 3931649856544209378, 4228887277315422234, 5, 4039736136061966714, 5, 4607347272148416458, 5, 5, 4174843927649769930, 191, 5, 4300944605656103210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1494
  | decide +kernel

theorem ok_root_2_11_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.l suffix1494 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.l ([3281031654197434906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_2_11_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.r suffix1495 = some suffix1496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.l T5_6.r.r ([4528149849409402274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1496
  | decide +kernel

theorem ok_root_2_11_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.l suffix1496 = some suffix1497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1497
  | decide +kernel

theorem ok_root_2_11_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.r suffix1497 = some suffix1498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.l T4_11.r.r T5_6.r.r ([3987331578844944674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1498
  | decide +kernel

theorem ok_root_2_11_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.l suffix1498 = some suffix1528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.l ([0, 191, 191, 1223, 191, 191, 191, 191, 191, 1223, 191, 1223, 191, 191, 1223, 191, 1223, 1223, 1223, 1223, 191, 1223, 191, 1223, 1223, 1223, 259, 191, 1223, 1223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1528
  | decide +kernel

theorem ok_root_2_11_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.r suffix1528 = some suffix1561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 4544876749867153282, 4608111810704266530, 191, 191, 191, 191, 1223, 1223, 1223, 1223, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix1561
  | decide +kernel

theorem ok_root_2_11_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.l suffix1561 = some suffix1562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.l ([2794063378346154954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1562
  | decide +kernel

theorem ok_root_2_11_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.r suffix1562 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_3.l.l T2_3.r.r T3_2.l.r T4_11.r.r T5_6.r.r ([0, 3617825608152652258, 4194162953270212442, 5, 3905844895327197514, 191, 191, 3252867496289508122, 4058655261848508706, 5, 3906591768699385538, 5, 3708257772471859346, 191, 191, 3190291523870661290, 3816150795511175242, 5, 4607812881290172194, 5, 191, 191, 5, 4499313597746256042, 5, 4320254886614161058, 1223, 191, 5, 4310786369216739338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_2_11_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l suffix1592 = some suffix1593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1593
  | decide +kernel

theorem ok_root_2_11_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r suffix1593 = some suffix1594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.l T5_6.r.r ([4607655186474415834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1594
  | decide +kernel

theorem ok_root_2_11_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l suffix1594 = some suffix1594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_3.l.r T2_3.r.l T3_2.l.l T4_11.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1594
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_03
