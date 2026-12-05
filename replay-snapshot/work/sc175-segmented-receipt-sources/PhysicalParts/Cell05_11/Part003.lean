import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_11.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix2702 = some suffix2703 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2703
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix2703 = some suffix2703 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2703
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix157 = some suffix2703 := by
  have h12 : allH [] run_root_8_7 suffix2703 = some suffix2703 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_8.v).add v.v) T1_5 T2_11 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix2703 = some suffix2704 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([7663469598939138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2704
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix2704 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([8706981761520914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix2705 = some suffix2705 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2705
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix2705 = some suffix2706 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2706
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix2706 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([0, 0, 735221354966781950, 3386714473414629882, 0, 17, 1630830476598157310, 3350685886923881378, 2396626380231024110, 17, 3008412717697247658, 0, 2405036547240422446, 366563978557624078, 2000486636028521266, 628370401359744126, 7374867135811054, 0, 3463275945674320266, 3616398165836429714, 3463276211417467114, 3679448693403273402, 3314657432831752946, 0, 3008412803931319106, 0, 2018026046700183182, 753706163808432126, 17, 933568931306016742, 2513017240098651814, 1244255261557342206, 17, 1361063296279306238, 1856213118914850174, 438674349186895806, 1973245136416132414, 843752024970284774, 2369060527131123158, 924631946532859902, 2396108512906284406, 1190089392196530022, 1352056140141813758, 465959246552494078, 1802081697353777150, 853004760486920190, 987831548915793918, 1122605766714494854, 159925757955084286, 339779720811581438, 1531971521357578238, 555943278228344830, 1739022771952647998, 735779683237580798, 1540899572221996822, 3368700379587500770, 0, 2873427823584877958, 1784418618931421102, 2837276104241462678, 1829120784141082622, 3053835223637695614, 1407, 3089512550354656558, 2279533017208725174, 2882312117669952806, 511, 2819261851358641414, 1666956339031179262, 1407, 511, 1407, 1407, 2261518704598589046, 1271584250742849534, 2324191253685608222, 1379380671067521022, 2549871844102511966, 1775907870953447102, 2603607481133309398, 1811602798437998422, 2081111308823961494, 1015002371468050430, 2179874158761148350, 1163296021230051326, 2522639376186351062, 1532660950530793398, 2603299952675266166, 1622368317182451710, 3269621247546129178, 2368901974420135718, 2837311742631660242, 0, 1703451370845146230, 556101958787009990, 1838436214280146022, 907110076608040286, 2189303569513467014, 511, 2252309983663934574, 1086814463478189622, 1586731545315060554, 835571082691587018, 1739695594381298538, 1087517635256191938, 2009573000162274106, 511, 2108546638789462890, 1141235650220534894, 951794435779972758, 855, 13, 267950816191745822, 1316150599545466622, 855, 1559195445699710558, 402724656909070334, 844033465344347534, 855, 13, 547358401804881230, 1122869648927083998, 855, 1397386915998551414, 430036387952316038, 2855290887768755058, 1307350081693093294, 0, 3598384003072346402, 3386715043773114906, 3508312087666682226, 3287635946225519202, 3742498989611690234, 1407, 3643419879229483338, 3490297646433696274, 3634412945768245354, 3404729673707997498, 3526326623263131866, 3287636169086101946, 3805549457149610034, 3688456021356030154, 3688455961134401690, 3535333771204471114, 3296643034179853010, 2873305038380997806, 2873305063916174462, 3472283170891315842, 3197563816942902278, 3422743634943785618, 3152527897710435306, 3242600044390763114, 223, 13, 2756229357269994550, 3472283299438668282, 3152528017810283394, 3413736555638049306, 3107492081414699898, 0, 2819261997161258094, 511, 2765218904385145974, 1532138663596895918, 1407, 511, 1407, 511, 2666430043350797074, 511, 2630410042257214282, 511, 1407, 511, 1407, 511, 1810966017116438422, 663941699832111102, 2000046832462159550, 861722203292585982, 2441267166012513974, 1407, 2531031629942718158, 1407, 1568211441206709830, 168880292178292734, 1811256287360953774, 528728749523070902, 2215999712669359862, 1407, 2351081312893091334, 1032665569600540670, 3287635868840725122, 2162088457601994254, 2179865362844360414, 474817006983364606, 2783478976373333310, 1280433326548598782, 1568167040827867134, 1649214661969817062, 6996918905065334, 267757439625940990, 2495055764083899998, 690945782887227390, 2711175588907580798, 1104696749597970430, 2549045692284522038, 348848519907672062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_8.l T5_9.l suffix2915 = some suffix2918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_8.l T5_9.l ([0, 7347899895639606, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2918
  | decide +kernel

theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_8.l T5_9.r suffix2918 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_8.l T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_8.r T5_9.l suffix2919 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_8.r T5_9.r suffix2919 = some suffix2919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2919
  | decide +kernel

theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_8.l T5_9.l suffix2919 = some suffix2929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_8.l T5_9.l ([0, 43112806120402942, 7787009231719886, 312889378015285246, 7576271955455566, 781342145289568254, 7813114570805022, 988024449268441086, 7461802947809238, 412416549090369534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2929
  | decide +kernel

theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_8.l T5_9.r suffix2929 = some suffix2930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_8.l T5_9.r ([7760234691120398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2930
  | decide +kernel

theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_8.r T5_9.l suffix2930 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_8.r T5_9.l ([555520486060969982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_8.r T5_9.r suffix2931 = some suffix2932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_8.r T5_9.r ([7549531623583238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2932
  | decide +kernel

theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_8.l T5_9.l suffix2932 = some suffix2943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_8.l T5_9.l ([0, 7559040014396782, 21, 7348272564383270, 21, 7743826243120326, 21, 304708855708585166, 7875535735434454, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2943
  | decide +kernel

theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_8.l T5_9.r suffix2943 = some suffix2944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_8.l T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2944
  | decide +kernel

theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_8.r T5_9.l suffix2944 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_8.r T5_9.l ([169653424402361734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_8.r T5_9.r suffix2945 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_8_8_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l suffix2946 = some suffix2978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l ([0, 915, 915, 915, 915, 915, 915, 439007897130962942, 915, 915, 915, 915, 915, 511, 511, 132956850673717246, 915, 7374429908193094, 915, 7163641180377014, 115302435875049470, 915, 250138024708648958, 7506160942460678, 7479982735429254, 915, 7286769017982710, 915, 7374399885315942, 915, 7119686501781486, 915] ++ tail) = some tail from by
      intro tail
      rfl) suffix2978
  | decide +kernel

theorem ok_root_8_8_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r suffix2978 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r ([7883834614074686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_8_8_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l ([6970238400827342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_8_8_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r ([7690672331394502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_8_8_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l suffix2981 = some suffix3014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l ([0, 718318413227335678, 915, 853083770638344190, 115398995296382974, 1172970569407160318, 349787748305584126, 1262682394134315006, 484509198257504254, 511, 511, 582999922841972734, 511, 511, 511, 511, 511, 484395098156204030, 7655291450683286, 610205929891995646, 7426944925880318, 871510929270038526, 223722314784202750, 979289808939868158, 340517206998401022, 205356733299707902, 7734456011460302, 367161203435393022, 7523693074378550, 619467731032866814, 7734267502125006, 763231470181048318, 106497203363713022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3014
  | decide +kernel

theorem ok_root_8_8_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r suffix3014 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r ([0, 915, 915, 915, 915, 1043, 1043, 1043, 1043, 511, 915, 915, 915, 511, 511, 511, 915, 915, 915, 21, 915, 7931896236478246, 7734318890921846, 21, 915, 915, 915, 915, 7993468653096566, 21, 7795891307540174, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_8_8_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l suffix3046 = some suffix3075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l ([0, 987875426184429566, 268196266177327102, 17, 430018281283784702, 1370452490537361406, 619274534252355582, 1, 1, 771790819225366526, 16161949785788414, 960608043796025342, 213977603296325630, 1217339096440815614, 403233809095725054, 1370131956365238270, 583017497667973118, 745032709747687422, 142271321279336446, 1, 1, 528983209956102142, 7295325062172590, 699821186075742206, 79089345245179902, 916028723898916862, 259303266067861502, 1068852318667988990, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3075
  | decide +kernel

theorem ok_root_8_8_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r suffix3075 = some suffix3100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r ([0, 1043, 915, 1, 1043, 1043, 1043, 1043, 915, 915, 7409609478352630, 1043, 1043, 1043, 1043, 1043, 1, 1, 7637956191743606, 915, 7471096448126670, 7593898727214902, 7813526217068110, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3100
  | decide +kernel

theorem ok_root_8_8_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l suffix3100 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l ([0, 915, 915, 268434085912350086, 915, 511, 511, 34106408318619398, 511, 855, 915, 538711464407264294, 915, 511, 511, 511, 511, 855, 855, 7409914035424830, 915, 855, 855, 7286786164305662, 7682090911108566, 855, 855, 70557057025715582, 7787746654063870, 855, 855, 7436319427317278, 7761289865055558] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_8_8_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r suffix3133 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r ([7985083800153254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_8_8_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l suffix3134 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l ([223433145161739758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_8_8_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r suffix3135 = some suffix3136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r ([7822699232136518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3136
  | decide +kernel

theorem ok_root_8_8_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l suffix3136 = some suffix3169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 43122086685257726, 7629245918400110, 511, 511, 475194740758851582, 511, 511, 511, 7304378308456166, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3169
  | decide +kernel

theorem ok_root_8_8_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r suffix3169 = some suffix3202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 915, 915, 915, 511, 511, 511, 8011189235731846, 511, 511, 511, 915, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3202
  | decide +kernel

theorem ok_root_8_8_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l suffix3202 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l ([0, 465713470250053630, 7313088426757886, 861713646762348358, 106058406290567022, 955, 511, 955, 955, 682185010138508718, 511, 1024168370878483790, 955, 511, 511, 955, 955, 249944930868989950, 7409665396698854, 456785315724316670, 7181310223273838, 663968044985536510, 7286503257985006, 861783672738861054, 178089346524139518, 25002572299554710, 7532810422537766, 475028317861564118, 7322038836842150, 330930593684164606, 7436019332796134, 573729458337116158, 7146160177352598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_8_8_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r suffix3235 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r ([0, 915, 915, 7515166629858894, 7769879942213022, 511, 1043, 955, 955, 511, 915, 955, 7840282836643110, 511, 511, 955, 955, 7717129405238766, 915, 7559057160515142, 21, 7681859414503046, 7866311172443598, 7479858231684854, 7725822561562142, 7796311204457830, 915, 7647026462830014, 7813877570473286, 511, 7932298861481294, 7576615003590214, 7796199702973854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_8_8_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l suffix3268 = some suffix3269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l ([7550107182116422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3269
  | decide +kernel

theorem ok_root_8_8_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r suffix3269 = some suffix3270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3270
  | decide +kernel

theorem ok_root_8_8_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l suffix3270 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l ([7321739035774694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_8_8_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r suffix3271 = some suffix3272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3272
  | decide +kernel

theorem ok_root_8_8_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l suffix3272 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l ([34413324327059454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_8_8_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r suffix3273 = some suffix3274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r ([7866165663239670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3274
  | decide +kernel

theorem ok_root_8_8_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l suffix3274 = some suffix3275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l ([304181074468098046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3275
  | decide +kernel

theorem ok_root_8_8_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r suffix3275 = some suffix3276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r ([7672986271968878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3276
  | decide +kernel

theorem ok_root_8_8_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l suffix3276 = some suffix3277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l ([7717241099545966] ++ tail) = some tail from by
      intro tail
      rfl) suffix3277
  | decide +kernel

theorem ok_root_8_8_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r suffix3277 = some suffix3278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3278
  | decide +kernel

theorem ok_root_8_8_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l suffix3278 = some suffix3279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l ([7541623728950798] ++ tail) = some tail from by
      intro tail
      rfl) suffix3279
  | decide +kernel

theorem ok_root_8_8_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r suffix3279 = some suffix3280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3280
  | decide +kernel

theorem ok_root_8_8_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l suffix3280 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l ([7637982229663382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_8_8_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r suffix3281 = some suffix3282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r ([7958567229336910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3282
  | decide +kernel

theorem ok_root_8_8_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l suffix3282 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l ([7295427982094230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_8_8_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r suffix3283 = some suffix3284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r ([7787369459715534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3284
  | decide +kernel

theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.l suffix2945 = some suffix3284 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.l suffix2946 = some suffix3284
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_8_8_9_b12_b0
            · exact ok_root_8_8_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_8_8_9_b12_b2
            · exact ok_root_8_8_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_8_8_9_b12_b4
            · exact ok_root_8_8_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
            · exact ok_root_8_8_9_b12_b6
            · exact ok_root_8_8_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_8_8_9_b12_b8
            · exact ok_root_8_8_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_8_8_9_b12_b10
            · exact ok_root_8_8_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_8_8_9_b12_b12
            · exact ok_root_8_8_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_8_8_9_b12_b14
            · exact ok_root_8_8_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_8_8_9_b12_b16
            · exact ok_root_8_8_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_8_8_9_b12_b18
            · exact ok_root_8_8_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_8_8_9_b12_b20
            · exact ok_root_8_8_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
            · exact ok_root_8_8_9_b12_b22
            · exact ok_root_8_8_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_8_8_9_b12_b24
            · exact ok_root_8_8_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3279)
            · exact ok_root_8_8_9_b12_b26
            · exact ok_root_8_8_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_8_8_9_b12_b28
            · exact ok_root_8_8_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_8_8_9_b12_b30
            · exact ok_root_8_8_9_b12_b31

theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.r suffix3284 = some suffix3299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.r ([0, 21, 21, 8107568503319878, 7914440643218870, 21, 21, 8186801766689982, 21, 7993682475552062, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3299
  | decide +kernel

theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_8.r T5_9.l suffix3299 = some suffix3309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_8.r T5_9.l ([0, 1005766704646082558, 7242440819863542, 754470898868284774, 88676669349187014, 789901991058010006, 7444806265966358, 502383548685635246, 250050363525042174, 7594181411434094] ++ tail) = some tail from by
      intro tail
      rfl) suffix3309
  | decide +kernel

theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_8.r T5_9.r suffix3309 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_8.r T5_9.r ([7822355777285694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_8.l T5_9.l suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_8.l T5_9.r suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_8.r T5_9.l suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_8.r T5_9.r suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_8.l T5_9.l suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_8.l T5_9.r suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_8.r T5_9.l suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_8.r T5_9.r suffix3310 = some suffix3310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3310
  | decide +kernel

theorem ok_root_8_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_8.l T5_9.l suffix3310 = some suffix3311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_8.l T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3311
  | decide +kernel

theorem ok_root_8_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_8.l T5_9.r suffix3311 = some suffix3311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3311
  | decide +kernel

theorem ok_root_8_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_8.r T5_9.l suffix3311 = some suffix3311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3311
  | decide +kernel

theorem ok_root_8_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_8.r T5_9.r suffix3311 = some suffix3311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3311
  | decide +kernel

theorem ok_root_8_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_8.l T5_9.l suffix3311 = some suffix3312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_8.l T5_9.l ([7761076135169294] ++ tail) = some tail from by
      intro tail
      rfl) suffix3312
  | decide +kernel

theorem ok_root_8_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_8.l T5_9.r suffix3312 = some suffix3313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_8.l T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3313
  | decide +kernel

theorem ok_root_8_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_8.r T5_9.l suffix3313 = some suffix3313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3313
  | decide +kernel

theorem ok_root_8_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_8.r T5_9.r suffix3313 = some suffix3313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3313
  | decide +kernel

theorem ok_root_8_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_8.v).add T5_9.v) T1_5 T2_11 T3_8 T4_8 T5_9 suffix2914 = some suffix3313 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_8 T4_8 T5_9 suffix2915 = some suffix3313
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
            · exact ok_root_8_8_9_b0
            · exact ok_root_8_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_8_8_9_b2
            · exact ok_root_8_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2929)
            · exact ok_root_8_8_9_b4
            · exact ok_root_8_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_8_8_9_b6
            · exact ok_root_8_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_8_8_9_b8
            · exact ok_root_8_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_8_8_9_b10
            · exact ok_root_8_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
            · exact ok_root_8_8_9_b12
            · exact ok_root_8_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3309)
            · exact ok_root_8_8_9_b14
            · exact ok_root_8_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b16
            · exact ok_root_8_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b18
            · exact ok_root_8_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b20
            · exact ok_root_8_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b22
            · exact ok_root_8_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
            · exact ok_root_8_8_9_b24
            · exact ok_root_8_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
            · exact ok_root_8_8_9_b26
            · exact ok_root_8_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3312)
            · exact ok_root_8_8_9_b28
            · exact ok_root_8_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
            · exact ok_root_8_8_9_b30
            · exact ok_root_8_8_9_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
