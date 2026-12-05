import MUB6Joint.FirstArithmetic.Parts.Slab05_09.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix1535 = some suffix1536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1536
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix1536 = some suffix1536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1536
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix24 = some suffix1536 := by
  have h12 : allH [] run_root_1_0 suffix1536 = some suffix1536 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

theorem ok_root_1_1 : run_root_1 T4_1 suffix1536 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix1538 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix1538 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

noncomputable def run_root_1_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_1.v).add T4_11.v).add v.v) T1_5 T2_9 T3_1 T4_11 v

theorem ok_root_1_11_0 : run_root_1_11 T5_0 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_1 : run_root_1_11 T5_1 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_2 : run_root_1_11 T5_2 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_3 : run_root_1_11 T5_3 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_4 : run_root_1_11 T5_4 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_5 : run_root_1_11 T5_5 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_6 : run_root_1_11 T5_6 suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_1_11_7 : run_root_1_11 T5_7 suffix1540 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_7 ([0, 3237963646753464966, 2607582535750148238, 2562546814135976342, 3328061753381658630, 2715325888318373894, 2013107505510654446, 2391145622697967622, 3147099361589331610, 2607248051523757378, 2787725979293459054, 1841970091939046666, 2184242891309613830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_1_11_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_11.l T5_8.l suffix1554 = some suffix1555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_11.l T5_8.l ([3210871877813093358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1555
  | decide +kernel

theorem ok_root_1_11_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_11.l T5_8.r suffix1555 = some suffix1556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_11.l T5_8.r ([3165836195071350114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1556
  | decide +kernel

theorem ok_root_1_11_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_11.r T5_8.l suffix1556 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_11.r T5_8.l ([0, 2976869866844585990, 2841771043332272446, 2373177037752246278, 1499698071483163342, 17, 2490489963775971982, 2193173112157593606, 1914029546673332494, 9, 9, 9, 9, 17, 9, 17, 2346374328197891394, 2067151130128761494, 1643813207419823102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_1_11_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_11.r T5_8.r suffix1575 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_11.r T5_8.r ([0, 2805645806999745214, 2454461527449809870, 1841813914951234230, 9, 9, 2211266760140502658, 1382604952808195434, 1544321251920484114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_1_11_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_11.l T5_8.l suffix1584 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_11.l T5_8.l ([3909123119613608174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_1_11_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_11.l T5_8.r suffix1585 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_11.l T5_8.r ([4269411420346987214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_1_11_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_11.r T5_8.l suffix1586 = some suffix1606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_11.r T5_8.l ([0, 1, 3390690704988766214, 1, 3138629344173522950, 3228974466432954374, 2661045976211668998, 1, 3809991082349920262, 3665594702689386998, 1, 3219492551746707462, 4313716684341714950, 1, 17, 3265108253017899694, 2814537184565018630, 2643612075881570390, 4197159243869437958, 3327322830971715590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1606
  | decide +kernel

theorem ok_root_1_11_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_11.r T5_8.r suffix1606 = some suffix1751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_11.r T5_8.r ([0, 3647607599543128070, 3674383138571760134, 3057011500432695302, 3137799474375381430, 3917119100153761798, 4403534797717393414, 1, 3790372390573211654, 3310083678167634206, 3147320601220224010, 2706258504096305158, 2796066862885147118, 3863489239786606598, 3827179126695924262, 3228006802307227654, 3547745324770906118, 3530152698556302334, 3493798652253619650, 3192154723870056934, 3182633099202085994, 4610743488203915582, 4610317131019527070, 4060693456607977478, 4609587871351390502, 3274115920196981786, 3382088442887280074, 0, 1814378900681069454, 1679042213382608202, 1624475650622014350, 3003082508495384582, 2768878139177824622, 2597033130780557318, 2362722942134411750, 1553741430697415794, 1328561784143148458, 1201959720622953350, 1134168231583315258, 2715669757138522286, 2454329354973352574, 2300635359304626182, 2039374164926296454, 9, 9, 9, 9, 3048708245046976782, 2489725329771512978, 2380746135919763982, 2056311040871695482, 1202460384075675530, 900719621140379850, 684107335258793578, 638772271822260194, 2454460535480833050, 2103180275382482362, 1868765143795736870, 1571026191036621930, 0, 2588496659462288270, 2534281940027544842, 2236499007139791774, 1319352377710581466, 13, 2318904783961855066, 2300626511142589882, 1940048682351702926, 1948875561565189370, 9, 13, 2255221489891616410, 9, 1921079906714560034, 1893961551885018946, 774548763309554130, 692604361101314258, 1868993584091526962, 1832709906424141946, 1480637539094193754, 1507443632520566682, 4611561207513092326, 4611130594041050006, 0, 1, 3718516600346710022, 1, 3281060823960150022, 1, 3566022399730864134, 3584239554972028934, 1, 3092639475156578310, 1, 4087960286194823174, 1, 4195985524115759110, 4331208604659154950, 3555656911810658310, 3510480924986867718, 1, 21, 1, 4176616656751173638, 4052991254312275974, 3927137390669517030, 3326896495807479814, 3182913991862288390, 4556439341296271366, 4610518030308241534, 1, 4015313499576639494, 0, 3844679537879625734, 3826586335091716430, 3317002218209787910, 3181771144047976926, 21, 21, 3861567384193613830, 4050534245617369094, 3399451485971419574, 3219052508492075926, 3083703211455393798, 3020547555420483942, 4250151763233247238, 4196029669012672814, 3736143657868161030, 3898212062593609734, 4295154209106104670, 3772402400846533746, 3190576032425788006, 2974297697115858050, 21, 21, 4374485262980325382, 4608316794239426678, 3503465216316806014, 3210326834889627042, 1363, 2705154843127526474, 4610492036981199214, 4610422080335336110, 4168348406861987846, 4483460308782444550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1751
  | decide +kernel

theorem ok_root_1_11_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_11.l T5_8.l suffix1751 = some suffix1751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1751
  | decide +kernel

theorem ok_root_1_11_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_11.l T5_8.r suffix1751 = some suffix1751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1751
  | decide +kernel

theorem ok_root_1_11_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_11.r T5_8.l suffix1751 = some suffix1759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_11.r T5_8.l ([0, 17, 1580762813965357726, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1759
  | decide +kernel

theorem ok_root_1_11_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_11.r T5_8.r suffix1759 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_11.r T5_8.r ([0, 1472676809404625894, 936748083751941794, 945755781067061202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_1_11_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_11.l T5_8.l suffix1763 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_11.l T5_8.l ([4071252191590535846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_1_11_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_11.l T5_8.r suffix1764 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_11.l T5_8.r ([3773214335392814666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_1_11_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_11.r T5_8.l suffix1765 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_11.r T5_8.l ([0, 17, 1, 2355249742533709830, 1, 17, 17, 17, 0, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3030665411660603398, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_1_11_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_11.r T5_8.r suffix1798 = some suffix1925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_11.r T5_8.r ([0, 5, 2328360610124894414, 2426806354329998270, 3584388916569969038, 3048302553529364486, 3147188497538879918, 5, 2760705078246856098, 2778306326730643250, 0, 17, 17, 981784252704617610, 738590199067735482, 17, 2211143037134836874, 2004101033646944518, 1724878251702112870, 17, 17, 17, 17, 17, 1634805524950168698, 17, 17, 558445672329615194, 225179694839658650, 17, 1905021106533029642, 1643812706287694866, 1256503614840042906, 17, 17, 17, 17, 17, 17, 1274517253626730234, 0, 729424807426438874, 2138821701889168842, 1661520079352763450, 1715281808326661530, 5, 1607528973447730618, 846675988099471874, 108007222986520994, 332896933243329074, 1733884689875310610, 1733664989295679714, 999798899684407034, 1008577615092619322, 288229660503235050, 17, 1089870012333897722, 1062751927961393354, 3927136652035822382, 3656252540716062154, 0, 3476750499888238598, 3147671350949188150, 3003178102832197638, 2895312069341712390, 1, 4052612851758641158, 1, 3556641203800510470, 17, 17, 2823755054148857942, 2580358655966712342, 3593430141499347486, 1, 3467259395690344454, 17, 3102977937952101410, 2940848329415487494, 1363, 4557322752138752006, 4611577350193156214, 3853970373529034758, 3881115442987495430, 17, 17, 17, 2319351783606187050, 17, 17, 3782791830929231878, 3683941663971004526, 0, 2958256489766065110, 5, 2733068412535181710, 2642723818187002726, 3809234028599447990, 5, 3619771089846349830, 3601695402044166390, 5, 2435970977742459838, 5, 5, 3291460946635002254, 5, 2859564042094122402, 2724139651471251170, 1371, 1371, 4070741315485176566, 3737158661433201850, 1371, 1371, 2544346849167283922, 5, 2121114612937004402, 2066746202266801842, 3453871071504110818, 5, 3318789935045022398, 3093276045445436538, 17, 1607564088731244338, 2544531653272212278, 2607072295423841666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1925
  | decide +kernel

theorem ok_root_1_11_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_11.l T5_8.l suffix1925 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_11.l T5_8.l ([3020981117275727642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_1_11_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_11.l T5_8.r suffix1926 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_1_11_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_11.r T5_8.l suffix1926 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_11.r T5_8.l ([0, 17, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_1_11_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_11.r T5_8.r suffix1931 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_11.r T5_8.r ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_1_11_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_11.l T5_8.l suffix1934 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_11.l T5_8.l ([3566074598135039506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_1_11_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_11.l T5_8.r suffix1935 = some suffix1936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_11.l T5_8.r ([3646858028119836562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1936
  | decide +kernel

theorem ok_root_1_11_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_11.r T5_8.l suffix1936 = some suffix1949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_11.r T5_8.l ([0, 9, 9, 4241306507186414706, 4150966757788271150, 17, 3201670047820932754, 2976877197650436838, 2607256993645610218, 4575539616620364766, 4206271488290725926, 9, 3610801687476868914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1949
  | decide +kernel

theorem ok_root_1_11_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_11.r T5_8.r suffix1949 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_11.r T5_8.r ([0, 9, 9, 9, 4150825728241485362, 9, 4033248876800083122, 3996648539892901610, 3039294522817964018, 3003010956928592154, 0, 9, 9, 9, 9, 9, 9, 9, 9, 2220272735288330330, 1778779783888693746, 1544170962031929010, 1143043101307127994, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 989683451392961042, 9, 9, 4412900320495765042, 4340385759116970042, 0, 4565279996312503134, 3826435129071543794, 4149780234418589910, 3379524338606605354, 4609558842913956630, 4609435997982401534, 4608803091887587574, 4608486870289899974, 4242387705785746442, 3765006874975528522, 3962427022607040518, 1363, 4610385036126782238, 4610394111140742154, 4609769983967600774, 1363, 9, 9, 9, 9, 4609443835841242746, 9, 4608573714013402322, 4608173886356035130, 3683289774676175282, 3075031897716493058, 3173526424211527714, 1363, 4610296249800124114, 4610305217268074562, 4609566783860479202, 1363, 0, 9, 9, 2920051855426463354, 9, 4609278037352039714, 4609102518882723458, 4608113568497091334, 4607727094001755298, 3291883336201197698, 2967220015197723146, 1363, 1371, 4610795053623301374, 4610298203861735114, 1363, 1379, 9, 9, 9, 4112646475458517018, 9, 9, 9, 1363, 9, 4610279129091230242, 4267803887011679138, 1363, 1379, 9, 9, 9, 9, 3835801340347836834, 9, 3452687908197968106, 0, 9, 9, 9, 9, 3370611194841046078, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_1_11_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_11.l T5_8.l suffix2067 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_1_11_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_11.l T5_8.r suffix2067 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_11.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_1_11_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_11.r T5_8.l suffix2067 = some suffix2072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_11.r T5_8.l ([0, 17, 17, 981783113050941450, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2072
  | decide +kernel

theorem ok_root_1_11_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_11.r T5_8.r suffix2072 = some suffix2074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_11.r T5_8.r ([0, 558445254774860122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2074
  | decide +kernel

theorem ok_root_1_11_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_11.l T5_8.l suffix2074 = some suffix2074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_11.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2074
  | decide +kernel

theorem ok_root_1_11_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_11.l T5_8.r suffix2074 = some suffix2075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_11.l T5_8.r ([4611357260177455674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2075
  | decide +kernel

theorem ok_root_1_11_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_11.r T5_8.l suffix2075 = some suffix2119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_11.r T5_8.l ([0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3256098997360173510, 0, 17, 17, 3575854717418029470, 17, 4583789628730793990, 17, 17, 17, 17, 3467556214096307938, 4133055419019355362, 17, 17, 17, 17, 1995029918365043098, 3147677494856902682, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2119
  | decide +kernel

theorem ok_root_1_11_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_11.r T5_8.r suffix2119 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_11.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_11.r T5_8.r ([0, 17, 2688647182483454562, 0, 17, 17, 153121387246561946, 8768996683221874, 17, 1625797473661278746, 1363, 783625236428073346, 17, 17, 17, 17, 17, 17, 17, 17, 9, 9, 9, 17, 17, 1008795141032627262, 621178328298073398, 17, 17, 17, 17, 17, 17, 0, 9, 8566884070149122, 9, 1382603523061644066, 1265510327660207126, 405323430059006738, 180126388744502382, 8856666071096334, 17, 1283524194344401834, 657524121076996818, 513409315043244986, 9, 9, 9, 467801292356308430, 9, 8566020974898574, 17, 270214131516517870, 45034596572696286, 4026214490022471530, 4386502893650516378, 0, 17, 2904818866381936562, 1363, 1363, 4611364993555907422, 4611585119026328666, 4611004912230834230, 1363, 17, 17, 17, 1367, 17, 17, 3909120249077691006, 1367, 17, 2742688449966894010, 2535523189014066514, 1363, 3890146911987836826, 3890349221850286282, 4088142567787849178, 1363, 17, 17, 17, 1367, 17, 17, 3399509639754983186, 1367, 0, 2643610577368717578, 2499495870056176210, 1363, 1371, 4512603122056721874, 4079880034272155538, 1363, 1371, 2328358269107919202, 2220272247241742914, 1371, 1371, 3530818420998289226, 3309887480639002706, 1371, 1371, 2391408232763714870, 2166193616468213390, 1363, 1371, 3980711485039217290, 4260400854148439366, 1363, 1379, 17, 1950055719190019374, 1371, 1116890414902566358, 3328014995275233938, 3238084032021855210, 1379, 1371, 17, 954761438886050418, 2247292767398348618, 2283322083964795242, 1607439442369825546, 1553044935696034846, 3782465139712871186, 3935455911738010854, 3102685512803936946, 0, 9, 9, 1669631986155187846, 9, 3372118604595178702, 3381310521207582502, 3227638378005376518, 2840109672095633142, 17, 1742819178526871550, 1184276067609718782, 1062362875426549758, 2967128890341493830, 2904324785827081726, 2651815343539916022, 2417927229504524246, 9, 9, 9, 9, 9, 2489267942263893534, 2246144050986438654, 17, 558443811959410086, 2156744840373897986, 2039915132483251734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_1_11_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_1.v).add T4_11.v).add T5_8.v) T1_5 T2_9 T3_1 T4_11 T5_8 suffix1553 = some suffix2279 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_9 T3_1 T4_11 T5_8 suffix1554 = some suffix2279
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1925)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1751)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1584)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1556)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1555)
            · exact ok_root_1_11_8_b0
            · exact ok_root_1_11_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1575)
            · exact ok_root_1_11_8_b2
            · exact ok_root_1_11_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1585)
            · exact ok_root_1_11_8_b4
            · exact ok_root_1_11_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1606)
            · exact ok_root_1_11_8_b6
            · exact ok_root_1_11_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1763)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1751)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1751)
            · exact ok_root_1_11_8_b8
            · exact ok_root_1_11_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1759)
            · exact ok_root_1_11_8_b10
            · exact ok_root_1_11_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1765)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1764)
            · exact ok_root_1_11_8_b12
            · exact ok_root_1_11_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1798)
            · exact ok_root_1_11_8_b14
            · exact ok_root_1_11_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2067)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1934)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1926)
            · exact ok_root_1_11_8_b16
            · exact ok_root_1_11_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1931)
            · exact ok_root_1_11_8_b18
            · exact ok_root_1_11_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1936)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1935)
            · exact ok_root_1_11_8_b20
            · exact ok_root_1_11_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1949)
            · exact ok_root_1_11_8_b22
            · exact ok_root_1_11_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2074)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2067)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2067)
            · exact ok_root_1_11_8_b24
            · exact ok_root_1_11_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2072)
            · exact ok_root_1_11_8_b26
            · exact ok_root_1_11_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2075)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2074)
            · exact ok_root_1_11_8_b28
            · exact ok_root_1_11_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2119)
            · exact ok_root_1_11_8_b30
            · exact ok_root_1_11_8_b31

theorem ok_root_1_11_9 : run_root_1_11 T5_9 suffix2279 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_9 ([0, 3809340580148811322, 0, 3592433978415518302, 4609912734044870090, 4608901896346027122, 2777590668464592570, 4142092213947471458, 0, 21, 4356533236345475078, 5, 2975318044924039990, 5, 4177356572793507846, 3979039807765484102, 3547011313253758562, 2893144942817306106, 21, 4563061213215810110, 4346844450527659090, 3074911077234906898, 2659890148334482954, 2704759018756757314, 4294932886609466522, 21, 4609341762656424294, 4383977149032305630, 4023979131589891858, 0, 5, 2273490443683501954, 5, 0, 5, 3452865602362806982, 5, 2318429657440982722, 5, 3538745457243067906, 3520463499509634098, 3407636125798372786, 5, 2975918812643202498, 5, 5, 3655641133160540450, 0, 9, 4023160118880463050, 2552031655612549578, 4339985923431078378, 0, 9, 9, 4608918195772360690, 9, 4535388454156420754, 4283195757015722066, 2849818866572819218, 2245383033766300178, 2326263134925449954, 4610157964261988442, 4609973684151523794, 1391, 4518486967570888906, 9, 9, 9, 9, 9, 9, 3925302201028234358, 9, 1379, 3280127606986443846, 4149498699309951786, 9, 9, 9, 0, 1769641558065503114, 4016372825832037058, 0, 2454090790004071162, 1697408222924643122, 1913114837945162682, 3737193587243227330, 3556742099577608578, 1391, 3493239642013047050, 5, 1589523030738999978, 5, 3147432893710604546, 1371, 2831777141153077538, 2120823875465633470, 1462547071370694150, 1597426615176105526, 4152183199897878294, 3863452258251317038, 1379, 3137243493975408198, 1887005719329586694, 981782941149994790, 1053717853481664510, 3184041265738054926, 3075542072413920526, 1371, 2625085944960654926, 3538029201313504146, 0, 5, 2499037890583992530, 1098876034188991886, 2742688537252994094, 2211264146236906598, 2237978387383590062, 2022112897882242010, 5, 0, 9, 3219023154510467054, 9, 2623717636196069182, 2560482987315629910, 1053127458739048446, 2886547984484384766, 2237458587739279358, 2219172090099363838, 9, 9, 2101844737603686398, 3434111169618784006, 2309744829100113918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_1_11_10 : run_root_1_11 T5_10 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_1_11_11 : run_root_1_11 T5_11 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix1540 = some suffix2415 := by
  have h12 : allH [] run_root_1_11 suffix2415 = some suffix2415 := rfl
  have h11 := prepend (f := run_root_1_11) ok_root_1_11_11 h12
  have h10 := prepend (f := run_root_1_11) ok_root_1_11_10 h11
  have h9 := prepend (f := run_root_1_11) ok_root_1_11_9 h10
  have h8 := prepend (f := run_root_1_11) ok_root_1_11_8 h9
  have h7 := prepend (f := run_root_1_11) ok_root_1_11_7 h8
  have h6 := prepend (f := run_root_1_11) ok_root_1_11_6 h7
  have h5 := prepend (f := run_root_1_11) ok_root_1_11_5 h6
  have h4 := prepend (f := run_root_1_11) ok_root_1_11_4 h5
  have h3 := prepend (f := run_root_1_11) ok_root_1_11_3 h4
  have h2 := prepend (f := run_root_1_11) ok_root_1_11_2 h3
  have h1 := prepend (f := run_root_1_11) ok_root_1_11_1 h2
  have h0 := prepend (f := run_root_1_11) ok_root_1_11_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix2415 := by
  have h12 : allH [] run_root_1 suffix2415 = some suffix2415 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_9.v).add T3_2.v).add v.v) T1_5 T2_9 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_2.v).add T4_0.v).add v.v) T1_5 T2_9 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_2_0_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.l T4_0.l T5_8.l suffix2416 = some suffix2416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.l T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2416
  | decide +kernel

theorem ok_root_2_0_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.l T4_0.l T5_8.r suffix2416 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.l T4_0.l T5_8.r ([0, 1, 3942508898822266886, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.l T4_0.r T5_8.l suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.l T4_0.r T5_8.r suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.l T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.r T4_0.l T5_8.l suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.r T4_0.l T5_8.r suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.r T4_0.r T5_8.l suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_2.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.r T4_0.r T5_8.r suffix2420 = some suffix2420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_2.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_2.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2420
  | decide +kernel

theorem ok_root_2_0_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.l T4_0.l T5_8.l suffix2420 = some suffix2421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.l T4_0.l T5_8.l ([2462499538571829254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2421
  | decide +kernel

theorem ok_root_2_0_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.l T4_0.l T5_8.r suffix2421 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.l T4_0.l T5_8.r ([0, 3182508913078521862, 3101513723867348998, 0, 1, 3780915539834023942, 1, 1, 3574400395659489286, 3682487035882803206, 1, 3299250376692166662, 3951937469558546438, 4131914655303139334, 1, 3608934629527814150, 1, 4527931728472834054, 1, 3826627933625004038, 3970743448184975366, 3344206752829079558, 3398127146702626822, 4258542051266912262, 4447605455150043142, 1, 3942727831688527878, 2704318150817521670, 4041965275465818118, 2759877465745022982, 3021077903648952326, 2173956996403724294, 2101653593128353798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_2_0_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.l T4_0.r T5_8.l suffix2454 = some suffix2454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2454
  | decide +kernel

theorem ok_root_2_0_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.l T4_0.r T5_8.r suffix2454 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.l T4_0.r T5_8.r ([0, 1542776552899485702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_2_0_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.r T4_0.l T5_8.l suffix2456 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_2_0_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.r T4_0.l T5_8.r suffix2456 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_2_0_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.r T4_0.r T5_8.l suffix2456 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_2.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_2_0_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.r T4_0.r T5_8.r suffix2456 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_2.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_2.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_2_0_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_2.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_2.l T4_0.l T5_8.l suffix2456 = some suffix2457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_2.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_2.l T4_0.l T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2457
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_09
