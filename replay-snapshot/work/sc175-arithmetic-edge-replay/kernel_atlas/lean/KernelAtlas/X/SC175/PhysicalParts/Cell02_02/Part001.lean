import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_02.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_4_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_4.l suffix1310 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_4.l ([3717519531042476030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_7_4_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_4.r suffix1311 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_4.r ([0, 3878414129142845438, 3941060187014344702, 4247550663786069830, 4356141937291177982, 0, 863, 863, 4607556531942882950, 4607459869442506310, 863, 863, 863, 863, 4454214439846698918, 4445066649132515214, 4607600332170378854, 4607494882150137398, 863, 863, 13, 863, 863, 863, 4238349898945584846, 4265257224809979566, 863, 863, 863, 863, 1231, 4039857637468438510, 4382368046530477878, 4391252203562172182, 863, 863, 4383027187259366462, 863, 4374270676638596326, 3743393667888123902, 3779018128012169214, 4319537219341926398, 3744004223867194990, 0, 4544215788830851070, 1115, 13, 4607521090174819886, 4157943963232754666, 1115, 13, 13, 1115, 1115, 13, 13, 1115, 1115, 1115, 1115, 1115, 4544391736402329526, 995, 1115, 1115, 4203028337950956506, 1115, 1115, 1115, 13, 1115, 1115, 1115, 1115, 1115, 13, 3843127396210334758, 3414790336640495614, 3423454797412863998, 9, 3680414556064788182, 0, 1231, 1231, 1231, 1231, 1231, 995, 995, 1231, 1231, 1231, 995, 995, 1231, 1231, 995, 995, 1231, 995, 0, 995, 543, 995, 995, 863, 863, 863, 863, 995, 995, 995, 995, 863, 863, 995, 863, 543, 543, 995, 543, 863, 543, 995, 543, 995, 543, 995, 543, 995, 543, 995, 995, 4266342906642354134, 4329147277109087934, 3216715129809096702, 3198371178391998462, 3689610085575405566, 3734325243404996606, 3120000588366483374, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 3789198549391781598, 3978059462537658046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_7_4_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.l suffix1486 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.l ([3299204011500118014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_7_4_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.l suffix1488 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.l ([3443425324329606146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_7_4_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.r suffix1489 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.r ([0, 863, 343, 863, 863, 863, 863, 863, 863, 3284506566048357554, 343, 863, 343, 3266949521577351870, 343, 863, 343, 863, 863, 863, 863, 863, 863, 863, 863, 1343844652825976550, 343, 863, 343, 5, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_7_4_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.l suffix1522 = some suffix1545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.l ([0, 863, 863, 863, 863, 863, 3798328894665968662, 863, 13, 863, 863, 863, 1231, 863, 863, 863, 863, 1231, 863, 1231, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1545
  | decide +kernel

theorem ok_root_7_4_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.r suffix1545 = some suffix1578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 343, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1578
  | decide +kernel

theorem ok_root_7_4_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.l suffix1578 = some suffix1579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.l ([2525742331928254314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1579
  | decide +kernel

theorem ok_root_7_4_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.r suffix1579 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.r ([0, 863, 863, 863, 863, 863, 5, 1436549552713929206, 863, 863, 863, 863, 863, 863, 863, 5, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_7_4_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.l suffix1598 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.l ([3174338455665952098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_7_4_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.r suffix1599 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

theorem ok_root_7_4_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.l suffix1623 = some suffix1624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.l ([2587319092365295614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1624
  | decide +kernel

theorem ok_root_7_4_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.r suffix1624 = some suffix1657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.r ([0, 2851892352220478962, 343, 3680588884481154770, 343, 2879450571788643218, 343, 2580250333675361562, 343, 2392564729698151810, 343, 2887995125756759582, 343, 1444241718034569842, 343, 2480863278349321818, 343, 1244738961151106926, 343, 1231, 343, 1160515757314939234, 343, 2916169659780701158, 343, 1163647650805850110, 343, 1115, 343, 1079477223515232706, 343, 1301141792221042474, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix1657
  | decide +kernel

theorem ok_root_7_4_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.l suffix1657 = some suffix1658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.l ([3497621261810166886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1658
  | decide +kernel

theorem ok_root_7_4_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.r suffix1658 = some suffix1691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.r ([0, 3951328138500078746, 343, 3726429630604876026, 863, 3992326728453741230, 343, 863, 863, 1115, 343, 1115, 343, 3370645262196112182, 343, 13, 1115, 1115, 343, 863, 863, 863, 343, 863, 863, 1115, 343, 1115, 1115, 3006328681452117134, 343, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix1691
  | decide +kernel

theorem ok_root_7_4_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.l suffix1691 = some suffix1692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.l ([2309753542237231338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1692
  | decide +kernel

theorem ok_root_7_4_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.r suffix1692 = some suffix1703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.r ([0, 1373516552548405862, 2229278164672397542, 2139197599370354694, 343, 5, 1607782365382988270, 1562746506548359454, 5, 1589767786468217414, 1526717546295570830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1703
  | decide +kernel

theorem ok_root_7_4_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.l suffix1703 = some suffix1704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.l ([2849753826860853010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1704
  | decide +kernel

theorem ok_root_7_4_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.r suffix1704 = some suffix1727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.r ([0, 2823435917017210982, 863, 13, 863, 2490082330868318214, 863, 2760288765110149430, 2679373608603926534, 13, 2985134494625497382, 2310342811944820766, 863, 863, 863, 863, 863, 2283321050946773126, 2193205335590395910, 2814243999691686166, 2742318441647431686, 2166025734359638022, 2517086207639502854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1727
  | decide +kernel

theorem ok_root_7_4_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.l suffix1727 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.l ([2011255740324388030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_7_4_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.r suffix1728 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 1231, 1231, 863, 863, 5, 863, 863, 1231, 863, 863, 863, 1231, 1231, 1231, 863, 1231, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

theorem ok_root_7_4_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.l suffix1753 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.l ([0, 1231, 863, 863, 863, 863, 1231, 1231, 1231, 1231, 1231, 863, 1231, 1231, 1231, 1231, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_7_4_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.r suffix1771 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_7_4_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.l suffix1804 = some suffix1804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1804
  | decide +kernel

theorem ok_root_7_4_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.r suffix1804 = some suffix1805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.r ([1751124415791240610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1805
  | decide +kernel

theorem ok_root_7_4_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.l suffix1805 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.l ([2499494253864973602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_7_4_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.r suffix1806 = some suffix1828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.r ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1828
  | decide +kernel

theorem ok_root_7_4_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.l suffix1828 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.l ([1678050562861440518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_7_4_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.r suffix1829 = some suffix1860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.r ([0, 1231, 871283583505931662, 1231, 1115, 5, 854297778937927906, 1231, 1231, 871397657912810958, 781202717614808558, 1115, 343, 5, 764252114577791282, 908889944750036978, 1115, 1231, 1231, 1231, 1231, 5, 1231, 1231, 5, 592394632566938798, 1231, 1115, 5, 1231, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1860
  | decide +kernel

theorem ok_root_7_4_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.l suffix1860 = some suffix1861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.l ([2453028341356584958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1861
  | decide +kernel

theorem ok_root_7_4_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.r suffix1861 = some suffix1894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.r ([0, 1115, 863, 1115, 863, 1231, 863, 863, 863, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1231, 1115, 1115, 863, 1231, 863, 1231, 863, 1115, 1115, 1115, 1115, 1231, 1115, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix1894
  | decide +kernel

theorem ok_root_7_4_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.l suffix1894 = some suffix1895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1895
  | decide +kernel

theorem ok_root_7_4_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.r suffix1895 = some suffix1896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.r ([1399984056162064042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1896
  | decide +kernel

theorem ok_root_7_4_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.l suffix1896 = some suffix1897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.l ([2175234410830755538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1897
  | decide +kernel

theorem ok_root_7_4_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.r suffix1897 = some suffix1922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.r ([0, 1231, 863, 863, 863, 863, 863, 1670832425142337918, 1616789375626076398, 1231, 1115, 1760878158159339526, 2192950575109062662, 1231, 863, 1231, 863, 5, 863, 1231, 1231, 1231, 1115, 5, 1231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1922
  | decide +kernel

theorem ok_root_7_4_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.r suffix1487 = some suffix1922 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.r suffix1488 = some suffix1922
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_7_4_4_b21_b0
            · exact ok_root_7_4_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
            · exact ok_root_7_4_4_b21_b2
            · exact ok_root_7_4_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
            · exact ok_root_7_4_4_b21_b4
            · exact ok_root_7_4_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_7_4_4_b21_b6
            · exact ok_root_7_4_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_7_4_4_b21_b8
            · exact ok_root_7_4_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
            · exact ok_root_7_4_4_b21_b10
            · exact ok_root_7_4_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
            · exact ok_root_7_4_4_b21_b12
            · exact ok_root_7_4_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_7_4_4_b21_b14
            · exact ok_root_7_4_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_7_4_4_b21_b16
            · exact ok_root_7_4_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_7_4_4_b21_b18
            · exact ok_root_7_4_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_7_4_4_b21_b20
            · exact ok_root_7_4_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_7_4_4_b21_b22
            · exact ok_root_7_4_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_7_4_4_b21_b24
            · exact ok_root_7_4_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_7_4_4_b21_b26
            · exact ok_root_7_4_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
            · exact ok_root_7_4_4_b21_b28
            · exact ok_root_7_4_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
            · exact ok_root_7_4_4_b21_b30
            · exact ok_root_7_4_4_b21_b31

theorem ok_root_7_4_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_4.l suffix1922 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_4.l ([3380294574187089254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_7_4_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_4.r suffix1923 = some suffix2163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_4.r ([0, 3654776656903989818, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 3735797469757204506, 3300140177789706910, 3308034670220216922, 0, 13, 863, 13, 13, 13, 863, 863, 13, 1115, 13, 13, 1231, 863, 13, 863, 863, 863, 13, 863, 1115, 1115, 13, 1115, 13, 1115, 1115, 3425084280050354346, 13, 3029717491844056226, 13, 0, 863, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 543, 863, 863, 863, 863, 863, 863, 863, 863, 1231, 863, 863, 863, 863, 863, 3744919017843362450, 0, 863, 863, 3996584035319290026, 863, 4041593643372722194, 863, 863, 863, 1231, 995, 4149627257686939794, 1231, 863, 3727089338160288946, 3129355235782894810, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 3372206567778108094, 0, 1231, 1231, 1231, 1231, 13, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 0, 1115, 863, 1231, 863, 863, 863, 1231, 863, 1115, 1115, 1115, 1115, 1115, 1115, 13, 1115, 1231, 863, 995, 995, 1231, 863, 1231, 863, 1115, 995, 995, 995, 1115, 1115, 1231, 1115, 3326119437255854730, 0, 13, 3888576809300916226, 13, 13, 863, 13, 13, 1115, 13, 13, 995, 995, 995, 1231, 1231, 3619002947136918810, 995, 995, 995, 995, 1231, 1115, 13, 2795763407785920146, 0, 863, 863, 13, 863, 863, 863, 13, 863, 13, 13, 2535030237438369798, 13, 1231, 863, 1231, 863, 863, 863, 1231, 1115, 1231, 1115, 1231, 1231, 3047714298058491090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2163
  | decide +kernel

theorem ok_root_7_4_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_4.l suffix2163 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_4.l ([2677232282331484158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_7_4_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_4.r suffix2164 = some suffix2245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_4.r ([0, 1, 2630610261238476798, 3108421730618822654, 3081004643625840638, 2550384765171036158, 1653376178932092926, 3135921886985302014, 0, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 13, 2964490372176482302, 1, 2054572185314947070, 1, 2477901135443128318, 1848237318386679806, 1104799753831555070, 2388668294159241214, 0, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 995, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1, 1649815052201644030, 2289659089134497790, 2136246752865202174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2245
  | decide +kernel

theorem ok_root_7_4_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_4.l suffix2245 = some suffix2246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_4.l ([2992694735130365502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2246
  | decide +kernel

theorem ok_root_7_4_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_4.r suffix2246 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_4.r ([0, 3608381989824745470, 3617002452977315838, 13, 3464701882552610190, 13, 13, 3036676298818064382, 3000317944613285886, 3545287923428405246, 3073214290462060542, 0, 1115, 995, 995, 995, 1115, 1115, 1115, 995, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 1115, 995, 995, 995, 1115, 1115, 1115, 995, 13, 3415417373105966462, 2847300711348727806, 13, 2802857455475249054, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_7_4_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_4.l suffix2295 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_4.l ([2731793820827820030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_7_4_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_4.r suffix2296 = some suffix2382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_4.r ([0, 2389160296603926526, 0, 2811531373965979646, 343, 343, 343, 1115, 343, 1238170167272323042, 343, 1115, 2902737092396108894, 0, 1115, 343, 1115, 1115, 13, 343, 13, 1115, 1115, 1115, 1115, 343, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1868435868973741994, 13, 2570574630630614530, 2704446767606402042, 1389872491081506710, 1208923209513516570, 2137661717810724742, 0, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1080342419720902674, 2012656042811242634, 1706754599665227170, 979833767516667902, 2101456998931746478, 1741177825170640574, 1697377680759195610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2382
  | decide +kernel

theorem ok_root_7_4_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_4.l suffix2382 = some suffix2383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_4.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2383
  | decide +kernel

theorem ok_root_7_4_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_4.r suffix2383 = some suffix2429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_4.r ([0, 13, 3091861888366627218, 13, 13, 13, 2794870603539155874, 0, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 995, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 13, 3064945843584502162, 13, 2498587405236389282, 13, 13, 2551641039540890370, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2429
  | decide +kernel

theorem ok_root_7_4_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_4.v) T1_2 T2_2 T3_7 T4_4 T5_4 suffix590 = some suffix2429 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_2 T3_7 T4_4 T5_4 suffix591 = some suffix2429
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix877)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_7_4_4_b0
            · exact ok_root_7_4_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
            · exact ok_root_7_4_4_b2
            · exact ok_root_7_4_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
            · exact ok_root_7_4_4_b4
            · exact ok_root_7_4_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_7_4_4_b6
            · exact ok_root_7_4_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_7_4_4_b8
            · exact ok_root_7_4_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
            · exact ok_root_7_4_4_b10
            · exact ok_root_7_4_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
            · exact ok_root_7_4_4_b12
            · exact ok_root_7_4_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
            · exact ok_root_7_4_4_b14
            · exact ok_root_7_4_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2163)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_7_4_4_b16
            · exact ok_root_7_4_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_7_4_4_b18
            · exact ok_root_7_4_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_7_4_4_b20
            · exact ok_root_7_4_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_7_4_4_b22
            · exact ok_root_7_4_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_7_4_4_b24
            · exact ok_root_7_4_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
            · exact ok_root_7_4_4_b26
            · exact ok_root_7_4_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
            · exact ok_root_7_4_4_b28
            · exact ok_root_7_4_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
            · exact ok_root_7_4_4_b30
            · exact ok_root_7_4_4_b31

theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_5.l suffix2430 = some suffix2567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_5.l ([0, 3431749497316109654, 4201863792133651654, 17, 4075762564757478806, 3143519653366853262, 17, 3571361007813709446, 17, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 47, 343, 343, 343, 343, 343, 0, 863, 343, 4228885371866947190, 343, 343, 863, 863, 343, 343, 4183849298392866454, 343, 343, 4445637777517616082, 343, 343, 343, 863, 863, 343, 343, 863, 863, 343, 343, 4021720033862754046, 343, 343, 343, 343, 343, 0, 343, 343, 47, 17, 343, 47, 863, 17, 343, 343, 343, 343, 343, 343, 17, 3481288706313907918, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 17, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix2567
  | decide +kernel

theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_5.r suffix2567 = some suffix2570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_5.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2570
  | decide +kernel

theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_5.l suffix2570 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_5.l ([0, 4156828125838368422, 4607679523498597398, 4607293036638861906, 4084770106934296310, 4085622486802496518, 4517150014228642706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_5.r suffix2577 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_5.l suffix2578 = some suffix2811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_5.l ([0, 4327964853347740058, 17, 4158396963310917098, 4464202328727089534, 4337631847553291382, 3317956964925702150, 4003705031871933442, 3681120956034725818, 0, 343, 343, 343, 343, 343, 343, 863, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 863, 343, 863, 863, 863, 863, 863, 863, 343, 343, 863, 343, 343, 343, 863, 863, 343, 343, 863, 863, 863, 343, 863, 863, 343, 343, 343, 343, 343, 343, 863, 343, 0, 343, 3443846707982659590, 343, 343, 343, 343, 863, 4302653008690279334, 343, 343, 863, 863, 343, 343, 343, 343, 343, 343, 343, 343, 0, 4189224496794400150, 863, 4607821655863219082, 4189294315783210410, 343, 863, 3630827075562943754, 863, 863, 863, 863, 343, 343, 343, 343, 2417919548677210118, 2363788563941785606, 0, 3391934264346035246, 863, 3756422304529863154, 343, 343, 343, 0, 863, 863, 3066173088487833606, 2921987866633224198, 863, 863, 863, 863, 863, 863, 863, 343, 863, 863, 863, 863, 863, 4607878654278582554, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 343, 3398625632701313934, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 0, 343, 3842837720835229006, 3392047372310934498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2811
  | decide +kernel

theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_5.r suffix2811 = some suffix2818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_5.r ([0, 3206571145284124878, 3460332153835163654, 2371780913737711622, 2597118674886721542, 3617477916599775246, 2525148732675727366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2818
  | decide +kernel

theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_5.l suffix2818 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_5.l ([0, 3843778308042085786, 4140954311041200590, 3372136199210623046, 3020667171151626246, 3483516726240392954, 3636551152817345682, 3137759902436295334, 3056840519753691142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_5.r suffix2827 = some suffix2828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_5.r ([3878194349665677642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2828
  | decide +kernel

theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_5.l suffix2828 = some suffix2831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_5.l ([0, 2999403572696936342, 3769517566942338958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2831
  | decide +kernel

theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_5.r suffix2831 = some suffix2831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2831
  | decide +kernel

theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_5.l suffix2831 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_5.l ([3536130556610726990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_5.r suffix2832 = some suffix2832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2832
  | decide +kernel

theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_5.l suffix2832 = some suffix2838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_5.l ([0, 3251770556707532798, 2936875195071686762, 3343078305551456082, 2831559108512523206, 2723705917394558982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2838
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
