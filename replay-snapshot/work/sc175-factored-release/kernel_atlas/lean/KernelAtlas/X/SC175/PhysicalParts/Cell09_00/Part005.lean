import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_00.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_6_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_10.l suffix6617 = some suffix6617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6617
  | decide +kernel

theorem ok_root_7_6_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_10.r suffix6617 = some suffix6626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.l T4_6.r T5_10.r ([0, 17, 0, 575, 575, 575, 575, 575, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6626
  | decide +kernel

theorem ok_root_7_6_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.l suffix6626 = some suffix6633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.l ([0, 2648123617219300718, 2711636029678358526, 627578314902264934, 284996343800266046, 2054010208864939794, 1142720270091160878] ++ tail) = some tail from by
      intro tail
      rfl) suffix6633
  | decide +kernel

theorem ok_root_7_6_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix6634 = some suffix6653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l ([0, 17, 435, 17, 3760552122485874686, 4385507857471234046, 4241256158410891230, 435, 435, 17, 435, 879, 435, 3058008172903309310, 879, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6653
  | decide +kernel

theorem ok_root_7_6_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix6653 = some suffix6678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 4502548602995875478, 4493497432184724886, 4340317758437932662, 4376346555708505502, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6678
  | decide +kernel

theorem ok_root_7_6_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix6678 = some suffix6681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l ([0, 3251604893934800718, 3026886921971417086] ++ tail) = some tail from by
      intro tail
      rfl) suffix6681
  | decide +kernel

theorem ok_root_7_6_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix6681 = some suffix6694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 4563545009056316066, 4510117539724655250, 3418902034711932926, 435, 3520886926193057654, 3799986958215339550, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6694
  | decide +kernel

theorem ok_root_7_6_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix6694 = some suffix6701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l ([0, 1796274027499539862, 879, 1769305094624325070, 2138767046238367398, 1967577750128250358, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6701
  | decide +kernel

theorem ok_root_7_6_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix6701 = some suffix6702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r ([3950973659401781246] ++ tail) = some tail from by
      intro tail
      rfl) suffix6702
  | decide +kernel

theorem ok_root_7_6_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix6702 = some suffix6704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6704
  | decide +kernel

theorem ok_root_7_6_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix6704 = some suffix6705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r ([2787020672580612094] ++ tail) = some tail from by
      intro tail
      rfl) suffix6705
  | decide +kernel

theorem ok_root_7_6_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix6705 = some suffix6730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l ([0, 435, 435, 435, 435, 879, 435, 879, 435, 435, 435, 435, 435, 879, 435, 879, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6730
  | decide +kernel

theorem ok_root_7_6_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix6730 = some suffix6763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6763
  | decide +kernel

theorem ok_root_7_6_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix6763 = some suffix6784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l ([0, 17, 435, 987, 2368975022190272510, 879, 987, 5949866979047378, 435, 987, 987, 1909533548364500794, 435, 987, 987, 435, 435, 435, 435, 435, 2278933244688109566] ++ tail) = some tail from by
      intro tail
      rfl) suffix6784
  | decide +kernel

theorem ok_root_7_6_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix6784 = some suffix6817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 987, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6817
  | decide +kernel

theorem ok_root_7_6_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix6817 = some suffix6838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l ([0, 879, 879, 1354859949064482046, 879, 879, 1436012634567814390, 1634232427614301550, 879, 879, 879, 879, 879, 9, 879, 9, 1697221198206766470, 435, 435, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6838
  | decide +kernel

theorem ok_root_7_6_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix6838 = some suffix6871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 879, 879, 879, 879, 435, 435, 435, 435, 879, 879, 879, 879, 435, 435, 435, 435, 9, 9, 1895520147500494302, 2156851813491977846, 435, 435, 435, 435, 9, 435, 9, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6871
  | decide +kernel

theorem ok_root_7_6_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix6871 = some suffix6886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l ([0, 1318875055201242406, 1616226704938790350, 1580250572808842766, 1, 999023033872592014, 879, 945006175083646118, 987, 1363955057709780238, 1336977388871077150, 1679250668493270454, 1318839913778842886, 1282846223822597422, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6886
  | decide +kernel

theorem ok_root_7_6_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix6886 = some suffix6918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r ([0, 879, 435, 1976742858150588142, 2490398978002382846, 1859570438009277982, 2156948458845998806, 1, 1, 435, 435, 987, 435, 879, 879, 1544221938998619550, 1814552008151838270, 435, 435, 2012727648934702790, 435, 1, 2147906083809193630, 1, 435, 435, 435, 435, 1616218003335056750, 435, 1598247516571233670, 1841547200457166366] ++ tail) = some tail from by
      intro tail
      rfl) suffix6918
  | decide +kernel

theorem ok_root_7_6_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l suffix6918 = some suffix6919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.l ([3752906839816433662] ++ tail) = some tail from by
      intro tail
      rfl) suffix6919
  | decide +kernel

theorem ok_root_7_6_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r suffix6919 = some suffix6920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.l T5_10.r.r ([4537350241528459086] ++ tail) = some tail from by
      intro tail
      rfl) suffix6920
  | decide +kernel

theorem ok_root_7_6_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l suffix6920 = some suffix6920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6920
  | decide +kernel

theorem ok_root_7_6_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r suffix6920 = some suffix6920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.l T4_6.l.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6920
  | decide +kernel

theorem ok_root_7_6_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l suffix6920 = some suffix6920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6920
  | decide +kernel

theorem ok_root_7_6_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r suffix6920 = some suffix6921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.l T5_10.r.r ([2822909238607195862] ++ tail) = some tail from by
      intro tail
      rfl) suffix6921
  | decide +kernel

theorem ok_root_7_6_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l suffix6921 = some suffix6921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6921
  | decide +kernel

theorem ok_root_7_6_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r suffix6921 = some suffix6921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.l T3_7.r.r T4_6.l.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6921
  | decide +kernel

theorem ok_root_7_6_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l suffix6921 = some suffix6922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.l ([3373202885620456562] ++ tail) = some tail from by
      intro tail
      rfl) suffix6922
  | decide +kernel

theorem ok_root_7_6_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r suffix6922 = some suffix6940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6940
  | decide +kernel

theorem ok_root_7_6_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l suffix6940 = some suffix6941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.l ([1524065348284465150] ++ tail) = some tail from by
      intro tail
      rfl) suffix6941
  | decide +kernel

theorem ok_root_7_6_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r suffix6941 = some suffix6950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix6950
  | decide +kernel

theorem ok_root_7_6_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l suffix6950 = some suffix6951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.l ([1885866787596496070] ++ tail) = some tail from by
      intro tail
      rfl) suffix6951
  | decide +kernel

theorem ok_root_7_6_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r suffix6951 = some suffix6952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.l T5_10.r.r ([2237318747337567574] ++ tail) = some tail from by
      intro tail
      rfl) suffix6952
  | decide +kernel

theorem ok_root_7_6_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l suffix6952 = some suffix6953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.l ([1687756533395885446] ++ tail) = some tail from by
      intro tail
      rfl) suffix6953
  | decide +kernel

theorem ok_root_7_6_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r suffix6953 = some suffix6954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.l.r T3_7.r.r T4_6.l.r T5_10.r.r ([2084292721893387870] ++ tail) = some tail from by
      intro tail
      rfl) suffix6954
  | decide +kernel

theorem ok_root_7_6_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.r suffix6633 = some suffix6954 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_0.l T3_7.r T4_6.l T5_10.r suffix6634 = some suffix6954
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
            · exact ok_root_7_6_10_b21_b0
            · exact ok_root_7_6_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6681)
            · exact ok_root_7_6_10_b21_b2
            · exact ok_root_7_6_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
            · exact ok_root_7_6_10_b21_b4
            · exact ok_root_7_6_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6704)
            · exact ok_root_7_6_10_b21_b6
            · exact ok_root_7_6_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6730)
            · exact ok_root_7_6_10_b21_b8
            · exact ok_root_7_6_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
            · exact ok_root_7_6_10_b21_b10
            · exact ok_root_7_6_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_7_6_10_b21_b12
            · exact ok_root_7_6_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6886)
            · exact ok_root_7_6_10_b21_b14
            · exact ok_root_7_6_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6921)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_7_6_10_b21_b16
            · exact ok_root_7_6_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_7_6_10_b21_b18
            · exact ok_root_7_6_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_7_6_10_b21_b20
            · exact ok_root_7_6_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6921)
            · exact ok_root_7_6_10_b21_b22
            · exact ok_root_7_6_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
            · exact ok_root_7_6_10_b21_b24
            · exact ok_root_7_6_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
            · exact ok_root_7_6_10_b21_b26
            · exact ok_root_7_6_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_7_6_10_b21_b28
            · exact ok_root_7_6_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_7_6_10_b21_b30
            · exact ok_root_7_6_10_b21_b31

theorem ok_root_7_6_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_10.l suffix6954 = some suffix6955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_10.l ([1085752237616529406] ++ tail) = some tail from by
      intro tail
      rfl) suffix6955
  | decide +kernel

theorem ok_root_7_6_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_10.r suffix6955 = some suffix6990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.l.v).add T3_7.r.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.l T3_7.r T4_6.r T5_10.r ([0, 3271592457138916694, 663402574023335934, 0, 987, 575, 987, 987, 575, 575, 987, 575, 987, 575, 987, 575, 1486527263674465606, 435, 2315361680347959294, 435, 1947613331295391342, 0, 987, 0, 1, 987, 575, 987, 1, 1535205728902589966, 1940713966642458358, 1, 1543965474111852542, 2425082851930001222, 1895272924888608694] ++ tail) = some tail from by
      intro tail
      rfl) suffix6990
  | decide +kernel

theorem ok_root_7_6_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_10.l suffix6990 = some suffix6991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6991
  | decide +kernel

theorem ok_root_7_6_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_10.r suffix6991 = some suffix7121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.l.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_6.l T5_10.r ([0, 2287836315304010342, 2927347157766496494, 2648123628631982838, 0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 0, 435, 435, 987, 435, 158083107596006366, 435, 0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 2333101173322584070, 1990598710067974534, 392428892285039438, 0, 435, 435, 435, 435, 435, 435, 435, 1180048328666705926, 500691205571211750, 311452060333486662, 435, 435, 435, 435, 435, 131228437669999970, 0, 435, 575, 435, 435, 575, 435, 5, 104198516586295982, 575, 435, 435, 0, 435, 435, 435, 435, 435, 435, 0, 435, 435, 435, 435, 1513745510492533318, 1103864519597225250] ++ tail) = some tail from by
      intro tail
      rfl) suffix7121
  | decide +kernel

theorem ok_root_7_6_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_10.l suffix7121 = some suffix7121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7121
  | decide +kernel

theorem ok_root_7_6_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_10.r suffix7121 = some suffix7136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.l.v).add T4_6.r.v).add T5_10.r.v) T1_9.r T2_0.r T3_7.l T4_6.r T5_10.r ([0, 770122832360085354, 0, 575, 575, 575, 575, 575, 575, 575, 575, 435, 435, 1224984840562940178, 482411511461967402] ++ tail) = some tail from by
      intro tail
      rfl) suffix7136
  | decide +kernel

theorem ok_root_7_6_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.l suffix7136 = some suffix7137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_0.r.v).add T3_7.r.v).add T4_6.l.v).add T5_10.l.v) T1_9.r T2_0.r T3_7.r T4_6.l T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7137
  | decide +kernel

theorem ok_root_7_6_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l suffix7138 = some suffix7158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l ([0, 435, 435, 435, 435, 879, 435, 879, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7158
  | decide +kernel

theorem ok_root_7_6_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r suffix7158 = some suffix7191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7191
  | decide +kernel

theorem ok_root_7_6_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l suffix7191 = some suffix7210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l ([0, 6416051168040898, 435, 987, 7805304237775722, 435, 987, 987, 435, 987, 7682253567310618, 987, 435, 435, 435, 323136039230250070, 435, 435, 7699734059096922] ++ tail) = some tail from by
      intro tail
      rfl) suffix7210
  | decide +kernel

theorem ok_root_7_6_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r suffix7210 = some suffix7243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7243
  | decide +kernel

theorem ok_root_7_6_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l suffix7243 = some suffix7244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l ([1273395294316874798] ++ tail) = some tail from by
      intro tail
      rfl) suffix7244
  | decide +kernel

theorem ok_root_7_6_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r suffix7244 = some suffix7276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 879, 879, 879, 435, 435, 435, 435, 435, 879, 879, 879, 879, 435, 435, 435, 435, 9, 435, 435, 435, 435, 435, 435, 435, 435, 9, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7276
  | decide +kernel

theorem ok_root_7_6_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l suffix7276 = some suffix7277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l ([953696749349530846] ++ tail) = some tail from by
      intro tail
      rfl) suffix7277
  | decide +kernel

theorem ok_root_7_6_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r suffix7277 = some suffix7310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r ([0, 435, 435, 987, 435, 879, 879, 1291888693348658478, 1526163620153560494, 435, 435, 746742470291377318, 435, 879, 879, 1053092600500112590, 1264823175248858430, 435, 435, 435, 435, 1390932709368622342, 435, 1363946244436905238, 435, 435, 435, 435, 435, 9, 435, 1134157342253149374, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7310
  | decide +kernel

theorem ok_root_7_6_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l suffix7310 = some suffix7311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l ([7066995350206850] ++ tail) = some tail from by
      intro tail
      rfl) suffix7311
  | decide +kernel

theorem ok_root_7_6_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r suffix7311 = some suffix7338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 6566031274874562, 6556977634735970, 435, 7656213004344050, 7392244775770682, 7541778105449162, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7338
  | decide +kernel

theorem ok_root_7_6_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l suffix7338 = some suffix7339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l ([6899436327868938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7339
  | decide +kernel

theorem ok_root_7_6_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r suffix7339 = some suffix7370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 575, 435, 435, 435, 575, 435, 6512919952480130, 575, 6468862270232474, 575, 7321824626211354, 7453740041992874, 7260200561293826, 575, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 7409759644039778, 435, 7321755915156026, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7370
  | decide +kernel

theorem ok_root_7_6_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l suffix7370 = some suffix7371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l ([863524048409013178] ++ tail) = some tail from by
      intro tail
      rfl) suffix7371
  | decide +kernel

theorem ok_root_7_6_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r suffix7371 = some suffix7372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r ([1246404603137297354] ++ tail) = some tail from by
      intro tail
      rfl) suffix7372
  | decide +kernel

theorem ok_root_7_6_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l suffix7372 = some suffix7373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l ([467251201536203846] ++ tail) = some tail from by
      intro tail
      rfl) suffix7373
  | decide +kernel

theorem ok_root_7_6_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r suffix7373 = some suffix7374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.l T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r ([863660061433302158] ++ tail) = some tail from by
      intro tail
      rfl) suffix7374
  | decide +kernel

theorem ok_root_7_6_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l suffix7374 = some suffix7375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.l ([2536118845014276466] ++ tail) = some tail from by
      intro tail
      rfl) suffix7375
  | decide +kernel

theorem ok_root_7_6_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r suffix7375 = some suffix7396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7396
  | decide +kernel

theorem ok_root_7_6_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l suffix7396 = some suffix7397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.l ([466274706362539278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7397
  | decide +kernel

theorem ok_root_7_6_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r suffix7397 = some suffix7414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7414
  | decide +kernel

theorem ok_root_7_6_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l suffix7414 = some suffix7415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7415
  | decide +kernel

theorem ok_root_7_6_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r suffix7415 = some suffix7428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7428
  | decide +kernel

theorem ok_root_7_6_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l suffix7428 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.l ([1264392192461081774] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_7_6_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r suffix7429 = some suffix7448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.l.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.l T3_7.r.r T4_6.l.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7448
  | decide +kernel

theorem ok_root_7_6_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l suffix7448 = some suffix7448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7448
  | decide +kernel

theorem ok_root_7_6_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r suffix7448 = some suffix7454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.l T5_10.r.r ([0, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7454
  | decide +kernel

theorem ok_root_7_6_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l suffix7454 = some suffix7454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7454
  | decide +kernel

theorem ok_root_7_6_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r suffix7454 = some suffix7461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.l T4_6.l.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix7461
  | decide +kernel

theorem ok_root_7_6_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l suffix7461 = some suffix7461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7461
  | decide +kernel

theorem ok_root_7_6_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r suffix7461 = some suffix7462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.l T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7462
  | decide +kernel

theorem ok_root_7_6_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l suffix7462 = some suffix7462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7462
  | decide +kernel

theorem ok_root_7_6_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r suffix7462 = some suffix7463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_0.r.r.v).add T3_7.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_9.r.r T2_0.r.r T3_7.r.r T4_6.l.r T5_10.r.r ([1174346708451839086] ++ tail) = some tail from by
      intro tail
      rfl) suffix7463
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
