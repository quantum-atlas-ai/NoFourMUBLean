import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_11.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_8.l T5_3.l suffix2835 = some suffix2838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_8.l T5_3.l ([0, 1209211607988071298, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2838
  | decide +kernel

theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_8.l T5_3.r suffix2838 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_8.l T5_3.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_8.r T5_3.l suffix2839 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_8.r T5_3.r suffix2839 = some suffix2839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2839
  | decide +kernel

theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_8.l T5_3.l suffix2839 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_8.l T5_3.l ([0, 1838854028363344762, 1713517897561581818, 1271708338821688558, 1272297212913363538, 2774692355916139050, 2280303308317853682, 2162563446600150018, 1766998701482052066, 2666561984050547370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_8.l T5_3.r suffix2849 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_8.l T5_3.r ([2020096717599164306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_8.r T5_3.l suffix2850 = some suffix2851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_2.r T4_8.r T5_3.l ([1533321737714166722] ++ tail) = some tail from by
      intro tail
      rfl) suffix2851
  | decide +kernel

theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_8.r T5_3.r suffix2851 = some suffix2852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_2.r T4_8.r T5_3.r ([1416728983028582666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2852
  | decide +kernel

theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_8.l T5_3.l suffix2852 = some suffix2863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_8.l T5_3.l ([0, 700779624370236322, 9, 142544574377127134, 9, 223802503759530978, 9, 7673710977363038, 250876895261879050, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2863
  | decide +kernel

theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_8.l T5_3.r suffix2863 = some suffix2864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_8.l T5_3.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2864
  | decide +kernel

theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_8.r T5_3.l suffix2864 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.l T4_8.r T5_3.l ([7770665443322770] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_8.r T5_3.r suffix2865 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_8_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l suffix2866 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l ([0, 1011, 1011, 1011, 1011, 1011, 7, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_2_8_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r suffix2898 = some suffix2899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r ([1326577610895919418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2899
  | decide +kernel

theorem ok_root_2_8_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l suffix2899 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l ([430203659748576662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_2_8_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r suffix2900 = some suffix2901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r ([871837339862518402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2901
  | decide +kernel

theorem ok_root_2_8_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l suffix2901 = some suffix2934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l ([0, 1011, 7, 1011, 7, 3053466932433709586, 7, 755, 7, 1011, 7, 1011, 1011, 1011, 7, 1011, 7, 1011, 1011, 1928429042183146558, 1011, 2828462872644872778, 2540760261471193354, 2486365222925536146, 2216633029804624482, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix2934
  | decide +kernel

theorem ok_root_2_8_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r suffix2934 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 1011, 7, 9, 9, 7, 2054956295671114058, 7, 1011, 1011, 1011, 1011, 1011, 7, 1011, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_2_8_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l suffix2966 = some suffix2995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l ([0, 755, 755, 755, 755, 755, 755, 755, 755, 1011, 755, 627711184896987062, 755, 755, 755, 755, 755, 1631341000483638582, 1415577236134022158, 13, 755, 1011, 1011, 906793624062725798, 736017477458455902, 1802328252901592342, 1568576478271302602, 1505249007311867414, 755] ++ tail) = some tail from by
      intro tail
      rfl) suffix2995
  | decide +kernel

theorem ok_root_2_8_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r suffix2995 = some suffix3020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r ([0, 7, 7, 755, 7, 7, 755, 755, 755, 7, 755, 755, 7, 7, 755, 755, 13, 755, 1011, 9, 898437008629312434, 755, 755, 755, 755] ++ tail) = some tail from by
      intro tail
      rfl) suffix3020
  | decide +kernel

theorem ok_root_2_8_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l suffix3020 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l ([0, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 411, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_2_8_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r suffix3053 = some suffix3054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r ([926117720665192850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3054
  | decide +kernel

theorem ok_root_2_8_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l suffix3054 = some suffix3055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l ([7454117813759246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3055
  | decide +kernel

theorem ok_root_2_8_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r suffix3055 = some suffix3056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r ([448850681171749586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3056
  | decide +kernel

theorem ok_root_2_8_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l suffix3056 = some suffix3089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l ([0, 1011, 1011, 1011, 1011, 199, 479, 1011, 479, 199, 199, 199, 1011, 199, 199, 199, 199, 1011, 1011, 1011, 1011, 199, 1011, 1011, 1011, 199, 1011, 1011, 1011, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix3089
  | decide +kernel

theorem ok_root_2_8_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r suffix3089 = some suffix3122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r ([0, 7, 7, 1011, 7, 7, 7, 7, 7, 1011, 1011, 479, 479, 479, 479, 479, 479, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix3122
  | decide +kernel

theorem ok_root_2_8_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l suffix3122 = some suffix3155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l ([0, 1011, 1011, 1011, 1011, 1011, 479, 699671987782385662, 755, 1011, 1011, 1011, 1011, 1011, 479, 159916979419033598, 479, 1011, 1011, 330790268370112334, 1011, 1011, 1011, 987752864389967550, 826010305260866886, 1011, 1011, 1011, 1011, 1011, 1011, 312749481690476446, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix3155
  | decide +kernel

theorem ok_root_2_8_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r suffix3155 = some suffix3188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r ([0, 1011, 1011, 755, 755, 479, 7, 479, 479, 479, 479, 1011, 1011, 479, 479, 479, 479, 1011, 1011, 1011, 1011, 1011, 1011, 755, 755, 1011, 1011, 1011, 1011, 1011, 479, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix3188
  | decide +kernel

theorem ok_root_2_8_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l suffix3188 = some suffix3189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.l ([1452071753511291682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3189
  | decide +kernel

theorem ok_root_2_8_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r suffix3189 = some suffix3190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.l T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3190
  | decide +kernel

theorem ok_root_2_8_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l suffix3190 = some suffix3191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.l ([979361090203290710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3191
  | decide +kernel

theorem ok_root_2_8_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r suffix3191 = some suffix3192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_8.l.r T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3192
  | decide +kernel

theorem ok_root_2_8_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l suffix3192 = some suffix3193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.l ([2090655385255480050] ++ tail) = some tail from by
      intro tail
      rfl) suffix3193
  | decide +kernel

theorem ok_root_2_8_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r suffix3193 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.l T5_3.l.r ([1911359664766830834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_2_8_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l suffix3194 = some suffix3195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.l ([1640528519234759758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3195
  | decide +kernel

theorem ok_root_2_8_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r suffix3195 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_2.r.r T4_8.l.r T5_3.l.r ([1533154181939792426] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_2_8_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l suffix3196 = some suffix3197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.l ([979703734104599338] ++ tail) = some tail from by
      intro tail
      rfl) suffix3197
  | decide +kernel

theorem ok_root_2_8_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r suffix3197 = some suffix3198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.l T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3198
  | decide +kernel

theorem ok_root_2_8_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l suffix3198 = some suffix3199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.l ([493482271914536006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3199
  | decide +kernel

theorem ok_root_2_8_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r suffix3199 = some suffix3200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.l T4_8.l.r T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3200
  | decide +kernel

theorem ok_root_2_8_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l suffix3200 = some suffix3201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.l ([1469971888710912722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3201
  | decide +kernel

theorem ok_root_2_8_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r suffix3201 = some suffix3202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.l T5_3.l.r ([1524480924982515994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3202
  | decide +kernel

theorem ok_root_2_8_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l suffix3202 = some suffix3203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.l ([889139753053039774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3203
  | decide +kernel

theorem ok_root_2_8_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r suffix3203 = some suffix3204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_2.r.r T4_8.l.r T5_3.l.r ([1123757452608580170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3204
  | decide +kernel

theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.l suffix2865 = some suffix3204 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.l suffix2866 = some suffix3204
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
            · exact ok_root_2_8_3_b12_b0
            · exact ok_root_2_8_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_2_8_3_b12_b2
            · exact ok_root_2_8_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
            · exact ok_root_2_8_3_b12_b4
            · exact ok_root_2_8_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
            · exact ok_root_2_8_3_b12_b6
            · exact ok_root_2_8_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3053)
            · exact ok_root_2_8_3_b12_b8
            · exact ok_root_2_8_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_2_8_3_b12_b10
            · exact ok_root_2_8_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3089)
            · exact ok_root_2_8_3_b12_b12
            · exact ok_root_2_8_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
            · exact ok_root_2_8_3_b12_b14
            · exact ok_root_2_8_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3189)
            · exact ok_root_2_8_3_b12_b16
            · exact ok_root_2_8_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
            · exact ok_root_2_8_3_b12_b18
            · exact ok_root_2_8_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_2_8_3_b12_b20
            · exact ok_root_2_8_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
            · exact ok_root_2_8_3_b12_b22
            · exact ok_root_2_8_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
            · exact ok_root_2_8_3_b12_b24
            · exact ok_root_2_8_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
            · exact ok_root_2_8_3_b12_b26
            · exact ok_root_2_8_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
            · exact ok_root_2_8_3_b12_b28
            · exact ok_root_2_8_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
            · exact ok_root_2_8_3_b12_b30
            · exact ok_root_2_8_3_b12_b31

theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.r suffix3204 = some suffix3219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_8.l T5_3.r ([0, 9, 9, 1812834437846742826, 1425568970616895634, 9, 9, 1497898977250793322, 9, 1088115529063962842, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3219
  | decide +kernel

theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_8.r T5_3.l suffix3219 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_2.r T4_8.r T5_3.l ([0, 960977557364461046, 727326928895667162, 7453972279438630, 7621200506006490, 6961992398614198, 160409697003359246, 7339975022693558, 393928623890984430, 673529603065375610] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_8.r T5_3.r suffix3229 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_2.r T4_8.r T5_3.r ([601894169953118610] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_8.l T5_3.l suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_8.l T5_3.r suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_8.r T5_3.l suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_8.r T5_3.r suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_8.l T5_3.l suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_8.l T5_3.r suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_8.r T5_3.l suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_2.r T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_8.r T5_3.r suffix3230 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_2.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_2_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_8.l T5_3.l suffix3230 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_8.l T5_3.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_2_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_8.l T5_3.r suffix3231 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_2_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_8.r T5_3.l suffix3231 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_2_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_8.r T5_3.r suffix3231 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_2_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_8.l T5_3.l suffix3231 = some suffix3232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_8.l T5_3.l ([1623304961367362210] ++ tail) = some tail from by
      intro tail
      rfl) suffix3232
  | decide +kernel

theorem ok_root_2_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_8.l T5_3.r suffix3232 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_8.l T5_3.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_2_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_8.r T5_3.l suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.r T3_2.r T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_2_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_8.r T5_3.r suffix3233 = some suffix3233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.r T3_2.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3233
  | decide +kernel

theorem ok_root_2_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_8.v).add T5_3.v) T1_11 T2_11 T3_2 T4_8 T5_3 suffix2834 = some suffix3233 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_11 T3_2 T4_8 T5_3 suffix2835 = some suffix3233
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_2_8_3_b0
            · exact ok_root_2_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
            · exact ok_root_2_8_3_b2
            · exact ok_root_2_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_2_8_3_b4
            · exact ok_root_2_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2851)
            · exact ok_root_2_8_3_b6
            · exact ok_root_2_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
            · exact ok_root_2_8_3_b8
            · exact ok_root_2_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_8_3_b10
            · exact ok_root_2_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_2_8_3_b12
            · exact ok_root_2_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
            · exact ok_root_2_8_3_b14
            · exact ok_root_2_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b16
            · exact ok_root_2_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b18
            · exact ok_root_2_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b20
            · exact ok_root_2_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
            · exact ok_root_2_8_3_b22
            · exact ok_root_2_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
            · exact ok_root_2_8_3_b24
            · exact ok_root_2_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
            · exact ok_root_2_8_3_b26
            · exact ok_root_2_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3232)
            · exact ok_root_2_8_3_b28
            · exact ok_root_2_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
            · exact ok_root_2_8_3_b30
            · exact ok_root_2_8_3_b31

theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix3233 = some suffix3236 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_4 ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3236
  | decide +kernel

theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix3236 = some suffix3237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_5 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3237
  | decide +kernel

theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix3237 = some suffix3238 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_6 ([2579513652397533066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3238
  | decide +kernel

theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix3238 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_7 ([773921238089972690] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix3239 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix3239 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix3239 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix3239 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix2625 = some suffix3239 := by
  have h12 : allH [] run_root_2_8 suffix3239 = some suffix3239 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

theorem ok_root_2_9 : run_root_2 T4_9 suffix3239 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 1191988359634708826] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix3241 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix3241 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix50 = some suffix3241 := by
  have h12 : allH [] run_root_2 suffix3241 = some suffix3241 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add v.v) T1_11 T2_11 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix3241 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix3241 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix3241 = some suffix3243 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([1949808529828911458, 3101981791179201098] ++ tail) = some tail from by
      intro tail
      rfl) suffix3243
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix3243 = some suffix3243 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3243
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
