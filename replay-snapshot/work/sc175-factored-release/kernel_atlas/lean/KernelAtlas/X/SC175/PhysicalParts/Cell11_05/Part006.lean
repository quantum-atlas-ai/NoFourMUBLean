import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_05.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix5829 = some suffix5839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_8 ([0, 274727453152185010, 0, 5514409605904730, 5923281927543034, 6556252321667546, 5197707978700658, 5791027796085066, 6213200747317362, 6150997670902002] ++ tail) = some tail from by
      intro tail
      rfl) suffix5839
  | decide +kernel

theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix5839 = some suffix5839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5839
  | decide +kernel

theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix5839 = some suffix5839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5839
  | decide +kernel

theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix5839 = some suffix5839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5839
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix4033 = some suffix5839 := by
  have h12 : allH [] run_root_9_6 suffix5839 = some suffix5839 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

theorem ok_root_9_7 : run_root_9 T4_7 suffix5839 = some suffix5901 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([9, 2984837704760595562, 0, 2075398572843709882, 13, 0, 278735335498708578, 7443352684558442, 7939400410937042, 7320242035423306, 0, 13, 405284518291831346, 2075539309970868330, 8827366142761466, 2093342601903819434, 13, 1724240946598218458, 1201238450569615010, 13, 674488912655152738, 13, 2110772061309593626, 0, 7733802901723674, 7619548475128266, 8501987385335142, 8185925527305246, 7329569379072746, 7214628370831346, 628788879817701786, 61537937665292642, 6801615599606130, 0, 8458377297992050, 1283099289491106538, 260245922766648874, 1786697606226667482, 1381545163745163130, 0, 21, 7983950730558266, 21, 7830234119363194, 7258703400548314, 21, 7530433314732258, 6924829671577890, 7521967959136370, 21, 755738347057443838, 8088359117255746, 7346398663284530, 2020515351077300098, 6931535496018282, 1444256909253269242, 7204987221670018, 7415827057031594, 0, 6616975273749218, 21, 6687155500755338] ++ tail) = some tail from by
      intro tail
      rfl) suffix5901
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix5901 = some suffix5912 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0, 3254862286782052338, 3165243334968711370, 3444101431952897786, 3237056395043198114, 3147282108154378010, 0, 3381838287562674870, 1363750666487839082, 7469766934284618] ++ tail) = some tail from by
      intro tail
      rfl) suffix5912
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix5912 = some suffix5918 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([1715198562078727050, 0, 2471156787105135250, 2489267942528965114, 0, 2687399938416023570] ++ tail) = some tail from by
      intro tail
      rfl) suffix5918
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix5918 = some suffix5919 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([2164683314855381786] ++ tail) = some tail from by
      intro tail
      rfl) suffix5919
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix5919 = some suffix5919 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5919
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4023 = some suffix5919 := by
  have h12 : allH [] run_root_9 suffix5919 = some suffix5919 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix5919 = some suffix5961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3270032121407246334, 3280502899705613750, 6468146283417206, 762021656084590590, 1, 3932466295689190926, 3352035249566522130, 0, 0, 1138458627436573094, 187364503721964110, 0, 0, 21, 6660939931300534, 21, 21, 1007711409107702126, 7135301486319082, 0, 21, 21, 2921387422752216394, 0, 0, 44046443827517482, 7267225193851154, 809407691820963458, 7284465473861674, 7328282704943386, 0, 21, 0, 2300421858550593634, 0, 7548034484574426, 21, 0, 0, 1070634060653755502, 1, 2443581036394163170] ++ tail) = some tail from by
      intro tail
      rfl) suffix5961
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix5961 = some suffix5971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1, 1834985042616705022, 1218516532867374846, 1, 1, 3924307670294600698, 1, 2101465794103536710, 520686524422914046, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5971
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_5.v) T1_11 T2_5 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
