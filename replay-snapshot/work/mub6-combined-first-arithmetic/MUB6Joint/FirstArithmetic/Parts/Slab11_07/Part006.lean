import MUB6Joint.FirstArithmetic.Parts.Slab11_07.Part005

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_4_10 : run_root_11_4 T5_10 suffix5750 = some suffix5751 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5751
  | decide +kernel

theorem ok_root_11_4_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_11.l suffix5752 = some suffix5759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_11.l ([0, 5, 1612296620113834926, 5, 1076368247034139762, 1936880471262621990, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5759
  | decide +kernel

theorem ok_root_11_4_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_11.r suffix5759 = some suffix5874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_11.r ([0, 382813196428793746, 1351086574442682802, 13, 0, 1459173807875191858, 17, 1540238249156547882, 2098684895167754534, 2126480059625202222, 17, 2287949990773891638, 1693361057310298750, 1657973903012397846, 2414253158964801542, 9, 1981591278314697734, 1846483015387222894, 17, 2675540587028123766, 0, 1919586666023290066, 2053648597449057986, 2224784035558238490, 0, 1022324755471447450, 617185224181274106, 1657331916702569190, 1396123369509115514, 1049345966864619218, 5, 4854064285464650, 5, 905582202114725138, 5, 418842113237022962, 5, 1261014659834238426, 1188958031878583346, 923693847273288842, 1972583907932778638, 2000440533472809398, 1603289012397159794, 1270022374417601914, 2260814154656600678, 2251920790028620134, 562957846501406282, 4942111173809986, 1414137648242455230, 1279679918090113854, 1139418379249743674, 517921373641365546, 5, 1603288119937766342, 0, 869790744987772890, 5746206611794330, 5099642143263378, 1159028170710607442, 2859, 1479337090659879010, 2325151949519438702, 150274673687554298, 592717388199373418, 1497017426613986650, 5336973588580938, 547320468644219842, 1694603823654208898, 13, 2018436841237115126, 13, 0, 1477187802078967714, 5, 1022324290964937066, 5, 5, 17, 1738396580361705146, 17, 2522022366234186566, 17, 17, 5, 1215979109041723634, 5, 2080669602328491394, 5, 1702367713700780426, 5, 0, 1112395734800545946, 1612295224014682426, 364798187756968826, 13, 1103388440012495746, 13, 1423143920261560218, 1613829056617187666, 2648667620902138718, 13, 1963575848799148202, 1855866174738066226, 2963374159221691530, 13, 445862791995710370, 429496248561610318, 2008821831439259122, 13, 1369100671671483314, 969008736409481214, 2494999612780181378, 13, 2693501288900981866, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5874
  | decide +kernel

theorem ok_root_11_4_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_11.l suffix5874 = some suffix5874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5874
  | decide +kernel

theorem ok_root_11_4_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_11.r suffix5874 = some suffix5874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5874
  | decide +kernel

theorem ok_root_11_4_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_11.l suffix5874 = some suffix5874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5874
  | decide +kernel

theorem ok_root_11_4_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_11.r suffix5874 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_11.r ([0, 2810251612317813722, 17, 2738755928189009542] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_11_4_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_11.l suffix5878 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_11_4_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_11.r suffix5878 = some suffix5878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5878
  | decide +kernel

theorem ok_root_11_4_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_11.l suffix5878 = some suffix5885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_11.l ([0, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5885
  | decide +kernel

theorem ok_root_11_4_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_11.r suffix5885 = some suffix5939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_11.r ([0, 5205194488674714, 13, 0, 5, 5434459661859378, 5, 4827117812176850, 5, 4862764937370402, 5, 5, 5, 5601628211206642, 5, 58993364237809202, 5, 4942006765378338, 5, 950582815383091058, 5, 21, 5, 5710978011978250, 5, 5592753777319118, 5, 5, 0, 5702147864554558, 6484965900675922, 483830432419866722, 6009907852274854, 7143676595252878, 447053499343428002, 13, 6756811577879498, 6414535999778294, 6281474289696158, 13, 1685877934906144074, 13, 1234590550510795514, 550868527116664434, 2451172640384088074, 13, 6317538300369530, 7213533153877262, 5, 13, 5, 1344614765807697526, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5939
  | decide +kernel

theorem ok_root_11_4_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_11.l suffix5939 = some suffix5940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_11.l ([2335108364838630366] ++ tail) = some tail from by
      intro tail
      rfl) suffix5940
  | decide +kernel

theorem ok_root_11_4_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_11.r suffix5940 = some suffix5941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_11.r ([2668945735708628794] ++ tail) = some tail from by
      intro tail
      rfl) suffix5941
  | decide +kernel

theorem ok_root_11_4_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_11.l suffix5941 = some suffix5941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5941
  | decide +kernel

theorem ok_root_11_4_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_11.r suffix5941 = some suffix5947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_11.r ([0, 5, 2496718233805143622, 13, 2344220368659701278, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5947
  | decide +kernel

theorem ok_root_11_4_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_11.l suffix5947 = some suffix5947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5947
  | decide +kernel

theorem ok_root_11_4_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_11.r suffix5947 = some suffix5948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_11.r ([2911858640349309562] ++ tail) = some tail from by
      intro tail
      rfl) suffix5948
  | decide +kernel

theorem ok_root_11_4_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_11.l suffix5948 = some suffix5960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_11.l ([0, 2044668916201295878, 17, 1819585682213958134, 1585556780094583054, 2532274701527011334, 2395922747654706362, 3108009646946775270, 2811612944640352262, 2703860855769329670, 3037557313829482502, 3716427552353415518] ++ tail) = some tail from by
      intro tail
      rfl) suffix5960
  | decide +kernel

theorem ok_root_11_4_11_b17_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.l suffix5961 = some suffix5991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.l ([0, 2504466155179126790, 2568197775068356734, 1, 2693159968193196230, 2819708912438935598, 3216786034434719750, 2089757083895779334, 2126726436129128750, 2757159902885507078, 2847763612752756742, 2350886533608223262, 2831, 2972884092711211014, 3081532944463855622, 1, 3019182122559651846, 1, 1, 3108097935111426054, 3270899942170198022, 1, 2622052403422158854, 2819, 1, 3181557673013583878, 2918647983999766534, 2831, 3261752064940765190, 3406420960497704966] ++ tail) = some tail from by
      intro tail
      rfl) suffix5991
  | decide +kernel

theorem ok_root_11_4_11_b17_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.r suffix5991 = some suffix6014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.r ([0, 2632136016900219462, 2856840957706265126, 2235863273106416462, 2371832703517234466, 2974585115304149182, 2831, 2587715034172888378, 3271426720496066630, 3218201939574661262, 3291063834957386414, 1, 3573564003157729286, 3610621303134327390, 3681808500064632838, 2894101121848115534, 2994090065031984086, 3416456762064723974, 3637981309961982214, 2831, 3399281802337285014, 3663864375818461190, 4052189021140308062] ++ tail) = some tail from by
      intro tail
      rfl) suffix6014
  | decide +kernel

theorem ok_root_11_4_11_b17_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.l suffix6014 = some suffix6015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.l ([2875005318338486278] ++ tail) = some tail from by
      intro tail
      rfl) suffix6015
  | decide +kernel

theorem ok_root_11_4_11_b17_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.r suffix6015 = some suffix6016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.r ([3389241521112014854] ++ tail) = some tail from by
      intro tail
      rfl) suffix6016
  | decide +kernel

theorem ok_root_11_4_11_b17_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.l suffix6016 = some suffix6035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.l ([0, 2981389880614097318, 17, 2831, 17, 3378181138529234950, 17, 17, 17, 3607961862868484102, 3671799026789638150, 17, 3107491227264283086, 2831, 3517986669686353926, 3689707889207754758, 17, 3562354248320135942, 4076406068282372102] ++ tail) = some tail from by
      intro tail
      rfl) suffix6035
  | decide +kernel

theorem ok_root_11_4_11_b17_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.r suffix6035 = some suffix6062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.r ([0, 3171367168049037822, 3217603130939605998, 3463274259217920726, 3653695504377685010, 2831, 2827, 3644662359134003206, 3690788345184297462, 2855, 2827, 4121247645391278086, 4248653675752718766, 3978228176527507462, 4123670685833490934, 3924650950171754502, 4321828931756261382, 4607716020695318534, 4609381879795548782, 2831, 2827, 3996734794974404614, 4520268378104168454, 2831, 2827, 4437524432116613126, 4609777445864636774] ++ tail) = some tail from by
      intro tail
      rfl) suffix6062
  | decide +kernel

theorem ok_root_11_4_11_b17_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.l suffix6062 = some suffix6063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.l ([3459764918070480902] ++ tail) = some tail from by
      intro tail
      rfl) suffix6063
  | decide +kernel

theorem ok_root_11_4_11_b17_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.r suffix6063 = some suffix6064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.r ([4474168122842693638] ++ tail) = some tail from by
      intro tail
      rfl) suffix6064
  | decide +kernel

theorem ok_root_11_4_11_b17_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.l suffix6064 = some suffix6097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.l ([0, 1486195804811784670, 2819, 2459649811779350534, 2532353343648260102, 1927548314224096222, 2835, 2756315666683129862, 2856071505332449286, 2823, 2819, 1918883836695933110, 2823, 1387116534463165978, 2835, 2306078908811834006, 2835, 2819, 2819, 2874653732093628422, 3019428103566344198, 2851, 2819, 3162466310730207238, 3334293006154809350, 2819, 2819, 2867, 2819, 1945967602345964738, 2819, 2937040235797672110, 2835] ++ tail) = some tail from by
      intro tail
      rfl) suffix6097
  | decide +kernel

theorem ok_root_11_4_11_b17_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.r suffix6097 = some suffix6130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.r ([0, 2819, 1849643759261349626, 2623374635804058062, 2732296075876606950, 2835, 2859, 2983222578004721990, 3038338222570963894, 2819, 1007897050475837954, 2823, 2264242488557409770, 2835, 2835, 2835, 2606387984313067034, 2819, 2516989932044555770, 3299600477411901446, 3426646138492047926, 2819, 2847, 3673056052525318150, 3971563620181651838, 2819, 1877751437618845946, 2819, 3075954276242256962, 2819, 2835, 2835, 2859] ++ tail) = some tail from by
      intro tail
      rfl) suffix6130
  | decide +kernel

theorem ok_root_11_4_11_b17_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.l suffix6130 = some suffix6154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.l ([0, 1, 3037160769627840518, 3144442738636083206, 3262032818878791686, 2721227587769061382, 2838923092413120518, 1, 3199474764778127366, 3027041302102257670, 3171793520158978054, 3433424339069898758, 1, 1, 1, 3519265745641603078, 3073084425046740998, 3235811605139308550, 1, 1, 3360998107221807110, 3537271210434854918, 1, 3636543770313146374] ++ tail) = some tail from by
      intro tail
      rfl) suffix6154
  | decide +kernel

theorem ok_root_11_4_11_b17_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.r suffix6154 = some suffix6173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.r ([0, 3235951836693430278, 3492375415772102662, 3019928266164396198, 13, 3474439632553975814, 13, 13, 3529125659620032518, 3917300822891905030, 3772108825707044870, 4187340698075652102, 3529406786771517446, 3764547502017032566, 1, 3889439489581654022, 3935341239759897142, 3898350051954876422, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6173
  | decide +kernel

theorem ok_root_11_4_11_b17_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.l suffix6173 = some suffix6205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.l ([0, 2233792899420173666, 2835, 2936354003664916982, 3278626949013901342, 17, 2485994014587352786, 3332670135184823022, 1855490667615008578, 2835, 2585205207939937314, 2835, 5, 2089677332607318314, 5, 2954578880662336898, 2783232233836589982, 2835, 3535675766979104774, 3743561959844728838, 2945361613869184370, 3269620409166648650, 17, 4184237354917032094, 2360201770061264466, 2835, 3135057761151218382, 2835, 2639345597114480522, 2756597138984007802, 3270051305896277114, 3671143716044665874] ++ tail) = some tail from by
      intro tail
      rfl) suffix6205
  | decide +kernel

theorem ok_root_11_4_11_b17_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.r suffix6205 = some suffix6238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.r ([0, 2835, 2827, 3563408093451735158, 3528860630651798398, 2855, 2827, 4165913793215328542, 3789488823296509090, 2835, 2835, 2835, 2859, 2835, 2859, 2863, 2859, 2831, 2827, 4176948826548469766, 4232262155851039334, 2831, 2827, 4608634537137869046, 4420837195441456030, 2835, 2835, 2835, 2859, 2835, 2827, 2863, 2859] ++ tail) = some tail from by
      intro tail
      rfl) suffix6238
  | decide +kernel

theorem ok_root_11_4_11_b17_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.l suffix6238 = some suffix6251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.l ([0, 3545359278505562118, 5, 3590060774002724870, 3661951293213110846, 3617522914602397702, 3780166583246131206, 4113010631277719558, 3707348616151445510, 3933192024256589830, 3888507743055720454, 5, 4401042862888710206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6251
  | decide +kernel

theorem ok_root_11_4_11_b17_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.r suffix6251 = some suffix6273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.r ([0, 3807248977115324422, 13, 4221052119336497158, 13, 3987321880585768966, 13, 13, 4347042373306298694, 13, 4060057580627025926, 4466295404863684670, 4437981519485534214, 4564969975917527366, 4348463345874763782, 4088098588756574982, 4177361950598643718, 13, 4609214658135707942, 4222819549007037422, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6273
  | decide +kernel

theorem ok_root_11_4_11_b17_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.l suffix6273 = some suffix6298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.l ([0, 1, 1, 1, 1, 3645419870077632518, 1, 1, 3272061025995513862, 1, 1, 3378898938012643334, 2839, 1, 3690693042834276358, 1, 1, 1, 1, 1, 1, 1, 4078557107540762630, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6298
  | decide +kernel

theorem ok_root_11_4_11_b17_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.r suffix6298 = some suffix6324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.l T5_11.r.r ([0, 3718734721984507910, 5, 1, 4024671573017419782, 5, 1, 3656049339291684870, 3435794748856603598, 1, 4197052074414075910, 2839, 3872696452912255878, 3988668914851201030, 4494122369182904326, 5, 4421626022035419142, 5, 4188089769592565766, 5, 1, 5, 4611234568484679710, 5, 1, 4611506453269082286] ++ tail) = some tail from by
      intro tail
      rfl) suffix6324
  | decide +kernel

theorem ok_root_11_4_11_b17_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.l suffix6324 = some suffix6325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6325
  | decide +kernel

theorem ok_root_11_4_11_b17_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.r suffix6325 = some suffix6326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.l T4_4.l.r T5_11.r.r ([3799755387874009094] ++ tail) = some tail from by
      intro tail
      rfl) suffix6326
  | decide +kernel

theorem ok_root_11_4_11_b17_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.l suffix6326 = some suffix6342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.l ([0, 3752253349835214854, 3987165693046398982, 21, 3797060939178151942, 2851, 3770834666755575814, 3960574725723906054, 4003707543405719966, 4607769851689717958, 21, 21, 4194314300744142854, 4564532484672610310, 21, 4609031927291994590] ++ tail) = some tail from by
      intro tail
      rfl) suffix6342
  | decide +kernel

theorem ok_root_11_4_11_b17_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.r suffix6342 = some suffix6369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.l T5_11.r.r ([0, 4429538065007493126, 4610855534235816374, 4159383488138461190, 4592594750608072710, 4609057518350598470, 4610217885595394846, 21, 2831, 2831, 4303630514337538054, 4610828905179267278, 2831, 2831, 4609470565246705766, 4610358365243638278, 4610385762621481142, 5, 21, 4610723900824589214, 4610627697558856134, 4611550639112188870, 4583416666462478342, 4611128263799853470, 2839, 4610978952633980130, 4610741261066117766] ++ tail) = some tail from by
      intro tail
      rfl) suffix6369
  | decide +kernel

theorem ok_root_11_4_11_b17_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.l suffix6369 = some suffix6370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.l ([3807654777180545030] ++ tail) = some tail from by
      intro tail
      rfl) suffix6370
  | decide +kernel

theorem ok_root_11_4_11_b17_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.r suffix6370 = some suffix6371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.l.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.l T3_11.l.r T4_4.l.r T5_11.r.r ([4610349903906783318] ++ tail) = some tail from by
      intro tail
      rfl) suffix6371
  | decide +kernel

theorem ok_root_11_4_11_b17_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.l suffix6371 = some suffix6404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.l ([0, 2819, 2819, 1, 3425323755438743558, 3279587091389444102, 2819, 3509925067107667974, 3726783420800901126, 2819, 2819, 2867, 2819, 2766256198234665726, 2819, 3527825313289056262, 2867, 3398065675559313414, 3146819546129711110, 1, 1, 3852542355147108358, 2839, 1, 4069637491183976454, 3281183812913106950, 3764990150834634758, 1, 3863021689749053446, 3483388158336668350, 2851, 3969943216067866630, 2867] ++ tail) = some tail from by
      intro tail
      rfl) suffix6404
  | decide +kernel

theorem ok_root_11_4_11_b17_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.r suffix6404 = some suffix6437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.l T5_11.r.r ([0, 2819, 3066657925922559410, 3764021019960107014, 4008199810980131198, 2819, 2839, 4124093365263835142, 4494588261238640942, 2819, 2625542647921514522, 2819, 3494789547378922602, 2819, 2819, 2819, 2819, 3855078560603795998, 3445127531483633042, 1, 4107279345637356118, 2839, 3810042091606660538, 4520977531407654918, 4449552753790161486, 2819, 3102977139029391242, 4152315629036974366, 3737984235869672594, 2819, 3382200229532252178, 2819, 4044228872697836738] ++ tail) = some tail from by
      intro tail
      rfl) suffix6437
  | decide +kernel

theorem ok_root_11_4_11_b17_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.l suffix6437 = some suffix6462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3636289387176792070, 3853086150997188614, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6462
  | decide +kernel

theorem ok_root_11_4_11_b17_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.r suffix6462 = some suffix6487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.l T4_4.l.r T5_11.r.r ([0, 1, 1, 4015734269562208262, 4457961458685288454, 1, 3899137473931509766, 4233379371241074926, 1, 1, 4232249768364908550, 4485378528175436110, 1, 4521011595594637318, 1, 1, 1, 1, 1, 1, 1, 4529940462309081094, 4611681988079595950, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6487
  | decide +kernel

theorem ok_root_11_4_11_b17_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.l suffix6487 = some suffix6518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.l ([0, 3589842849442558390, 2851, 3869773249415483398, 4131720307204317190, 3598726675401012282, 4499692470187062070, 4238545067985334398, 4608565245323497542, 3045276755393770810, 2835, 3860673862110802198, 2851, 3207256589127907026, 3406087358418278314, 3851481850081964878, 4608618037967237726, 4518450786819944454, 2839, 4167714425902608390, 4456683141509685254, 4582160033830187966, 4609418500244398374, 3442556389584876842, 2851, 4518995393253183494, 4610034243470131494, 9, 3582598402475386682, 4464617894314889798, 4609568075840377598] ++ tail) = some tail from by
      intro tail
      rfl) suffix6518
  | decide +kernel

theorem ok_root_11_4_11_b17_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.r suffix6518 = some suffix6551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.l T5_11.r.r ([0, 2831, 2831, 4601149310931828742, 4611171711907197502, 2831, 2827, 2851, 4366438561455902726, 2835, 2847, 2851, 2847, 2851, 2827, 2851, 2863, 2839, 2839, 4610653716446085406, 4611400821996573414, 2839, 2839, 4610218360911807086, 4610961085595722718, 2839, 2839, 2851, 4476574221640439042, 2851, 2847, 2851, 4611277598227776978] ++ tail) = some tail from by
      intro tail
      rfl) suffix6551
  | decide +kernel

theorem ok_root_11_4_11_b17_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.l suffix6551 = some suffix6565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.l ([0, 1, 3987851143797243910, 21, 3969247861617979398, 4213092551335350278, 1, 4609039779071758414, 21, 21, 1, 4465857122917859334, 21, 4609682030906556662] ++ tail) = some tail from by
      intro tail
      rfl) suffix6565
  | decide +kernel

theorem ok_root_11_4_11_b17_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.r suffix6565 = some suffix6588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_4.l.r T5_11.r.r ([0, 4285747820841074694, 4610819894157992070, 4609734168772411422, 4610454907418190230, 4610305682823249966, 4611118677450220070, 4348921103119663110, 4610837271436607654, 4609883547173069238, 4610678975383905094, 4609918628944085046, 4610533857398202774, 4493362081342341126, 4611075289598148902, 4610767451751858686, 4610688613005361398, 4611312620464759446, 1, 4611048712248557846, 4610341218468307494, 4610960836479583094, 4610784854917636574] ++ tail) = some tail from by
      intro tail
      rfl) suffix6588
  | decide +kernel

theorem ok_root_11_4_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_11.r suffix5960 = some suffix6588 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_7.l T3_11.l T4_4.l T5_11.r suffix5961 = some suffix6588
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix6273)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6064)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6016)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6014)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5991)
            · exact ok_root_11_4_11_b17_b0
            · exact ok_root_11_4_11_b17_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6015)
            · exact ok_root_11_4_11_b17_b2
            · exact ok_root_11_4_11_b17_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6062)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6035)
            · exact ok_root_11_4_11_b17_b4
            · exact ok_root_11_4_11_b17_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6063)
            · exact ok_root_11_4_11_b17_b6
            · exact ok_root_11_4_11_b17_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6173)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6130)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6097)
            · exact ok_root_11_4_11_b17_b8
            · exact ok_root_11_4_11_b17_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6154)
            · exact ok_root_11_4_11_b17_b10
            · exact ok_root_11_4_11_b17_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6238)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6205)
            · exact ok_root_11_4_11_b17_b12
            · exact ok_root_11_4_11_b17_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6251)
            · exact ok_root_11_4_11_b17_b14
            · exact ok_root_11_4_11_b17_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6371)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6326)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6324)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6298)
            · exact ok_root_11_4_11_b17_b16
            · exact ok_root_11_4_11_b17_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6325)
            · exact ok_root_11_4_11_b17_b18
            · exact ok_root_11_4_11_b17_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6369)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6342)
            · exact ok_root_11_4_11_b17_b20
            · exact ok_root_11_4_11_b17_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6370)
            · exact ok_root_11_4_11_b17_b22
            · exact ok_root_11_4_11_b17_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6487)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6437)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6404)
            · exact ok_root_11_4_11_b17_b24
            · exact ok_root_11_4_11_b17_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6462)
            · exact ok_root_11_4_11_b17_b26
            · exact ok_root_11_4_11_b17_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6551)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6518)
            · exact ok_root_11_4_11_b17_b28
            · exact ok_root_11_4_11_b17_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6565)
            · exact ok_root_11_4_11_b17_b30
            · exact ok_root_11_4_11_b17_b31

theorem ok_root_11_4_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_11.l suffix6588 = some suffix6589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_11.l ([2740504018742890502] ++ tail) = some tail from by
      intro tail
      rfl) suffix6589
  | decide +kernel

theorem ok_root_11_4_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_11.r suffix6589 = some suffix6594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_11.r ([0, 3154843327995752454, 1, 1, 4610881191001358342] ++ tail) = some tail from by
      intro tail
      rfl) suffix6594
  | decide +kernel

theorem ok_root_11_4_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_11.l suffix6594 = some suffix6595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_11.l ([3206570375377569818] ++ tail) = some tail from by
      intro tail
      rfl) suffix6595
  | decide +kernel

theorem ok_root_11_4_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_11.r suffix6595 = some suffix6702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_11.r ([0, 17, 0, 4372999885254706346, 17, 4093820447709337498, 13, 17, 17, 4608634322765947994, 4363993985282847970, 2855, 4608111427259306350, 4609240969490432758, 17, 4608075692149676098, 17, 3463274368157284834, 0, 2891317190558644466, 2855, 3949732591912875122, 3996091455552632306, 17, 3643416811786845334, 13, 2495053156094835750, 2676180615886643198, 3481727682964617122, 3546012967079303426, 2783292345188088894, 3116988235616559102, 17, 13, 2855, 2827, 4608128872737297214, 4582386239242085610, 3886700530294061450, 4608207323171077058, 17, 4608888978600490594, 3396415074888260578, 2827, 4473143856417732162, 2855, 3405352008477998058, 3717106362890870278, 4211733068219676666, 4383937583213967650, 4229588914853115146, 3870870274231322618, 4023060274556661366, 4607831355150910802, 0, 4609602210045346946, 4608565004519474338, 2855, 21, 21, 4609197579985971074, 21, 4610438043933304322, 4608924943611325146, 4311741127573133242, 0, 2851, 2827, 4609136286818607998, 4610085590856246482, 4347079259491686578, 4609434961876494834, 21, 4609619466176300546, 2851, 2827, 4609312108959733186, 2855, 3527974072102320722, 3780992923381361570, 4608854780414629682, 4609839195910596674, 4582695839589738170, 4610715077104388098, 21, 4610543313691149530, 21, 4583117412104300802, 3700060887527688442, 4016222561285917234, 4609989669829666202, 4610776306368259778, 3582606700352080250, 3799456231872219746, 21, 4610332171979581362, 4609382602643870582, 0, 21, 4609505374866805534, 4610270042513572946, 21, 4609891870249297250, 21, 4610617840014246994, 4411540314807274458, 4609979624312203442] ++ tail) = some tail from by
      intro tail
      rfl) suffix6702
  | decide +kernel

theorem ok_root_11_4_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_11.l suffix6702 = some suffix6702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6702
  | decide +kernel

theorem ok_root_11_4_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_11.r suffix6702 = some suffix6703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_11.r ([3997525217767543718] ++ tail) = some tail from by
      intro tail
      rfl) suffix6703
  | decide +kernel

theorem ok_root_11_4_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.l T4_4.l T5_11.l suffix6703 = some suffix6720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.l T4_4.l T5_11.l ([0, 5, 1316250557106615514, 5, 2307419788357399078, 2189592290085828434, 5, 5, 5, 5, 2425235575612109454, 3155028860315971590, 3100528704782603834, 3861829851858072078, 2128428432893826770, 2930270712461521846, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6720
  | decide +kernel

theorem ok_root_11_4_11_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.l T5_11.r.l suffix6721 = some suffix6754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.l T5_11.r.l ([0, 2823, 2823, 1360745345406989402, 2823, 932613611233212634, 2823, 5, 2823, 5496670586247858, 6336057938287578, 5, 34560741008734394, 5, 5861162700332422, 5, 2823, 2823, 2819, 2823, 2823, 1432961838559000610, 2823, 2405905775827350610, 2823, 258081093603818106, 2823, 2823, 2823, 1005493664283097850, 7817648100285286, 5, 2823] ++ tail) = some tail from by
      intro tail
      rfl) suffix6754
  | decide +kernel

theorem ok_root_11_4_11_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.l T5_11.r.r suffix6754 = some suffix6787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.l T5_11.r.r ([0, 2823, 8502471396105742, 2823, 1454227307392407906, 2823, 2835, 2823, 1913093065599699474, 7232564051946830, 21, 8150124411824482, 657345233478950294, 6951011153899310, 341214916005777406, 2823, 1210786609601441270, 2819, 1152918204746718318, 2823, 2373392888169478178, 2823, 2835, 2823, 2859, 8195641001586334, 576457576234385214, 2823, 1751896284845587338, 2823, 972475206881730558, 2823, 2094169495128042694] ++ tail) = some tail from by
      intro tail
      rfl) suffix6787
  | decide +kernel

theorem ok_root_11_4_11_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.r T5_11.r.l suffix6787 = some suffix6820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.r T5_11.r.l ([0, 5, 2406462844095336454, 5, 3109402437265567750, 5, 2847397723768877406, 5, 13, 5, 1560014665730225250, 5, 13, 5, 1609799967499614146, 5, 5, 2892808523983056902, 2823, 3253430367959650310, 3443170280983035910, 3234765384296952014, 2867, 5, 3762705818780291078, 5, 2823, 5, 3483983572500819974, 5, 2871, 5, 4060144947867545606] ++ tail) = some tail from by
      intro tail
      rfl) suffix6820
  | decide +kernel

theorem ok_root_11_4_11_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.r T5_11.r.r suffix6820 = some suffix6849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_7.r.l.v).add T3_11.l.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_11.r.l T2_7.r.l T3_11.l.l T4_4.l.r T5_11.r.r ([0, 2560868434852610670, 13, 13, 3037836286471627494, 13, 13, 1777593650673952466, 13, 13, 2299545013768423370, 13, 13, 2823, 3255728704484041906, 3781783789339074566, 13, 2867, 3467072431055086930, 4159901199273304070, 13, 2823, 2751431098726762482, 3493847738232349366, 13, 2823, 3012332013372311666, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6849
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_07
