import MUB6Joint.FirstArithmetic.Parts.Slab08_04.Part005

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_1_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_2.l suffix4825 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_5_1_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_2.r suffix4825 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_5_1_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.l T4_1.l T5_2.l suffix4825 = some suffix4826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.l T4_1.l T5_2.l ([1481301654888573674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4826
  | decide +kernel

theorem ok_root_5_1_2_b17_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.l suffix4827 = some suffix4849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.l ([0, 2183722459278264706, 2228362631349545330, 2038960758302960194, 2679056846534874842, 13, 2561611411333400594, 13, 2904148866445354458, 9, 1265507285066529658, 747593190463442150, 729103759989869894, 1571752438107888050, 1265507706689894858, 846672340284169098, 1751772718980983306, 1634512002742921778, 1535089763346680530, 1941047298164045946, 1887004025452165098, 1679530407497066794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4849
  | decide +kernel

theorem ok_root_5_1_2_b17_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.r suffix4849 = some suffix4882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.r ([0, 2059, 2059, 1248900365675280930, 1265797831906556402, 2059, 2059, 2059, 2059, 2059, 2059, 2497773766099634370, 2856478439269906586, 2059, 2059, 2912228077836748330, 3743445674557420414, 2059, 2059, 6135678499606014, 2059, 2059, 2059, 2059, 2059, 2059, 2059, 2059, 2059, 2059, 2059, 2059, 2059] ++ tail) = some tail from by
      intro tail
      rfl) suffix4882
  | decide +kernel

theorem ok_root_5_1_2_b17_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.l suffix4882 = some suffix4883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.l ([1291002580568288170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4883
  | decide +kernel

theorem ok_root_5_1_2_b17_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.r suffix4883 = some suffix4900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.r ([0, 1794728439432399786, 1738464685482573062, 2431949055483648242, 2397304791475313162, 9, 2946585617241519794, 7309732392595398, 5318760969535486, 7547228123786750, 4905689414827486, 5230775430692470, 1165042527815486510, 735775887760293358, 1309368822865701450, 654473309303200610, 492475664012270798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4900
  | decide +kernel

theorem ok_root_5_1_2_b17_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.l suffix4900 = some suffix4901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.l ([1958209451488482738] ++ tail) = some tail from by
      intro tail
      rfl) suffix4901
  | decide +kernel

theorem ok_root_5_1_2_b17_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.r suffix4901 = some suffix4927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.r ([0, 3416342413164892886, 4112435545284067334, 3553997412083016374, 3969134107313573894, 3790677018061889742, 4023378684883738630, 9, 4032156460449521726, 9, 3861601337172484102, 9, 2075, 2075, 2147, 2075, 2660196051746558830, 3073164926962266326, 2622734101560193790, 2139, 2139, 2147, 2147, 2975935641998831974, 3262939804619231238, 2983645838440530126] ++ tail) = some tail from by
      intro tail
      rfl) suffix4927
  | decide +kernel

theorem ok_root_5_1_2_b17_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.l suffix4927 = some suffix4927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4927
  | decide +kernel

theorem ok_root_5_1_2_b17_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.r suffix4927 = some suffix4931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.r ([0, 9, 1225909470163249234, 1303138187646461506] ++ tail) = some tail from by
      intro tail
      rfl) suffix4931
  | decide +kernel

theorem ok_root_5_1_2_b17_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.l suffix4931 = some suffix4932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.l ([2138536928958752666] ++ tail) = some tail from by
      intro tail
      rfl) suffix4932
  | decide +kernel

theorem ok_root_5_1_2_b17_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.r suffix4932 = some suffix4962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.r ([0, 3056563167294965338, 3690515183164945610, 13, 3127600414333556450, 3502613045117576030, 4402110528247533574, 3101590368062522714, 3690550368501158718, 13, 3718073342569641010, 3574762997868176142, 4357681247367114758, 3709066144027554566, 2151, 2131, 2012005130524272986, 2029117928955017618, 2139, 2139, 2246438602397615882, 2147, 2669776966506891002, 3038487195120489962, 13, 2623980107902408602, 2976320808934401074, 3646745824546115830, 2660760971771176442, 2993442403759871066] ++ tail) = some tail from by
      intro tail
      rfl) suffix4962
  | decide +kernel

theorem ok_root_5_1_2_b17_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.l suffix4962 = some suffix4963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4963
  | decide +kernel

theorem ok_root_5_1_2_b17_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.r suffix4963 = some suffix4964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.r ([1366565418205783630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4964
  | decide +kernel

theorem ok_root_5_1_2_b17_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.l suffix4964 = some suffix4965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.l ([2301335363279921782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4965
  | decide +kernel

theorem ok_root_5_1_2_b17_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.r suffix4965 = some suffix4988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.r ([0, 3953127249398988806, 3996954748638183430, 9, 4059969225037955078, 1, 9, 1, 3166026423417696326, 2139, 2670225569065911134, 2139, 3273480556516126726, 3362414218918191110, 9, 3254380132367409158, 3467679413646721030, 3547430251215011846, 3003377591753990902, 3484563694332551174, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4988
  | decide +kernel

theorem ok_root_5_1_2_b17_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.l suffix4988 = some suffix4988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4988
  | decide +kernel

theorem ok_root_5_1_2_b17_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.r suffix4988 = some suffix4993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.r ([0, 9, 2560788977823736598, 9, 3002511176491565782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4993
  | decide +kernel

theorem ok_root_5_1_2_b17_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.l suffix4993 = some suffix5016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.l ([0, 21, 8748962527145422, 21, 801637532789373738, 171133937136442382, 21, 1026816839387474794, 585464170134735950, 21, 1229479149405297146, 891709357657405994, 576456963002665818, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5016
  | decide +kernel

theorem ok_root_5_1_2_b17_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.r suffix5016 = some suffix5049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.l T5_2.r.r ([0, 2143, 2143, 21, 6318285053152798, 2143, 2143, 2143, 2143, 2143, 2143, 8194383122263558, 6827642212195870, 2143, 2143, 2143, 2143, 21, 21, 21, 21, 21, 6864514748320830, 21, 21, 21, 7206810090786126, 21, 21, 8292656234466258, 2143, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5049
  | decide +kernel

theorem ok_root_5_1_2_b17_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.l suffix5049 = some suffix5050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5050
  | decide +kernel

theorem ok_root_5_1_2_b17_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.r suffix5050 = some suffix5067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.l T4_1.l.r T5_2.r.r ([0, 21, 21, 21, 21, 21, 21, 21, 21, 6180603379788438, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5067
  | decide +kernel

theorem ok_root_5_1_2_b17_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.l suffix5067 = some suffix5068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.l ([8838058632173642] ++ tail) = some tail from by
      intro tail
      rfl) suffix5068
  | decide +kernel

theorem ok_root_5_1_2_b17_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.r suffix5068 = some suffix5101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.l T5_2.r.r ([0, 2143, 2075, 8081637556837026, 2075, 1561617298979034674, 1452432869661135914, 1097821046762903378, 781264343663850954, 2143, 2139, 189148199066925266, 2143, 1751379331000570922, 1759504039374041150, 1274155671020967258, 2147, 8047199473335018, 7014504174308018, 21, 21, 512582492981565610, 349525949093967906, 21, 7155259714304354, 8680045791697394, 2143, 21, 2143, 558225037564319546, 71116411048842730, 8873517756094618, 7752964652275674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5101
  | decide +kernel

theorem ok_root_5_1_2_b17_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.l suffix5101 = some suffix5102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.l ([7993126703983098] ++ tail) = some tail from by
      intro tail
      rfl) suffix5102
  | decide +kernel

theorem ok_root_5_1_2_b17_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.r suffix5102 = some suffix5123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_5.l.r T4_1.l.r T5_2.r.r ([0, 21, 6345052881988410, 21, 357819832869771242, 8634378558237314, 2147, 21, 772897725897319858, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5123
  | decide +kernel

theorem ok_root_5_1_2_b17_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.l suffix5123 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.l ([580960240537749746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_5_1_2_b17_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.r suffix5124 = some suffix5157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.l T5_2.r.r ([0, 2151, 2151, 702178918218288206, 295830807300275566, 2143, 2139, 747593293283527162, 2147, 1769725543674726682, 1724144437640034578, 1634230527029070306, 1444648333367630442, 1968068955132241514, 2139, 1715655960697268186, 2151, 8836948129402142, 7813113050266942, 21, 7636805167005054, 135105233492388602, 2143, 21, 2151, 801637019912063818, 197908828832775334, 495391790252944478, 8502098903498126, 1008803024306448642, 2151, 693550612522150442, 62207204542904006] ++ tail) = some tail from by
      intro tail
      rfl) suffix5157
  | decide +kernel

theorem ok_root_5_1_2_b17_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.l suffix5157 = some suffix5158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.l ([215974877187336970] ++ tail) = some tail from by
      intro tail
      rfl) suffix5158
  | decide +kernel

theorem ok_root_5_1_2_b17_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.r suffix5158 = some suffix5179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.l T4_1.l.r T5_2.r.r ([0, 21, 7503253679890070, 630130121136941850, 7696991928179674, 21, 13, 1309289656331328290, 1571188928976120050, 1354576341859883218, 1201220858231863802, 21, 21, 21, 21, 21, 21, 21, 21, 8387845353053106, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5179
  | decide +kernel

theorem ok_root_5_1_2_b17_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.l suffix5179 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.l ([981781869971834330] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_5_1_2_b17_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.r suffix5180 = some suffix5213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.l T5_2.r.r ([0, 2139, 2139, 1238486254670333602, 2139, 2166228839200731638, 2139, 1787925972445057926, 2139, 2274314254433067942, 2139, 1968068973129540874, 2139, 2616588320591655182, 2822813434018004998, 2319350285749764718, 2543853573387214854, 558443994297731138, 2139, 162126806358739354, 2143, 1062847496759711138, 139312237013794822, 675537550983182058, 2143, 1292530200866104994, 2139, 981781418715244498, 2151, 1634804151048057946, 1490689744539107646, 1328558998543197570, 981782437104640782] ++ tail) = some tail from by
      intro tail
      rfl) suffix5213
  | decide +kernel

theorem ok_root_5_1_2_b17_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.l suffix5213 = some suffix5214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.l ([117089981781960682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5214
  | decide +kernel

theorem ok_root_5_1_2_b17_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.r suffix5214 = some suffix5239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_5.l.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_5.l.r T4_1.l.r T5_2.r.r ([0, 810643749105854554, 2147, 7802563452504490, 9, 2147, 9, 1688687140207994522, 1544211312302425282, 1300621108171327282, 9, 2093906147183288350, 9, 21, 21, 21, 21, 8239984026273658, 21, 21, 8775166283319498, 21, 1017810255005099698, 450357122955977970, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5239
  | decide +kernel

theorem ok_root_5_1_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.l T4_1.l T5_2.r suffix4826 = some suffix5239 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_4.l T3_5.l T4_1.l T5_2.r suffix4827 = some suffix5239
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4993)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4931)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4900)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4882)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4849)
            · exact ok_root_5_1_2_b17_b0
            · exact ok_root_5_1_2_b17_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4883)
            · exact ok_root_5_1_2_b17_b2
            · exact ok_root_5_1_2_b17_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4927)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4901)
            · exact ok_root_5_1_2_b17_b4
            · exact ok_root_5_1_2_b17_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4927)
            · exact ok_root_5_1_2_b17_b6
            · exact ok_root_5_1_2_b17_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4964)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4962)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4932)
            · exact ok_root_5_1_2_b17_b8
            · exact ok_root_5_1_2_b17_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4963)
            · exact ok_root_5_1_2_b17_b10
            · exact ok_root_5_1_2_b17_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4988)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4965)
            · exact ok_root_5_1_2_b17_b12
            · exact ok_root_5_1_2_b17_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4988)
            · exact ok_root_5_1_2_b17_b14
            · exact ok_root_5_1_2_b17_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5123)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5067)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5049)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5016)
            · exact ok_root_5_1_2_b17_b16
            · exact ok_root_5_1_2_b17_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5050)
            · exact ok_root_5_1_2_b17_b18
            · exact ok_root_5_1_2_b17_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5101)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5068)
            · exact ok_root_5_1_2_b17_b20
            · exact ok_root_5_1_2_b17_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5102)
            · exact ok_root_5_1_2_b17_b22
            · exact ok_root_5_1_2_b17_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5179)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5157)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5124)
            · exact ok_root_5_1_2_b17_b24
            · exact ok_root_5_1_2_b17_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5158)
            · exact ok_root_5_1_2_b17_b26
            · exact ok_root_5_1_2_b17_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5213)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5180)
            · exact ok_root_5_1_2_b17_b28
            · exact ok_root_5_1_2_b17_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5214)
            · exact ok_root_5_1_2_b17_b30
            · exact ok_root_5_1_2_b17_b31

theorem ok_root_5_1_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.l T4_1.r T5_2.l suffix5239 = some suffix5239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5239
  | decide +kernel

theorem ok_root_5_1_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.l T4_1.r T5_2.r suffix5239 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.l T4_1.r T5_2.r ([0, 21, 21, 21, 7443078540273698] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_5_1_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.r T4_1.l T5_2.l suffix5244 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_5_1_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.r T4_1.l T5_2.r suffix5244 = some suffix5255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.r T4_1.l T5_2.r ([0, 2524227003629785094, 2569948256819445766, 1237714505140540698, 719041022050816494, 7031917980583066, 1867458720737267870, 1364588749447098926, 1291713943191298054, 8266983063560246, 2011933749160185862] ++ tail) = some tail from by
      intro tail
      rfl) suffix5255
  | decide +kernel

theorem ok_root_5_1_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.r T4_1.r T5_2.l suffix5255 = some suffix5255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_5.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5255
  | decide +kernel

theorem ok_root_5_1_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.r T4_1.r T5_2.r suffix5255 = some suffix5256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_5.r T4_1.r T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5256
  | decide +kernel

theorem ok_root_5_1_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.l T4_1.l T5_2.l suffix5256 = some suffix5257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.l T4_1.l T5_2.l ([1733784708449740474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5257
  | decide +kernel

theorem ok_root_5_1_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.l T4_1.l T5_2.r suffix5257 = some suffix5317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.l T4_1.l T5_2.r ([0, 13, 2597992051328332574, 2624698240182517766, 1598773871218493258, 0, 2354991185135323026, 2534888878800295658, 13, 5, 2535522207449539842, 2904667834019107470, 2291923198820099738, 2435765707568534882, 3300826271637000758, 17, 1310543493159803378, 1355455950498835042, 1053618017515911962, 17, 1544731215866746514, 1427636965194696834, 1134903040234813490, 17, 2175234261122734034, 17, 2328357130248254698, 17, 2022085452214048338, 13, 756380443539519362, 1652817801714336850, 0, 2742688289094648462, 3093547242324721670, 2508500636167775190, 2823620634136584366, 1, 1, 1, 1, 1, 17, 1868990926813487934, 17, 1463666406559646938, 17, 2229279387433918526, 17, 1850976512113451462, 17, 17, 17, 2229277930828784502, 17, 1, 1, 594471627617751726, 2067148463756481602, 2076156389497880726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5317
  | decide +kernel

theorem ok_root_5_1_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.l T4_1.r T5_2.l suffix5317 = some suffix5317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5317
  | decide +kernel

theorem ok_root_5_1_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.l T4_1.r T5_2.r suffix5317 = some suffix5318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.l T4_1.r T5_2.r ([53396973717288178] ++ tail) = some tail from by
      intro tail
      rfl) suffix5318
  | decide +kernel

theorem ok_root_5_1_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.r T4_1.l T5_2.l suffix5318 = some suffix5318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5318
  | decide +kernel

theorem ok_root_5_1_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.r T4_1.l T5_2.r suffix5318 = some suffix5321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.r T4_1.l T5_2.r ([0, 1868332260065812486, 1192959012663386118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5321
  | decide +kernel

theorem ok_root_5_1_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.r T4_1.r T5_2.l suffix5321 = some suffix5321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_5.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5321
  | decide +kernel

theorem ok_root_5_1_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.r T4_1.r T5_2.r suffix5321 = some suffix5321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_5.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5321
  | decide +kernel

theorem ok_root_5_1_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_5.v).add T4_1.v).add T5_2.v) T1_8 T2_4 T3_5 T4_1 T5_2 suffix4798 = some suffix5321 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_4 T3_5 T4_1 T5_2 suffix4799 = some suffix5321
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4824)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4799)
            · exact ok_root_5_1_2_b0
            · exact ok_root_5_1_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4824)
            · exact ok_root_5_1_2_b2
            · exact ok_root_5_1_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4824)
            · exact ok_root_5_1_2_b4
            · exact ok_root_5_1_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
            · exact ok_root_5_1_2_b6
            · exact ok_root_5_1_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
            · exact ok_root_5_1_2_b8
            · exact ok_root_5_1_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
            · exact ok_root_5_1_2_b10
            · exact ok_root_5_1_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
            · exact ok_root_5_1_2_b12
            · exact ok_root_5_1_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
            · exact ok_root_5_1_2_b14
            · exact ok_root_5_1_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5256)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5244)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5239)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4826)
            · exact ok_root_5_1_2_b16
            · exact ok_root_5_1_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5239)
            · exact ok_root_5_1_2_b18
            · exact ok_root_5_1_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5255)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5244)
            · exact ok_root_5_1_2_b20
            · exact ok_root_5_1_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5255)
            · exact ok_root_5_1_2_b22
            · exact ok_root_5_1_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5318)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5317)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5257)
            · exact ok_root_5_1_2_b24
            · exact ok_root_5_1_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5317)
            · exact ok_root_5_1_2_b26
            · exact ok_root_5_1_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5321)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5318)
            · exact ok_root_5_1_2_b28
            · exact ok_root_5_1_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5321)
            · exact ok_root_5_1_2_b30
            · exact ok_root_5_1_2_b31

theorem ok_root_5_1_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.l T4_1.l T5_3.l suffix5322 = some suffix5331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.l T4_1.l T5_3.l ([0, 3242598314301183434, 17, 2774223558194534298, 3490296904341619166, 17, 2945360902837240946, 3743191879500427742, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5331
  | decide +kernel

theorem ok_root_5_1_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.l T4_1.l T5_3.r suffix5331 = some suffix5331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.l T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5331
  | decide +kernel

theorem ok_root_5_1_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.l T4_1.r T5_3.l suffix5331 = some suffix5332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.l T4_1.r T5_3.l ([1846482301995513082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5332
  | decide +kernel

theorem ok_root_5_1_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.l T4_1.r T5_3.r suffix5332 = some suffix5332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.l.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5332
  | decide +kernel

theorem ok_root_5_1_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.r T4_1.l T5_3.l suffix5332 = some suffix5333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.r T4_1.l T5_3.l ([2289212727399096326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5333
  | decide +kernel

theorem ok_root_5_1_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.r T4_1.l T5_3.r suffix5333 = some suffix5333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.r T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5333
  | decide +kernel

theorem ok_root_5_1_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.r T4_1.r T5_3.l suffix5333 = some suffix5333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.l T3_5.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5333
  | decide +kernel

theorem ok_root_5_1_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.r T4_1.r T5_3.r suffix5333 = some suffix5333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_5.r.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.l T3_5.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5333
  | decide +kernel

theorem ok_root_5_1_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.l T4_1.l T5_3.l suffix5333 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.l T4_1.l T5_3.l ([2245169546710683654] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.l T4_1.l T5_3.r suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.l T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.l T4_1.r T5_3.l suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.l T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.l T4_1.r T5_3.r suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.l.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.l T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.r T4_1.l T5_3.l suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.r T4_1.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.r T4_1.l T5_3.r suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.l.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.r T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_3.l suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_3.l.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_3.r suffix5334 = some suffix5334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_5.r.v).add T4_1.r.v).add T5_3.r.v) T1_8.l T2_4.r T3_5.r T4_1.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5334
  | decide +kernel

theorem ok_root_5_1_3_b16_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_3.l.l suffix5335 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_3.l.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_3.l.l ([0, 2693159794469419058, 17, 2431950715635603762, 17, 3062455162018727386, 17, 2792238875289933570, 17, 3215585571661412018, 5, 2864392349616699410, 3670440630677934974, 3242599181054219602, 3323663021501961490, 17, 1720382922969152122, 2134714191799794018, 1405130592847829898, 17, 2147, 2377908683724142546, 2147, 17, 2108034915600693570, 2377908356699134130, 1765840062429264506, 5, 2147, 2648124498015360690, 2147, 2386915466409408410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_5_1_3_b16_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_3.l.r suffix5367 = some suffix5368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.l.v).add T5_3.l.r.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.l T5_3.l.r ([2467980285798700874] ++ tail) = some tail from by
      intro tail
      rfl) suffix5368
  | decide +kernel

theorem ok_root_5_1_3_b16_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.r T5_3.l.l suffix5368 = some suffix5384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_5.l.l.v).add T4_1.l.r.v).add T5_3.l.l.v) T1_8.r.l T2_4.l.l T3_5.l.l T4_1.l.r T5_3.l.l ([0, 17, 17, 17, 5, 2972381855623108250, 5, 1103389108828085390, 17, 1459173703273429586, 17, 17, 1450649292099287962, 1657331391110535506, 17, 1252068593814731490] ++ tail) = some tail from by
      intro tail
      rfl) suffix5384
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_04
