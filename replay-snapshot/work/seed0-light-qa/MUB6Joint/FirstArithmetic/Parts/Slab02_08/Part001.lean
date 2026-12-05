import MUB6Joint.FirstArithmetic.Parts.Slab02_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix185 = some suffix636 := by
  have h12 : allH [] run_root_1_0 suffix636 = some suffix636 := rfl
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

theorem ok_root_1_1 : run_root_1 T4_1 suffix636 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 0, 9, 3408028653705664842, 3147668749699537418, 0, 2841002741826737546, 2408393849723417174, 3173701131175982634, 2804160324620514166, 9, 2561150718123701490, 2796731155502110346, 2157220644876431790, 3038878620781573954, 2768750810631238494, 2822925740368803842, 2471513526766662986, 9, 2822777826208379174, 3372018024675538146, 3047513132797784654, 9, 3247038521809859706, 2778524059569221718, 3327337695020766642, 3075083777924395526, 2777811189520921626, 2606727145560471002, 3083584763910625274, 0, 3335284965439903490, 3064902472335094914, 5, 3253613457232098722, 5, 13, 3029251297766094074, 2831356847972152786, 13, 13, 3209237674246271862, 5, 3263702360945324918, 3011632903168718026, 2984663901624243578, 3129196904343799754, 0, 17, 17, 13, 2543746545551062378, 17, 17, 17, 13, 2913235228706665382, 17, 17, 2804484733179827690, 2831550311023433362, 3566785171208269838, 3155981007723402158, 3147668700026467078, 2912804220492158266, 2939773041362851346, 0, 0, 2074894793883774998, 2506773710074016078, 5, 1715147500383047686, 2318140975907598486, 1, 2111028246354064110, 5, 1, 2660432315657588742, 1, 2471373429660447190, 2102029881930936950, 0, 5, 5, 5, 5, 5, 2740915935811465782, 2443599801476968478, 5, 5, 3028670945159017382, 5, 5, 5, 5, 5, 2948266365296832774, 1, 5, 5, 3127978964086157958, 5, 5, 5, 2434715927971581958, 2678191047581889190, 0, 17, 1976724061920579590, 1660752109952749574, 1769382865583207182, 1778574414710653846, 1116519629128282118, 17, 2516866286814392326, 1, 17, 17, 1, 1714769063461326854, 0, 2588180010082423558, 2200818310218362886, 2390232732148872218, 2011825463562858918, 13, 2677689190526742902, 13, 5, 13, 1904033089956868334, 2885672671968612654, 1, 2678590728757572294, 2354187081888034950, 13, 1, 13, 5, 13, 2318408536343154694, 2173990527164657670, 2543465070910403390, 2075065009108185094, 2678482122111856646, 2876490177692258310, 1, 2786470901103718894, 2597869765463748614, 2777924930702520462, 1, 2750771391123649086, 2381235179969187846, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix792 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([2930924565137332514, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([3672977883799754130] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix795 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([3190583134349432594] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix796 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix185 = some suffix798 := by
  have h12 : allH [] run_root_1 suffix798 = some suffix798 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix798 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 2956103238341882790, 0, 2947702719734412962, 0, 2956630934775919526, 2830565991124037902, 5, 5, 2767963355396633738, 2669086551492759558, 13, 2705291227107946638, 2911894005639803598, 5, 5, 2768227238095082430, 1, 2813359991115224130, 2714368932419989574, 0, 3209826291065935618, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix823 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2963935910069410594, 3472552577231484786, 3481288603969566994, 0, 3145210192765122642, 4131525156709331582, 4607339289870316442, 4309950848968846106, 4607418119105786302] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix832 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 3969704733618205046, 3537746498705502214, 3888014933090104102, 4608405116268000434, 3925107962246328814, 4609224436304818190, 4608493618766148414, 4609523284980941334, 3916410407546270318, 4042299902346604550, 4608507679842792410] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix844 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 4006050696330735630, 3465706951859974150, 1, 3799183966787104774, 3898140192439005494, 0, 4366180413920505862, 4204253498033655814, 3834896490027806830, 3862023941220462614, 1, 3735958198419141302, 5, 0, 3547229811869474822, 0, 3564891996070725026, 3861874510549857134, 4607615888780776890] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix864 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 1, 0, 3681950616759636158, 0, 0, 3299118200023574042, 3646247086202668346] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix872 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 3770924407643664894] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix875 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 2677217867500572678, 3645887073454436990, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix882 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1035827090339979446, 1, 0, 2929903179760939014, 3574066999697654470, 0, 4096607444420886534, 3997748206316134406, 3736548795201699846, 3556113478054299250, 3871576884620419798, 4609330057958581834, 4609777684433110346, 3344919550878975178, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix897 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3137164956205278522, 3538433246086852614, 3988326654848684038, 9, 3790098382898688710, 4509872487579776074, 3546569665586378130, 21, 3556509072083654954] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix906 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 3111609106734805398, 3263485598387673138, 3380948229653796674, 3443541614146885434, 3745432305825486026] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_8.v) T1_2 T2_8 L3 L4 L5 suffix0 = some suffix913 := by
  have h12 : allH [] run_root suffix913 = some suffix913 := rfl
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


end MUB6Joint.Seed0Native.Slab02_08
