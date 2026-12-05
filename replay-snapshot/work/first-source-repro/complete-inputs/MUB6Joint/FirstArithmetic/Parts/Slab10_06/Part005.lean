import MUB6Joint.FirstArithmetic.Parts.Slab10_06.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_9_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_11.r suffix3806 = some suffix3807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_9.l T5_11.r ([366021433392197630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3807
  | decide +kernel

theorem ok_root_7_9_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_11.l suffix3807 = some suffix3807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3807
  | decide +kernel

theorem ok_root_7_9_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_11.r suffix3807 = some suffix3807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.l T2_6.r T3_7.r T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3807
  | decide +kernel

theorem ok_root_7_9_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_11.l suffix3807 = some suffix3809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_11.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3809
  | decide +kernel

theorem ok_root_7_9_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_11.r suffix3809 = some suffix3815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_9.l T5_11.r ([0, 13, 1965975167693078534, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3815
  | decide +kernel

theorem ok_root_7_9_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_11.l suffix3815 = some suffix3815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3815
  | decide +kernel

theorem ok_root_7_9_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_11.r suffix3815 = some suffix3816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.l T4_9.r T5_11.r ([2768020228133623722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3816
  | decide +kernel

theorem ok_root_7_9_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_11.l suffix3816 = some suffix3817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_11.l ([6319269934008122] ++ tail) = some tail from by
      intro tail
      rfl) suffix3817
  | decide +kernel

theorem ok_root_7_9_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_11.r suffix3817 = some suffix3818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_9.l T5_11.r ([735560083661391530] ++ tail) = some tail from by
      intro tail
      rfl) suffix3818
  | decide +kernel

theorem ok_root_7_9_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_11.l suffix3818 = some suffix3818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3818
  | decide +kernel

theorem ok_root_7_9_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_11.r suffix3818 = some suffix3818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.l T3_7.r T4_9.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3818
  | decide +kernel

theorem ok_root_7_9_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_11.l suffix3818 = some suffix3829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_11.l ([0, 294550366323766882, 13, 5941363873573018, 13, 185795471019506186, 1088150704845458250, 5505793624423106, 6794480353381526, 13, 941463425470814546] ++ tail) = some tail from by
      intro tail
      rfl) suffix3829
  | decide +kernel

theorem ok_root_7_9_11_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l suffix3830 = some suffix3857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l ([0, 13, 13, 13, 13, 13, 13, 13, 1352236572005921590, 2643, 13, 2643, 5163253725226890, 626660054332269818, 13, 691553229365094250, 13, 13, 13, 13, 3054904527471607814, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3857
  | decide +kernel

theorem ok_root_7_9_11_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r suffix3857 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r ([0, 2533234759859535878, 1, 13, 13, 13, 2064491410267017350, 13, 13, 2659, 3118297550031822854, 2643, 3065636053316284422, 1369850750282195558, 2117606618401579022, 1272614338687784290, 1885191849267106662, 1, 13, 13, 1, 13, 13, 3271305656202076166, 1, 13, 3416617404549423110, 2522798530756960262, 2910516696187871238, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_7_9_11_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l suffix3888 = some suffix3889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l ([1264090922985424650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3889
  | decide +kernel

theorem ok_root_7_9_11_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r suffix3889 = some suffix3890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r ([2200945199151707330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3890
  | decide +kernel

theorem ok_root_7_9_11_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l suffix3890 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l ([266895451094247234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_7_9_11_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r suffix3891 = some suffix3892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r ([1190098190684726682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3892
  | decide +kernel

theorem ok_root_7_9_11_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l suffix3892 = some suffix3893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l ([412294867844401498] ++ tail) = some tail from by
      intro tail
      rfl) suffix3893
  | decide +kernel

theorem ok_root_7_9_11_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r suffix3893 = some suffix3894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r ([1317553577686210538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3894
  | decide +kernel

theorem ok_root_7_9_11_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l suffix3894 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l ([0, 1748020127162431066, 2643, 1461756226158954666, 2643, 211677229572823490, 2667, 6469239949380530, 2643, 2198458279611332778, 2667, 1956737750890879586, 2643, 905230656932330274, 2667, 5905773866843806, 2667, 2838014510596354998, 3580879802640363566, 2497434357764752962, 3128044116410786646, 1540239213440325298, 2116699880330630242, 13, 1713201840489113186, 2919104846009202330, 3450379914178458770, 9, 3190706482374080098, 1882538352775788722, 2368900570044749546, 1442545309891099394, 1937682016085997866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_7_9_11_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r suffix3927 = some suffix3960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r ([0, 2659, 2651, 2643, 2651, 2659, 2659, 2659, 2659, 2651, 2651, 2651, 2651, 2659, 2651, 2659, 2651, 3752499974834966534, 3824869624385331206, 3862245274003226630, 3934267186354200582, 2659, 2659, 2659, 2659, 4130229815401771510, 4562672051222630406, 4032888400195425150, 4609410588306260246, 2659, 2659, 2659, 2659] ++ tail) = some tail from by
      intro tail
      rfl) suffix3960
  | decide +kernel

theorem ok_root_7_9_11_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l suffix3960 = some suffix3983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l ([0, 1687837497823578562, 2039443878818711650, 2075753961835436402, 98076433134742798, 575607527594376042, 13, 13, 9, 2318142867842763202, 9, 647079364799753702, 854500146025164150, 9, 1363974037169040526, 2660588620466579098, 13, 13, 13, 9, 9, 1948549185286392370, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3983
  | decide +kernel

theorem ok_root_7_9_11_b25_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r suffix3983 = some suffix4015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r ([0, 2598374284016203322, 3283123746549978038, 2418414707636934738, 2805741773689911018, 1161233809254185322, 1886260315528632138, 1454556813532863098, 1976692552291588314, 2643, 2647, 2589005427040766322, 3021694056075622498, 2643, 2659, 1652582748399361030, 2112178591880977106, 3165317440331924602, 3926918710753472822, 13, 3256093103140336938, 2147311020879460010, 2705871724343563394, 13, 13, 3191832442409264826, 3809093923735479474, 3246539820269471490, 2643, 2659, 2282655533054880210, 2670325886851004594] ++ tail) = some tail from by
      intro tail
      rfl) suffix4015
  | decide +kernel

theorem ok_root_7_9_11_b25_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l suffix4015 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l ([0, 21, 4573100182891042, 21, 6196193065208666, 21, 17, 21, 21, 17, 562957146450483986, 5922985297374566, 5755945764654374, 17, 21, 21, 680051539438737722, 1121404268896585626, 13, 429139386192447898, 17, 17, 13, 13, 17, 17, 5277180325191070, 4811365695986926, 17, 17, 21, 5312005328522390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_7_9_11_b25_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r suffix4047 = some suffix4080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r ([0, 490900322024646746, 1139533009211434618, 2667, 2659, 4792934224562762, 473228902649432306, 6116891447151418, 6055671460911754, 1040338621328992682, 2659, 2667, 2659, 17, 17, 5755877875092590, 5593361097878542, 1585275039436735962, 2071663868239045614, 2667, 2659, 17, 1197965540814145234, 5567865802943026, 555099439749933162, 1855490273651562394, 2659, 2667, 2659, 17, 17, 5030797117631490, 2667] ++ tail) = some tail from by
      intro tail
      rfl) suffix4080
  | decide +kernel

theorem ok_root_7_9_11_b25_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l suffix4080 = some suffix4081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l ([96822990739303646] ++ tail) = some tail from by
      intro tail
      rfl) suffix4081
  | decide +kernel

theorem ok_root_7_9_11_b25_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r suffix4081 = some suffix4114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.l T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r ([0, 43720978152545250, 836345459088824802, 674915083591097330, 1282716006438935122, 7137435155373086, 7313718119504826, 13, 5, 2667, 2671, 341930185433554614, 1165807021933468734, 6908401528442190, 7031787667062062, 7889448671247942, 413301341922794830, 13, 1552365280485939098, 13, 13, 13, 13, 13, 13, 2667, 2659, 1098517518945131750, 1661414464441817866, 6803449254563158, 2667, 8197938249572022, 791691954533440630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4114
  | decide +kernel

theorem ok_root_7_9_11_b25_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l suffix4114 = some suffix4115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.l ([2100159565431235190] ++ tail) = some tail from by
      intro tail
      rfl) suffix4115
  | decide +kernel

theorem ok_root_7_9_11_b25_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r suffix4115 = some suffix4116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.l T5_11.r.r ([2766727486575435782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4116
  | decide +kernel

theorem ok_root_7_9_11_b25_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l suffix4116 = some suffix4117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4117
  | decide +kernel

theorem ok_root_7_9_11_b25_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r suffix4117 = some suffix4118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.l T4_9.l.r T5_11.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4118
  | decide +kernel

theorem ok_root_7_9_11_b25_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l suffix4118 = some suffix4119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4119
  | decide +kernel

theorem ok_root_7_9_11_b25_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r suffix4119 = some suffix4120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.l T5_11.r.r ([2126552243566994382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4120
  | decide +kernel

theorem ok_root_7_9_11_b25_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l suffix4120 = some suffix4121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4121
  | decide +kernel

theorem ok_root_7_9_11_b25_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r suffix4121 = some suffix4122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.l T3_7.l.r T4_9.l.r T5_11.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4122
  | decide +kernel

theorem ok_root_7_9_11_b25_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l suffix4122 = some suffix4123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.l ([2459660284327236818] ++ tail) = some tail from by
      intro tail
      rfl) suffix4123
  | decide +kernel

theorem ok_root_7_9_11_b25_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r suffix4123 = some suffix4148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.l T5_11.r.r ([0, 3941901847525175302, 1, 4069234651576123398, 4024207134276345862, 3535509701866614790, 3644088373769699334, 13, 3681415246370471942, 4580722062712107062, 4481994569163386886, 4249043736152035926, 4609384380332015750, 3553347400816612086, 3994700138914763006, 3959798308904743558, 4500383981865091078, 13, 3824496168280055814, 13, 13, 4156829999573078270, 4301191358413508614, 4338316001494200670, 4518609297544691718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4148
  | decide +kernel

theorem ok_root_7_9_11_b25_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l suffix4148 = some suffix4149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.l ([2371342553269430282] ++ tail) = some tail from by
      intro tail
      rfl) suffix4149
  | decide +kernel

theorem ok_root_7_9_11_b25_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r suffix4149 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.l T4_9.l.r T5_11.r.r ([0, 13, 13, 13, 13, 13, 13, 9, 3970972898979398558, 3020361924725360306, 3637592782934688866, 9, 3066255514298009362, 13, 9, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_7_9_11_b25_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l suffix4165 = some suffix4166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.l ([1567261464005167018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4166
  | decide +kernel

theorem ok_root_7_9_11_b25_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r suffix4166 = some suffix4199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.l T5_11.r.r ([0, 2467980600245412798, 2891319042841944542, 13, 13, 17, 2053649426570192106, 13, 13, 2549044736106403266, 2900325507317920850, 2333040525888755242, 2659, 17, 17, 968282525298903426, 2667, 13, 13, 13, 13, 13, 13, 13, 13, 17, 3431750400426029766, 13, 4148123117055516734, 17, 17, 13, 2702168424568038514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4199
  | decide +kernel

theorem ok_root_7_9_11_b25_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l suffix4199 = some suffix4200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.l.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.l ([1514964291686558218] ++ tail) = some tail from by
      intro tail
      rfl) suffix4200
  | decide +kernel

theorem ok_root_7_9_11_b25_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r suffix4200 = some suffix4222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_11.r.r.v) T1_10.r.r T2_6.r.r T3_7.l.r T4_9.l.r T5_11.r.r ([0, 13, 13, 13, 13, 13, 13, 2038287845513799930, 2659, 13, 13, 13, 2667, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4222
  | decide +kernel

theorem ok_root_7_9_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_9.l T5_11.r suffix3829 = some suffix4222 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.r T2_6.r T3_7.l T4_9.l T5_11.r suffix3830 = some suffix4222
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4114)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3894)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3890)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3888)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3857)
            · exact ok_root_7_9_11_b25_b0
            · exact ok_root_7_9_11_b25_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3889)
            · exact ok_root_7_9_11_b25_b2
            · exact ok_root_7_9_11_b25_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3892)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3891)
            · exact ok_root_7_9_11_b25_b4
            · exact ok_root_7_9_11_b25_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3893)
            · exact ok_root_7_9_11_b25_b6
            · exact ok_root_7_9_11_b25_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4015)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3960)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3927)
            · exact ok_root_7_9_11_b25_b8
            · exact ok_root_7_9_11_b25_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3983)
            · exact ok_root_7_9_11_b25_b10
            · exact ok_root_7_9_11_b25_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4080)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4047)
            · exact ok_root_7_9_11_b25_b12
            · exact ok_root_7_9_11_b25_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4081)
            · exact ok_root_7_9_11_b25_b14
            · exact ok_root_7_9_11_b25_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4122)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4118)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4116)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4115)
            · exact ok_root_7_9_11_b25_b16
            · exact ok_root_7_9_11_b25_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4117)
            · exact ok_root_7_9_11_b25_b18
            · exact ok_root_7_9_11_b25_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4120)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4119)
            · exact ok_root_7_9_11_b25_b20
            · exact ok_root_7_9_11_b25_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4121)
            · exact ok_root_7_9_11_b25_b22
            · exact ok_root_7_9_11_b25_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4165)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4148)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4123)
            · exact ok_root_7_9_11_b25_b24
            · exact ok_root_7_9_11_b25_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4149)
            · exact ok_root_7_9_11_b25_b26
            · exact ok_root_7_9_11_b25_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4199)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4166)
            · exact ok_root_7_9_11_b25_b28
            · exact ok_root_7_9_11_b25_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4200)
            · exact ok_root_7_9_11_b25_b30
            · exact ok_root_7_9_11_b25_b31

theorem ok_root_7_9_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_11.l suffix4222 = some suffix4223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_11.l ([1831394030913260498] ++ tail) = some tail from by
      intro tail
      rfl) suffix4223
  | decide +kernel

theorem ok_root_7_9_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_11.r suffix4223 = some suffix4232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.l T4_9.r T5_11.r ([0, 2489786550812940346, 13, 2057035661136194386, 2678866815866108626, 800681766263922326, 1795862617588243654, 2903567487475042490, 2453076399385598730] ++ tail) = some tail from by
      intro tail
      rfl) suffix4232
  | decide +kernel

theorem ok_root_7_9_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_11.l suffix4232 = some suffix4233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_11.l ([5985009431922986] ++ tail) = some tail from by
      intro tail
      rfl) suffix4233
  | decide +kernel

theorem ok_root_7_9_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_11.r suffix4233 = some suffix4263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.l.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_9.l T5_11.r ([0, 5593970442897682, 419705577797085242, 556040620935248346, 5180313368505018, 175649069176179346, 21, 78324808630926542, 13, 1531672472877565546, 13, 1022325600601917762, 1337859358915713362, 717308189214649170, 0, 13, 13, 13, 348611155025689530, 13, 13, 13, 13, 13, 13, 13, 13, 13, 17, 708015117976144722] ++ tail) = some tail from by
      intro tail
      rfl) suffix4263
  | decide +kernel

theorem ok_root_7_9_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_11.l suffix4263 = some suffix4263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.l.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4263
  | decide +kernel

theorem ok_root_7_9_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_11.r suffix4263 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_9.r.v).add T5_11.r.v) T1_10.r T2_6.r T3_7.r T4_9.r T5_11.r ([1020228040611224690] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_7_9_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_9.v).add T5_11.v) T1_10 T2_6 T3_7 T4_9 T5_11 suffix3252 = some suffix4264 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_6 T3_7 T4_9 T5_11 suffix3253 = some suffix4264
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3807)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3271)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3271)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3270)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3261)
            · exact ok_root_7_9_11_b0
            · exact ok_root_7_9_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3270)
            · exact ok_root_7_9_11_b2
            · exact ok_root_7_9_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3271)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3271)
            · exact ok_root_7_9_11_b4
            · exact ok_root_7_9_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3271)
            · exact ok_root_7_9_11_b6
            · exact ok_root_7_9_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3794)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3313)
            · exact ok_root_7_9_11_b8
            · exact ok_root_7_9_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3795)
            · exact ok_root_7_9_11_b10
            · exact ok_root_7_9_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3807)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3806)
            · exact ok_root_7_9_11_b12
            · exact ok_root_7_9_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3807)
            · exact ok_root_7_9_11_b14
            · exact ok_root_7_9_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3818)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3816)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3815)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3809)
            · exact ok_root_7_9_11_b16
            · exact ok_root_7_9_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3815)
            · exact ok_root_7_9_11_b18
            · exact ok_root_7_9_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3818)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3817)
            · exact ok_root_7_9_11_b20
            · exact ok_root_7_9_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3818)
            · exact ok_root_7_9_11_b22
            · exact ok_root_7_9_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4222)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3829)
            · exact ok_root_7_9_11_b24
            · exact ok_root_7_9_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4223)
            · exact ok_root_7_9_11_b26
            · exact ok_root_7_9_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4263)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4233)
            · exact ok_root_7_9_11_b28
            · exact ok_root_7_9_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4263)
            · exact ok_root_7_9_11_b30
            · exact ok_root_7_9_11_b31

theorem ok_root_7_9 : run_root_7 T4_9 suffix2840 = some suffix4264 := by
  have h12 : allH [] run_root_7_9 suffix4264 = some suffix4264 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

theorem ok_root_7_10 : run_root_7 T4_10 suffix4264 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix4266 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2476 = some suffix4266 := by
  have h12 : allH [] run_root_7 suffix4266 = some suffix4266 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix4266 = some suffix4273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2290857022013497350, 2605977474954272774, 256713269898389706, 0, 0, 0, 5171861145078282] ++ tail) = some tail from by
      intro tail
      rfl) suffix4273
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4273 = some suffix4284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 7646771943900030, 791105955745505286, 6028836020389786, 121605933963244650, 0, 0, 1703718396135583750, 1279029985922699742, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4284
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4284 = some suffix4305 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([21, 0, 0, 869203085348268674, 0, 653030647042115386, 5145524775265922, 320160193250722850, 770124056688437242, 0, 446304963314657194, 1188958684543986058, 5620410584672026, 149472008129234090, 292874712644634786, 5092877190818354, 698066720549832362, 1765418792314721290, 17, 2449965226870703810, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4305
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4305 = some suffix4333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([582689978280845310, 0, 0, 17, 1, 0, 17, 0, 1576267762607090666, 1504210271590066802, 1094382740097756262, 17, 1513217037233302514, 1981591140324642022, 2756209864075757514, 2765216729408890570, 0, 0, 0, 17, 17, 17, 17, 0, 17, 17, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4333
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_6.v) T1_10 T2_6 L3 L4 L5 suffix0 = some suffix4333 := by
  have h12 : allH [] run_root suffix4333 = some suffix4333 := rfl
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


end MUB6Joint.Seed0Native.Slab10_06
