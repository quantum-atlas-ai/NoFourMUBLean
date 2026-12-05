import MUB6Joint.FirstArithmetic.Parts.Slab09_06.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix2 = some suffix453 := by
  have h12 : allH [] run_root_0_8 suffix453 = some suffix453 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0

noncomputable def run_root_0_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_6.v).add T3_0.v).add T4_9.v).add v.v) T1_9 T2_6 T3_0 T4_9 v

theorem ok_root_0_9_0 : run_root_0_9 T5_0 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_1 : run_root_0_9 T5_1 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_2 : run_root_0_9 T5_2 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_3 : run_root_0_9 T5_3 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_4 : run_root_0_9 T5_4 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_5 : run_root_0_9 T5_5 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_6 : run_root_0_9 T5_6 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_0_9_7 : run_root_0_9 T5_7 suffix453 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_0_9_8 : run_root_0_9 T5_8 suffix454 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_8 ([0, 7742110868687722, 7974179856465126, 0, 21, 6749321146820082, 0, 21, 322193863128977406, 7443206739069562, 1060862631011786750, 988770655240400894, 1114281055192858622, 5043763259071958, 0, 1, 1622732130332733438, 1, 1658875422262751230, 1, 2684636654644580350, 3297310534690000894, 2504826929477439486, 1, 17, 1, 1739694147748507646, 0, 21, 2383, 21, 7821422519764282, 2407, 21, 7442964996930806, 21, 6660260138528054, 21, 21, 115264550592314390, 21, 69659280002762082, 2411, 6538747698841658, 978107029969031166, 145222175517832922, 2407, 7013135062763034, 2411, 6203929815967626, 986295347253506022, 1180645245254373374, 5, 1577215707374943382, 21, 1288933112201027582, 0, 2383, 2910752156223385598, 1821224412324835326, 2748710779609149438, 2383, 3055174829388721798, 2082714063715000190, 2884073528568254102, 1884001553034686462, 2883580878949765118, 1848061086111600638, 2181510960403644414, 3063988351388393238, 2073460367831597054, 2901920655281590030, 2383, 3509155260577001390, 523019188917497854, 3279656534973419454, 2407, 3473552713292819926, 2415, 3279994866727611926, 2900843778709843966, 3481966365297217534, 2675963070586810366, 1, 2206774496071777386, 3473381043450162782, 2901397674293874502, 3288843607459090046, 6098837260697038, 0, 1803245387023339518, 1, 2019637632839823238, 2757999324849335974, 21, 1, 1992422332134604798, 1, 2550192460707893246, 3090641775965015998, 2712620710444428974, 3117944565238476350, 2559586387123195606, 2982907022470917718, 2703393437065629542, 3126810915335851670, 1, 779560094172970198, 2612375315073925118, 2288591663191736246, 6538675885268742, 0, 5, 21, 0, 232868734778210802, 1975119364809989662, 21, 1866884372179099038, 1866566609586355790, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2407, 5, 2415, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 2542476109295893590, 3136485681358109934, 2389231190842793230, 2974347607917178158, 5, 3208710242249898946, 5, 3055561771582684190, 5, 3145325613111631230, 2371005458467700214, 2992221140089413030, 5, 5, 5, 5, 2407, 3464844332093049982, 2415, 3289256920752065750, 3334661639969151506, 3474062448601996154, 3100466024029756162, 3316463056081357794, 3253016364666428590, 3473693072824491270, 3000911920513686846, 3307130461514231110, 5, 3482928790109395970, 5, 3325338202271710286, 0, 21, 5, 21, 21, 1830495399202946134, 1767427652751498558, 5, 5, 5, 21, 5, 5, 5, 0, 2290081991073422710, 2848247033099038046, 2199966258578898358, 9, 5, 9, 5, 9, 2262893078563388974, 2857130966792498622, 5, 5, 2821014629750041838, 3145185850580167958, 2676934772075040070, 9, 2920313483359853474, 9, 9, 9, 2811822549333228950, 3163068204615216502, 2667769105707085270, 3037020303276051862, 5, 3190265569621257350, 5, 9, 5, 3100369335726168674, 5, 2884188144066157258, 5, 2946362709118999918, 5, 2658401154969935118, 5, 5, 5, 5, 21, 0, 21, 2478794178225527854, 5, 9, 2442395782091209966, 5, 1441255039057263806, 2090547277583088474, 1874489230814608346] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_0_9_9 : run_root_0_9 T5_9 suffix699 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_9 ([0, 989604941207244798, 1939626477451493166, 0, 2659156828854374398, 1, 1, 3153546683462152190, 3298009016129146454, 3527771650292878966, 3009981250764574166, 3360571038771449606, 3789323115572277246, 0, 1, 0, 2947492693538856414, 2740310081134300502, 3298307954443185310, 3460455064494853414, 3091213032385989742, 3280381714432117966, 3307499802932075410, 13, 9, 9, 3333993532035865918, 3126960225579457750, 1, 3343273332864982062, 3172180871087258610, 3564345366992596438, 0, 9, 1, 9, 1, 9, 3271655981563923646, 3144556337224637814, 2964637253797002302] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_0_9_10 : run_root_0_9 T5_10 suffix740 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_0_9_11 : run_root_0_9 T5_11 suffix741 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix453 = some suffix741 := by
  have h12 : allH [] run_root_0_9 suffix741 = some suffix741 := rfl
  have h11 := prepend (f := run_root_0_9) ok_root_0_9_11 h12
  have h10 := prepend (f := run_root_0_9) ok_root_0_9_10 h11
  have h9 := prepend (f := run_root_0_9) ok_root_0_9_9 h10
  have h8 := prepend (f := run_root_0_9) ok_root_0_9_8 h9
  have h7 := prepend (f := run_root_0_9) ok_root_0_9_7 h8
  have h6 := prepend (f := run_root_0_9) ok_root_0_9_6 h7
  have h5 := prepend (f := run_root_0_9) ok_root_0_9_5 h6
  have h4 := prepend (f := run_root_0_9) ok_root_0_9_4 h5
  have h3 := prepend (f := run_root_0_9) ok_root_0_9_3 h4
  have h2 := prepend (f := run_root_0_9) ok_root_0_9_2 h3
  have h1 := prepend (f := run_root_0_9) ok_root_0_9_1 h2
  have h0 := prepend (f := run_root_0_9) ok_root_0_9_0 h1
  exact h0

theorem ok_root_0_10 : run_root_0 T4_10 suffix741 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([0, 0, 3056688539070647726] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix744 := by
  have h12 : allH [] run_root_0 suffix744 = some suffix744 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix744 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 7355941552076450, 0, 2658964087743920490, 2595826187296635354, 0, 3136486248293694266, 3055325110294522578, 3682246854116142590, 0, 0, 3173157392030338166] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix757 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4608180970916128866, 4431547237842518922] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix759 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 4609646000098289446, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix763 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix763 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3318515413811634182, 8582583028938866, 0, 738586214222066906, 8757766725572578, 675536008115385794, 774616225953706502, 0, 1904648815725421534, 1715699941439906806, 13, 13, 1652800084908462086, 4610838644609004338, 0, 17, 0, 17, 2972372851624597098] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_6.v).add T3_6.v).add v.v) T1_9 T2_6 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix782 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([7803914642902238, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix784 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix785 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_6_3 : run_root_6 T4_3 suffix785 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix785 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix785 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix785 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix785 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

noncomputable def run_root_6_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_6.v).add T3_6.v).add T4_8.v).add v.v) T1_9 T2_6 T3_6 T4_8 v

theorem ok_root_6_8_0 : run_root_6_8 T5_0 suffix787 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_0 ([0, 2975674296290198994, 3174056980316980190, 0, 4385037097734291526, 13, 3681446412603664066] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_1 : run_root_6_8 T5_1 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_2 : run_root_6_8 T5_2 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_3 : run_root_6_8 T5_3 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_4 : run_root_6_8 T5_4 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_5 : run_root_6_8 T5_5 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_6 : run_root_6_8 T5_6 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_7 : run_root_6_8 T5_7 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_8 : run_root_6_8 T5_8 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_6_8_9 : run_root_6_8 T5_9 suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_6_8_10 : run_root_6_8 T5_10 suffix795 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_8 T5_10 ([0, 21, 8634265804814106, 8160079378204922, 0, 8370679132059554, 225175754050401666, 17, 17, 21, 8141921145563186, 21, 8529120701237546, 8545668708260258, 13, 9003374078057186, 1062651606453905706, 21, 8228795415968298, 21, 8704067378031458, 21, 27018203410068174, 17, 17, 21, 21, 21, 21, 495198053758621106, 8819441785043218, 720572166901684034, 21, 7983449385523274, 21, 8405897544919394, 21, 21, 0, 21, 21, 21, 21, 21, 21, 216159594612881978, 8361681066085002, 8327403125715974, 8055015720711970, 0, 225054235945693190, 17, 21, 7940667190973626, 21, 8275064351737274, 729113620230697838, 729580134494516458, 7882925424539234, 21, 8309750096918434, 7993933241545174, 8381089663103798, 7848324883248054, 8380693930915162, 7584571393476290, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 8467267385547306, 0, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_6_8_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.l T4_8.l T5_11.l suffix880 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.l T4_8.l T5_11.l ([1044646005052474722] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_6_8_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.l T4_8.l T5_11.r suffix881 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_6_8_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.l T4_8.r T5_11.l suffix881 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.l T4_8.r T5_11.l ([0, 1490344038667985962, 17, 170956474261620314, 522413750534186954, 13, 13, 13, 1210892162894727594, 13, 1143910413171470478, 17, 17, 8616786139304926, 1044725514573136062, 144112116061062482, 1292529664905864014, 1796210580780242098, 13, 1688819080593716562, 2562077604021118018, 593731888644191898, 13, 387305323111507954, 1769496846589593146] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_6_8_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.l T4_8.r T5_11.r suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.l T4_8.r T5_11.r ([2093826388634420362] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_6_8_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.r T4_8.l T5_11.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.r T4_8.l T5_11.l ([8537311644805034] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_6_8_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.r T4_8.l T5_11.r suffix908 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_6_8_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.r T4_8.r T5_11.l suffix908 = some suffix918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.l T3_6.r T4_8.r T5_11.l ([0, 8501603453643830, 21, 21, 8907474154751578, 7636012908808434, 593322871098189690, 8098009256962554, 288023676217968914, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix918
  | decide +kernel

theorem ok_root_6_8_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.r T4_8.r T5_11.r suffix918 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.l T3_6.r T4_8.r T5_11.r ([1274496712204740298] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_6_8_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.l T4_8.l T5_11.l suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.l T4_8.l T5_11.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_6_8_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.l T4_8.l T5_11.r suffix920 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_6_8_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.l T4_8.r T5_11.l suffix920 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.l T4_8.r T5_11.l ([0, 13, 13, 13, 13, 1462759489914431962, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_6_8_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.l T4_8.r T5_11.r suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.l T4_8.r T5_11.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_6_8_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.r T4_8.l T5_11.l suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.r T4_8.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_6_8_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.r T4_8.l T5_11.r suffix928 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.r T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_6_8_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.r T4_8.r T5_11.l suffix928 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.l T2_6.r T3_6.r T4_8.r T5_11.l ([0, 13, 13, 107219983077862526, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_6_8_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.r T4_8.r T5_11.r suffix933 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.l T2_6.r T3_6.r T4_8.r T5_11.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_6_8_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.l T4_8.l T5_11.l suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.l T4_8.l T5_11.l ([477378166444871742] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_6_8_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.l T4_8.l T5_11.r suffix936 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.l T4_8.l T5_11.r ([2111779858763595782] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_6_8_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.l T4_8.r T5_11.l suffix937 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.l T4_8.r T5_11.l ([0, 1, 17, 17, 8512010169200870, 1327820169932513286, 18012047797985894, 1161926027105361958, 1580539416353435750, 2570935450360713222, 1643810305403630254, 2562544131732705406, 125507670781195038, 1517075365740744886, 180140641801803026, 1454658727023854230, 782621616419115014, 459075166898540550, 1, 1814886347076882438, 1, 665527295812825270, 1831752582145896454, 270213531502940542, 1625462338879606790] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_6_8_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.l T4_8.r T5_11.r suffix962 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.l T4_8.r T5_11.r ([0, 3219673887837601798, 2723705865905283078, 2715631000719040550, 1, 2588810300935921670, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_6_8_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.r T4_8.l T5_11.l suffix969 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.r T4_8.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_6_8_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.r T4_8.l T5_11.r suffix970 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.r T4_8.l T5_11.r ([899942364510097414] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_6_8_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.r T4_8.r T5_11.l suffix971 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.l T3_6.r T4_8.r T5_11.l ([0, 21, 8028414634828382, 21, 8609188307526590, 21, 7443164360185634, 61828442227045442, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7689488988162714, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6879991207188538, 21, 7839382969575714, 21, 21, 21, 21, 0, 196532888804615754, 1182803494753289386, 8442217208334106, 17, 21, 21, 7787209462208626, 529235035672283178, 13, 8238416783223146, 1237817382955124410, 21, 21, 214529566278158882, 16626741819138934, 1182997318037701070, 8688928384517314, 837667747923857814, 21, 340252922709018154, 21, 7888664945080010, 304178379995297154, 1596720217603433358, 8485278090438346, 1044831436963472030, 21, 591934673360693138, 21, 7522673728432250, 21, 21, 7584219796728050, 7532173253989182, 413058347285028870, 7941294272455778, 8574699552841774, 21, 21, 21, 21, 7250217132299482, 43524756070092806, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6977031409440202, 21, 8108032687785770, 21, 21, 21, 21, 21, 196903654764498950, 21, 8927396357431734, 21, 21, 21, 21, 21, 817660551822832486, 21, 8662735490986918, 21, 21, 21, 21, 0, 350051855892275206, 1624350424564015110, 216171634033918350, 1391346927820734470, 21, 367345172685505486, 21, 8108932200449130, 691593994483790382, 1903079719171428358, 54040801607385790, 1634575194958168070, 6467176625022842, 600933308450989418, 8107479974495766, 2423, 1435173246364065798, 1, 1116583811595968518, 1994371931970502662, 7066367461770038, 574607881935306798, 7941977372656810, 8549346669969478, 1560815728511111174, 2425462799308378118, 1107646194604249094, 2273506400387219462, 6414683493332154, 790049600486740462, 7558732945270338, 8046977155817958, 21, 6748994989426154, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6089443268757170, 21, 7022223543879602, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_6_8_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.r T4_8.r T5_11.r suffix1146 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.l.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.l T3_6.r T4_8.r T5_11.r ([0, 1714438184490443430, 1427434734465418022, 269183909883242386, 1462876412911157254, 1813210479052439558, 0, 1, 2255633186880192518, 737876798788374982, 2731707042110373894, 3173051215506669574, 2696879340714319878, 3219006712318615558, 1479196739719537622, 1007568287910175614, 2020816562697544134, 1, 1596889580770885638, 1327716511037562886, 1, 2911833984091291654, 1, 2876707146872004614, 1, 1776425785321308270, 2488091309028737030, 1408525431872389126, 2372053687579631622, 2768672923506728966, 0, 115161159968196554, 16716407849587662, 816816446559814946, 106242282421134698, 1079028469176828854, 21, 1732489317853717118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_6_8_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.l T4_8.l T5_11.l suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.l T4_8.l T5_11.l ([1625021018398815586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_6_8_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.l T4_8.l T5_11.r suffix1185 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.l T4_8.l T5_11.r ([2741487115583546642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_6_8_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.l T4_8.r T5_11.l suffix1186 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.l T4_8.r T5_11.l ([0, 2165883980857538050, 13, 1228180883504961290, 13, 891338898485721202, 2165321031901726402, 13, 3147914990296240302, 2335908113904824862, 1017299963563996610, 2138915160205415078, 2696336768859764602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_6_8_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.l T4_8.r T5_11.r suffix1199 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.l.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.l T4_8.r T5_11.r ([0, 13, 13, 13, 13, 13, 13, 3182435259005653350, 3156236095401808342, 3827061334024470718, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_6_8_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.r T4_8.l T5_11.l suffix1211 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.r T4_8.l T5_11.l ([7424314173167378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_6_8_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.r T4_8.l T5_11.r suffix1212 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.l.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.r T4_8.l T5_11.r ([2650350796338587114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_6_8_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.r T4_8.r T5_11.l suffix1213 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.l.v) T1_9.r T2_6.r T3_6.r T4_8.r T5_11.l ([0, 7230988689824074, 1254621939963910066, 0, 21, 13, 21, 7406583578721638, 21, 21, 21, 13, 13, 13, 21, 681908863913425394, 21, 7556640584416194, 21, 21, 21, 21, 13, 21, 1173354946377022606, 21, 21, 0, 13, 13, 13, 13, 13, 13, 6809094516550934, 13, 13, 13, 13, 1442972679714797618, 13, 989410938391615890, 1656598992796505750, 5832513930435338, 969655404704512298, 6879870913776578, 178086128822823682, 13, 13, 13, 13, 13, 13, 366638756779392518, 13, 6641797236488706, 21, 7451337829165850, 692199750685408430, 13, 718711176026860782, 141996758510073602, 1114676692678341818, 7733460101232778, 0, 1740289977830340162, 2514882176185529318, 2423, 1526491582456800050, 5735997241284962, 960516401493890882, 2423, 2423, 2307461703287175218, 13, 2173215593304422722, 2857727484017268610, 1140497511790672482, 1757384626956908810, 384688708558781622, 1110625498544060942, 2163699235063592042, 2866251577524482550, 2423, 1760472934515732634, 708412373014148898, 1370326752961754282, 2423, 2423, 3082107304749823306, 2479513771144378210, 3236144313083622738, 1505373082162821322, 2063717877512402770, 952239662288599634, 2423, 21, 6167619828275146, 21, 0, 21, 167778245967579610, 21, 6546298377595570, 21, 21, 21, 21, 21, 509448336088709978, 21, 5938264279203054, 21, 21, 21, 203600506599618626, 21, 2423, 21, 21, 21, 21, 21, 725489425680693714, 21, 2423, 21, 21, 21, 21, 2073564587986008098, 493901299029375882, 0, 13, 13, 13, 13, 1523835204605574302, 13, 3334818772845189058, 13, 1785123671405230874, 2397542311169882586, 13, 21, 6826110461099174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_6_8_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.r T4_8.r T5_11.r suffix1359 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_6.r.v).add T3_6.r.v).add T4_8.r.v).add T5_11.r.v) T1_9.r T2_6.r T3_6.r T4_8.r T5_11.r ([0, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1497640785282148466, 13, 13, 13, 13, 13, 13, 13, 13, 3110509606575506930, 863248577644833354, 13, 13, 13, 13, 2452157228815848062, 3510423976477196598, 0, 3217505282309026374, 3825544008779927686, 3389943889324335574, 4114988288205873158, 1892902253257512306, 2577555027043099638, 2423, 2578654495720309654, 13, 13, 13, 13, 13, 13, 2423, 13, 3510301354318598150, 3753592774703869958, 3556542723784765446, 3844597393075527686, 2226010442037965366, 2955760810518073550, 2423, 2427, 3618017785046537142, 13, 3799085359195329470, 4231430923758072414, 2703114272052868490, 3306622898973447134, 2423, 2427, 3416886322858893870, 1226413841059214818, 0, 951483651477653586, 366807623168641394, 1281091046773229474, 6335501751274218, 13, 13, 762472169529543538, 1730860438623054162, 23803735249882246, 825514743176432378, 1077430681215157906, 1766591366775350554, 2423, 2427, 392840055605520618, 6282922694740442, 510677225014184066, 1450577547266635802, 2144307828921603722, 2423, 2427, 662553977341229570, 1279643831774365874, 5675193589164938, 798361384405764578, 0, 13, 2172865629111477174, 2693879027934999850, 2676625414161859930, 3262199124994302926, 1523537664255469642, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2938044609730279506, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1793457404147120858, 13, 1013314975604407090, 13, 221094745915039142, 1198569310381005690, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_6_8_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_6.v).add T3_6.v).add T4_8.v).add T5_11.v) T1_9 T2_6 T3_6 T4_8 T5_11 suffix879 = some suffix1515 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_6 T3_6 T4_8 T5_11 suffix880 = some suffix1515
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix935)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix919)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix907)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix881)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix881)
            · exact ok_root_6_8_11_b0
            · exact ok_root_6_8_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
            · exact ok_root_6_8_11_b2
            · exact ok_root_6_8_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix908)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix908)
            · exact ok_root_6_8_11_b4
            · exact ok_root_6_8_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix918)
            · exact ok_root_6_8_11_b6
            · exact ok_root_6_8_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix928)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix920)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix920)
            · exact ok_root_6_8_11_b8
            · exact ok_root_6_8_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix927)
            · exact ok_root_6_8_11_b10
            · exact ok_root_6_8_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix928)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix928)
            · exact ok_root_6_8_11_b12
            · exact ok_root_6_8_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix933)
            · exact ok_root_6_8_11_b14
            · exact ok_root_6_8_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1184)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix969)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix936)
            · exact ok_root_6_8_11_b16
            · exact ok_root_6_8_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix962)
            · exact ok_root_6_8_11_b18
            · exact ok_root_6_8_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix971)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix970)
            · exact ok_root_6_8_11_b20
            · exact ok_root_6_8_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1146)
            · exact ok_root_6_8_11_b22
            · exact ok_root_6_8_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1211)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1186)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1185)
            · exact ok_root_6_8_11_b24
            · exact ok_root_6_8_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
            · exact ok_root_6_8_11_b26
            · exact ok_root_6_8_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1213)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1212)
            · exact ok_root_6_8_11_b28
            · exact ok_root_6_8_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1359)
            · exact ok_root_6_8_11_b30
            · exact ok_root_6_8_11_b31

theorem ok_root_6_8 : run_root_6 T4_8 suffix787 = some suffix1515 := by
  have h12 : allH [] run_root_6_8 suffix1515 = some suffix1515 := rfl
  have h11 := prepend (f := run_root_6_8) ok_root_6_8_11 h12
  have h10 := prepend (f := run_root_6_8) ok_root_6_8_10 h11
  have h9 := prepend (f := run_root_6_8) ok_root_6_8_9 h10
  have h8 := prepend (f := run_root_6_8) ok_root_6_8_8 h9
  have h7 := prepend (f := run_root_6_8) ok_root_6_8_7 h8
  have h6 := prepend (f := run_root_6_8) ok_root_6_8_6 h7
  have h5 := prepend (f := run_root_6_8) ok_root_6_8_5 h6
  have h4 := prepend (f := run_root_6_8) ok_root_6_8_4 h5
  have h3 := prepend (f := run_root_6_8) ok_root_6_8_3 h4
  have h2 := prepend (f := run_root_6_8) ok_root_6_8_2 h3
  have h1 := prepend (f := run_root_6_8) ok_root_6_8_1 h2
  have h0 := prepend (f := run_root_6_8) ok_root_6_8_0 h1
  exact h0

noncomputable def run_root_6_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_6.v).add T3_6.v).add T4_9.v).add v.v) T1_9 T2_6 T3_6 T4_9 v

theorem ok_root_6_9_0 : run_root_6_9 T5_0 suffix1515 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_0 ([0, 2904818602169512790, 3246466417941218346, 0, 13, 4611294685951570334, 3628947790626821522, 3943745905724442194, 4295866702988343274, 3709382803668002882, 3845427867814992498, 3309236835875560002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_1 : run_root_6_9 T5_1 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_2 : run_root_6_9 T5_2 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_3 : run_root_6_9 T5_3 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_4 : run_root_6_9 T5_4 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_5 : run_root_6_9 T5_5 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_6 : run_root_6_9 T5_6 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_7 : run_root_6_9 T5_7 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_8 : run_root_6_9 T5_8 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_9 : run_root_6_9 T5_9 suffix1527 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_6_9_10 : run_root_6_9 T5_10 suffix1527 = some suffix1564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_10 ([0, 8300833668819530, 0, 17, 17, 21, 405320442176318606, 17, 17, 21, 9004297411283730, 17, 17, 0, 21, 21, 21, 54040542850821534, 396312830446128042, 1274515671255633462, 8599226756352954, 369292121244208678, 0, 17, 8881770232301890, 27019897551894346, 0, 21, 21, 21, 21, 324256176129882626, 0, 21, 21, 21, 45033634551532982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1564
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_06
