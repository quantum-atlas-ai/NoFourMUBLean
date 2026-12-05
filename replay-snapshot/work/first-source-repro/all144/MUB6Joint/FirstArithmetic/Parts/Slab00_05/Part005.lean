import MUB6Joint.FirstArithmetic.Parts.Slab00_05.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_5_7 : run_root_5_5 T5_7 suffix4567 = some suffix4567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4567
  | decide +kernel

theorem ok_root_5_5_8 : run_root_5_5 T5_8 suffix4567 = some suffix4567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4567
  | decide +kernel

theorem ok_root_5_5_9 : run_root_5_5 T5_9 suffix4567 = some suffix4567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4567
  | decide +kernel

theorem ok_root_5_5_10 : run_root_5_5 T5_10 suffix4567 = some suffix4567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4567
  | decide +kernel

theorem ok_root_5_5_11 : run_root_5_5 T5_11 suffix4567 = some suffix4567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4567
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix3673 = some suffix4567 := by
  have h12 : allH [] run_root_5_5 suffix4567 = some suffix4567 := rfl
  have h11 := prepend (f := run_root_5_5) ok_root_5_5_11 h12
  have h10 := prepend (f := run_root_5_5) ok_root_5_5_10 h11
  have h9 := prepend (f := run_root_5_5) ok_root_5_5_9 h10
  have h8 := prepend (f := run_root_5_5) ok_root_5_5_8 h9
  have h7 := prepend (f := run_root_5_5) ok_root_5_5_7 h8
  have h6 := prepend (f := run_root_5_5) ok_root_5_5_6 h7
  have h5 := prepend (f := run_root_5_5) ok_root_5_5_5 h6
  have h4 := prepend (f := run_root_5_5) ok_root_5_5_4 h5
  have h3 := prepend (f := run_root_5_5) ok_root_5_5_3 h4
  have h2 := prepend (f := run_root_5_5) ok_root_5_5_2 h3
  have h1 := prepend (f := run_root_5_5) ok_root_5_5_1 h2
  have h0 := prepend (f := run_root_5_5) ok_root_5_5_0 h1
  exact h0

theorem ok_root_5_6 : run_root_5 T4_6 suffix4567 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([0, 0, 3360369076513110306, 0, 17, 3563382439609767602, 0, 3090593908208441210, 3850584909325501786, 3508311839711614866, 3545585031437464238, 3099729110348338514, 5, 4607470906556708922, 4067329771388803674, 3645209167918011946, 3226480238665930778, 3816327219781834570, 0, 5, 5, 0, 3539837348799085502, 0, 3053448611855595898, 2567060040591968994, 2550162772893636538, 13, 3733958330599611454, 3472283977061146246, 2920165352656607634, 2595686633365838642, 1891775723729063182, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix4602 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix4602 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix4602 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix4602 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix4602 = some suffix4602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4602
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3580 = some suffix4602 := by
  have h12 : allH [] run_root_5 suffix4602 = some suffix4602 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix4602 = some suffix4699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2445450903776769122, 567011313149026430, 2471477846952535618, 971265953015431806, 2713840995612633098, 2317445063474408090, 364788296276568926, 8402671959399838, 2425285663167160870, 3226662015244314394, 0, 9, 9, 3451921522813437578, 9, 3451544205640603650, 3510679252402870034, 0, 2199886191787383810, 3055412748612540770, 5, 2110217908793928530, 727982680197455382, 0, 9, 9, 9, 9, 9, 0, 9, 9, 9, 647104000722115210, 9, 1741110193170683698, 5, 5, 9, 5, 1966798617205283418, 1570368148857691010, 2704967803982583642, 2371631423195977946, 5, 3136732817237481682, 5, 2587845759664593666, 2083944571238096166, 3425463651912390666, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3380577669979576058, 5, 0, 7372804258819446, 0, 7461332820048910, 1051954249103055170, 989360211397451006, 5, 1425735322007772098, 998899101225459470, 0, 5, 5, 5, 1543660416603790462, 0, 0, 3379505173805144090, 3834878635039265898, 0, 9, 2632427691885728890, 3209054972696073490, 5, 5, 5, 3582896949205931554, 0, 5, 5, 3574136289387091298, 5, 0, 0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4699
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4699 = some suffix4700 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1875866570418156246] ++ tail) = some tail from by
      intro tail
      rfl) suffix4700
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4700 = some suffix4700 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4700
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4700 = some suffix4701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4701
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4701 = some suffix4711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 3127858495047604058, 0, 0, 0, 1252000008245723238, 3351434249583467274, 2090479466114669282, 2649475171215219742] ++ tail) = some tail from by
      intro tail
      rfl) suffix4711
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4711 = some suffix4876 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1334679570171010670, 233886713306967878, 2588731676179831918, 837666663062765462, 21, 5, 2813630036937022394, 1742888921979010878, 8326367928110510, 0, 21, 0, 21, 21, 3589464928601250474, 1053072661956676958, 0, 21, 8010718366165562, 7904761070676778, 234059644616837978, 8353198295575474, 621492675205360482, 0, 0, 17, 21, 21, 21, 8521766996141410, 17, 17, 0, 648517457450561974, 1427613380301123590, 17, 0, 17, 621494826850099910, 17, 17, 0, 2165869021636370438, 17, 0, 21, 21, 21, 8793440380008250, 21, 756547714090531194, 21, 21, 17, 513407927649511506, 21, 1202457635013728690, 17, 21, 0, 1381987477903627594, 1814948356543984214, 2985268876527702350, 2553036274235454882, 1229480543079354470, 2031112471194879218, 2535004768870463218, 0, 8300430964861346, 1008803166074774810, 414327436711233554, 2040127236230972214, 13, 1949711198927918978, 13, 2715173602384872962, 441349810989249374, 1634803446121742702, 1256411943363294706, 2319041553373369450, 17, 17, 17, 17, 612485252268919674, 2040126685217335322, 17, 17, 17, 17, 17, 1535723638973626090, 17, 17, 0, 2544531084632297654, 3255537365102440454, 3084760549996249094, 3310141581859484478, 3845587161339990414, 3882098494742417814, 4142930019942117382, 2129901067032604678, 2724673931460956526, 3400152114510868486, 2544531281856291694, 3328122775598399750, 17, 3530705362768945158, 3111983859436164394, 3476257151120315382, 3593868710955926454, 4080257989782495590, 17, 17, 2724674394947654574, 3310142063557706286, 3791957391301537798, 21, 1661825574361690862, 1535723502247703746, 2931840038686920782, 351278710569322674, 17, 17, 963767314617788746, 2391127298644313738, 2130198995910641458, 2958861760354526282, 21, 17, 3030919354518536870, 0, 3274114069211205798, 3220071019258520214, 0, 2147728846418004050, 0, 1, 0, 2886803914846306630, 13, 3318682340991255626, 3998901806827545038, 3084653490218902150, 17, 17, 17, 17, 17, 3909120488380981382, 4611031068581609774, 4205857013447426054, 3638763370085597438, 1, 17, 3701955240126595606, 17, 17, 3936098569142386694, 0, 1, 3463265039369756830, 2459484364120022198, 2495723820644572606] ++ tail) = some tail from by
      intro tail
      rfl) suffix4876
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_5.v) T1_0 T2_5 L3 L4 L5 suffix0 = some suffix4876 := by
  have h12 : allH [] run_root suffix4876 = some suffix4876 := rfl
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


end MUB6Joint.Seed0Native.Slab00_05
