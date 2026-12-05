import MUB6Joint.FirstArithmetic.Parts.Slab08_10.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_10_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_10.l T5_5.r suffix1915 = some suffix2117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_10.l T5_5.r ([0, 3047670316996831954, 0, 4610551465024365706, 13, 4206111368159488010, 13, 4611172138691609978, 4539483370465994162, 4610775867930134122, 13, 13, 4420898766558528826, 3772521157806339586, 4069169395064190658, 3638279583861303754, 3066208082127448514, 3484413926905784818, 4611013603252799042, 4115837065582134970, 4529319408483018618, 3835844230940280786, 3065882626962835570, 3637140490176096962, 3219761478190325390, 3209940640164318726, 4188343638067420406, 3175033395459599274, 4079298094797680182, 3273206538267118742, 2479847328737266774, 13, 13, 0, 2875609941767817690, 13, 13, 2207, 3263016266342930210, 3672113756796663818, 13, 2207, 2291171132606270386, 2893879426555145178, 13, 2207, 2207, 2207, 2231, 2091156774855224358, 1830440577324976994, 13, 2207, 2207, 3108095079075609090, 2685482391487830410, 2207, 1142102317854428838, 2019319082806791886, 1749586889975057766, 2207, 2207, 2207, 2207, 0, 2821892201220585386, 1975936750834830186, 2215, 2291272287190452602, 2822129695320877418, 13, 13, 2145736531392059642, 13, 13, 1007205434968575366, 13, 13, 2215, 1345036979236989738, 2082914834666375962, 1821969938943867650, 3298587666666253382, 2686608290605492986, 2183371061599469566, 1309927373769338678, 2588039306430935038, 1, 0, 2418130695990812238, 1914025956306853510, 2859068887696891862, 2309559364523494918, 2207, 2215, 2231, 2215, 5, 1769912034935291422, 2463035136971644622, 2031119949833412510, 2796197029817096954, 2508502794173135778, 3318754739469950102, 2922833169265302758, 1282146619394891726, 800617099696955390, 1677890931905011710, 1254930240536670206, 2207, 2207, 2207, 2207, 5, 873009958336077686, 1543417244774571958, 1142882261302509566, 1993822046609480758, 1489977139477355902, 2235, 2215, 0, 1490687204812910166, 1220268796822998518, 1976222623421525302, 13, 2215, 1941047244260404114, 2733029670280055658, 2309594548460473178, 1427638050964119070, 1643809986818781022, 2130199961685351354, 1769911604999531542, 2445451149354273998, 2040126805035035910, 386522934494433278, 71411311444897790, 899435702882545638, 809416486767873750, 2215, 216027653015211854, 2215, 1255299237779393942, 404881423804669950, 791794587769286654, 503678200016588798, 738587961096101702, 387306666176032550, 1143453714670772222, 720273168263581694, 0, 2957202499676474822, 13, 13, 4114530846094912606, 3353677596006493034, 3807696733533236162, 3299124227301239586, 1, 1, 1, 1, 3989578916347600502, 3463061675850419830, 4295088263759892206, 3466584245305355614, 1, 1, 1, 13, 3009812250565865470, 3032690570379026322, 3153535694600072894, 2667855020240358718, 1, 1, 1, 1, 2551616312522973182, 2083707495608504318, 1, 1, 0, 2867411981704047378, 13, 1, 2832522277694737862, 2363945606661442854, 2948731861119593630, 13, 13, 2056157119239515446, 1795168243127471270, 13, 1, 1, 1, 1624704795918618622, 1219626681965416438, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2117
  | decide +kernel

theorem ok_root_2_10_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.l T4_10.r T5_5.l suffix2117 = some suffix2118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.l T4_10.r T5_5.l ([4522190261666811902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2118
  | decide +kernel

theorem ok_root_2_10_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_10.r T5_5.r suffix2118 = some suffix2122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_10.r T5_5.r ([0, 3835465998327246382, 3397781301034356734, 2776750650957426270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2122
  | decide +kernel

theorem ok_root_2_10_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.r T4_10.l T5_5.l suffix2122 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.r T4_10.l T5_5.l ([0, 0, 4610095807563957354, 4610351229007452474, 4609805243756317586, 4607541352027404666, 0, 4608520861499630602, 4608900287003960906, 2207, 4608811243684365970, 4609146508588057398, 3904627554297800506, 4084770981190051298, 3850583413885798274, 4481088349216203526, 4436053336571402458, 2207, 4039735714573093274, 4282929493198104826, 4607357462424782218, 4607761674565034974, 4607250874188948882, 4607408044271954738, 4607664866111357838, 3717231825295252066, 0, 5, 4610378433405523706, 4609234692599257266, 4609691590994163706, 4609912412316882026, 21, 5, 5, 5, 4160167986809805186, 5, 4610255583936222938, 5, 2227, 4022487447479786346, 4355920614767205290, 5, 4608752303728637346, 4608096153128384282, 5, 5, 5, 3118869118640462626, 5, 3942764555578382578, 4608389580621086174, 4608611153856722514, 4607911112444586426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_2_10_5_b29_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l suffix2178 = some suffix2179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l ([4610332138358154410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2179
  | decide +kernel

theorem ok_root_2_10_5_b29_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r suffix2179 = some suffix2180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r ([4052496399713473546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2180
  | decide +kernel

theorem ok_root_2_10_5_b29_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l suffix2180 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l ([4609715836061255850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_2_10_5_b29_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r suffix2181 = some suffix2182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r ([3835562755703986186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2182
  | decide +kernel

theorem ok_root_2_10_5_b29_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l suffix2182 = some suffix2183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l ([4609884709863846078] ++ tail) = some tail from by
      intro tail
      rfl) suffix2183
  | decide +kernel

theorem ok_root_2_10_5_b29_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r suffix2183 = some suffix2184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r ([4241195886337470470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2184
  | decide +kernel

theorem ok_root_2_10_5_b29_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l suffix2184 = some suffix2184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2184
  | decide +kernel

theorem ok_root_2_10_5_b29_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r suffix2184 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r ([4402858725614752802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_2_10_5_b29_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l suffix2185 = some suffix2186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l ([4286641252794304546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2186
  | decide +kernel

theorem ok_root_2_10_5_b29_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r suffix2186 = some suffix2187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r ([3494130459953612698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2187
  | decide +kernel

theorem ok_root_2_10_5_b29_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l suffix2187 = some suffix2188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l ([4069777522112391818] ++ tail) = some tail from by
      intro tail
      rfl) suffix2188
  | decide +kernel

theorem ok_root_2_10_5_b29_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r suffix2188 = some suffix2189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r ([3529609170446420450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2189
  | decide +kernel

theorem ok_root_2_10_5_b29_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l suffix2189 = some suffix2190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l ([4205027485372581002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2190
  | decide +kernel

theorem ok_root_2_10_5_b29_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r suffix2190 = some suffix2191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r ([3610763019886158994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2191
  | decide +kernel

theorem ok_root_2_10_5_b29_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l suffix2191 = some suffix2192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2192
  | decide +kernel

theorem ok_root_2_10_5_b29_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r suffix2192 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.l T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r ([3547298882313447242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_2_10_5_b29_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l suffix2193 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.l ([0, 4608907240977634062, 4510267072059323006, 4608466929604621522, 4113580869077890330, 4608828913390604630, 4609162666600689798, 4608783992311599678, 2207, 2215, 2231, 2219, 4609506753114448438, 4609893291384545622, 4609075272202593198, 4609444183960433422, 4291935623682872362, 3761275414656316406, 3994697764603147946, 3599040214636263034, 4607408517114417446, 4400717321925029958, 4400022585278510006, 4238332257833579286, 2207, 2207, 2207, 2207, 2219, 2219, 4607628547743114314, 2219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_2_10_5_b29_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r suffix2225 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.l T5_5.r.r ([0, 3699988575047906338, 3155255330283918730, 3555512747275466218, 13, 4384334034948321446, 3835167344569610830, 4239866728424665806, 3798821647809508334, 2215, 3156112948606752306, 3727318035488732794, 3164517615766263650, 4610367622984798374, 4223440066476765566, 4609848138285240998, 4105752473942094790, 3010005447223498034, 2506077277771388514, 3054830337163810538, 2658962170548270978, 3707879572985868750, 3199421175218303790, 3689578975085982678, 5, 2215, 2219, 2219, 2452289168520796314, 2219, 2219, 2219, 2219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_2_10_5_b29_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l suffix2258 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.l ([0, 13, 4608757260191160138, 4149864752223786826, 3888383295128819794, 4609039104216700042, 3823560789650372642, 3472921832741124074, 4085051265959064866, 4174841620345297314, 3590252917178202402, 3958668640596179546, 3473088958072109522, 4589173751952979474, 4607521633098208578, 4337182243941250850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_2_10_5_b29_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r suffix2274 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.l T4_10.l.r T5_5.r.r ([3752870686506711274] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_2_10_5_b29_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l suffix2275 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.l ([0, 4428957795973754886, 21, 4609638728689754118, 4609286498505929086, 4544675348221349894, 4229924390755168262, 4580588962833232022, 4608280471861338238, 4356522665846026246, 4607831407361704526, 4608174016777597214, 1, 4563252799100776454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_2_10_5_b29_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r suffix2289 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.l T5_5.r.r ([0, 4294113363450556422, 4213303248708153350, 4545989027571953814, 5, 1, 4438783048358866950, 4340020077617942534, 4609593940670779646, 4519846918041366798, 1, 1, 21, 4483598901713817606, 4005100290318348294, 3699189423527686318, 4085808446782304622, 5, 1, 5, 5, 4068678896805376006, 3834843087322836998, 4572500920209764398, 3915502805195944390, 1, 1, 4329439125954957318, 4167617050337701894] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_2_10_5_b29_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l suffix2318 = some suffix2319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.l ([4607645984765441386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2319
  | decide +kernel

theorem ok_root_2_10_5_b29_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r suffix2319 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.l T3_2.r.r T4_10.l.r T5_5.r.r ([4050232471512413218] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_2_10_5_b29_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l suffix2320 = some suffix2353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.l ([0, 2215, 2215, 2231, 2215, 4610343042666652526, 4610830761637896854, 4609814718882710722, 4610245220358333482, 3575434569173702802, 3346172762330183834, 4088624500030437714, 3683572654105700674, 4196702941102945690, 3872628017734886794, 4376380213577119322, 4061374074999785026, 2207, 2207, 2207, 2207, 2227, 2215, 2227, 2227, 2606241656273377866, 2215, 2235, 2215, 3443841414671112058, 2215, 2227, 2227] ++ tail) = some tail from by
      intro tail
      rfl) suffix2353
  | decide +kernel

theorem ok_root_2_10_5_b29_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r suffix2353 = some suffix2386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.l T5_5.r.r ([0, 2215, 2895810819841959906, 4025861889533470690, 3201562360551651506, 4196798121875284742, 3728625563962573830, 4457557646684128282, 3998462678245119226, 2895812284323580130, 2499495087702673770, 3273964457765194130, 2850775149658065458, 3539510740804691410, 3192847497800107634, 3737307994969261690, 3408703148119082762, 2215, 2215, 2215, 2231, 2215, 2219, 2219, 2219, 2215, 2215, 2215, 2215, 2215, 2215, 2215, 2215] ++ tail) = some tail from by
      intro tail
      rfl) suffix2386
  | decide +kernel

theorem ok_root_2_10_5_b29_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l suffix2386 = some suffix2418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.l ([0, 4609593532462925970, 4610138005140539546, 4609073996173805946, 4222212616664332634, 4609356798160717290, 4609743302041666946, 4609320612944705202, 4313227624342292986, 3926247377301383650, 4501823950457653930, 4141922505850284690, 4520033057014114082, 4223085323181106946, 4609655907677300722, 4357788159147812810, 2231, 2231, 4535129357809519942, 3626558790464347074, 2235, 2231, 4607469676324087986, 4607864731518670930, 2235, 2231, 4446276640906268670, 2235, 4608183486423063242, 2235, 4608354430136191562, 2235] ++ tail) = some tail from by
      intro tail
      rfl) suffix2418
  | decide +kernel

theorem ok_root_2_10_5_b29_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r suffix2418 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.l T4_10.l.r T5_5.r.r ([0, 3790702681131169994, 3209817494289340722, 3628027737139329362, 13, 4610191236747662690, 4259270564385699338, 4609715775454607026, 3988482832601978714, 3539209985720543786, 3156632243366677178, 3781955120609979082, 3291159363891280610, 3917082028761556786, 3602023186640365482, 4078846074975791082, 3781845633303967826, 2231, 2231, 3037255742356986626, 2641334799351200458, 2231, 2231, 4185172269422573634, 3451718848992876682, 2231, 2231, 2231, 2461894500967992566, 2231, 2231, 2231, 2231] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_2_10_5_b29_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l suffix2451 = some suffix2472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.l ([0, 4609973787266261454, 4610316525438796022, 4609902671089467998, 1, 9, 9, 9, 9, 4609068464556581270, 4600509513599197190, 4608531323192132430, 4608935530940940822, 4321075131945787398, 4608856623843901590, 4348845560921691078, 4358419910180508230, 4609446919264900290, 4609965536197321622, 4592083568860643334, 4609596074814783902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2472
  | decide +kernel

theorem ok_root_2_10_5_b29_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r suffix2472 = some suffix2505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.l.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.l T5_5.r.r ([0, 4574652379456823398, 4187535904642986334, 4610262898326901214, 4376365550561235542, 1, 1, 4609973039750230166, 4610280559148945486, 9, 9, 9, 9, 9, 9, 9, 9, 2219, 2219, 2219, 2219, 4087177870154932230, 3907315042083745798, 4492114516342083590, 4294298785086427142, 3863348736597418606, 2239, 2239, 2239, 4268122990364893190, 4016242077618110478, 4610000389841240214, 4241021398667804942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2505
  | decide +kernel

theorem ok_root_2_10_5_b29_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l suffix2505 = some suffix2519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.l.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.l ([0, 21, 9, 21, 4608060191159084234, 4608433569653572566, 4608006435265434978, 21, 4608865694385726986, 4609305077828568362, 4608354911223170858, 4608759067386160770, 4609120591996584726, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2519
  | decide +kernel

theorem ok_root_2_10_5_b29_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r suffix2519 = some suffix2550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_10.l.r.v).add T5_5.r.r.v) T1_8.r.r T2_10.r.r T3_2.r.r T4_10.l.r T5_5.r.r ([0, 4609866636171989830, 4538151587007910750, 4609514384521770122, 4609856882134217882, 21, 4609954734440804774, 4609664111259448046, 9, 9, 9, 9, 9, 9, 9, 4608828818067108630, 2243, 4608370875920454874, 4068483952027891050, 4608776668641169742, 4609119260751360182, 4608398007237014238, 4455644643370988238, 2243, 2239, 2243, 2243, 4609498471541252678, 4447755466163024414, 4609049364125569982, 4609427123360854878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2550
  | decide +kernel

theorem ok_root_2_10_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.r T4_10.l T5_5.r suffix2177 = some suffix2550 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_10.r T3_2.r T4_10.l T5_5.r suffix2178 = some suffix2550
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2193)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2185)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2182)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2180)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2179)
            · exact ok_root_2_10_5_b29_b0
            · exact ok_root_2_10_5_b29_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2181)
            · exact ok_root_2_10_5_b29_b2
            · exact ok_root_2_10_5_b29_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2184)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2183)
            · exact ok_root_2_10_5_b29_b4
            · exact ok_root_2_10_5_b29_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2184)
            · exact ok_root_2_10_5_b29_b6
            · exact ok_root_2_10_5_b29_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2189)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2187)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2186)
            · exact ok_root_2_10_5_b29_b8
            · exact ok_root_2_10_5_b29_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2188)
            · exact ok_root_2_10_5_b29_b10
            · exact ok_root_2_10_5_b29_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2191)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2190)
            · exact ok_root_2_10_5_b29_b12
            · exact ok_root_2_10_5_b29_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2192)
            · exact ok_root_2_10_5_b29_b14
            · exact ok_root_2_10_5_b29_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2320)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2275)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2225)
            · exact ok_root_2_10_5_b29_b16
            · exact ok_root_2_10_5_b29_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2274)
            · exact ok_root_2_10_5_b29_b18
            · exact ok_root_2_10_5_b29_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2318)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2289)
            · exact ok_root_2_10_5_b29_b20
            · exact ok_root_2_10_5_b29_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2319)
            · exact ok_root_2_10_5_b29_b22
            · exact ok_root_2_10_5_b29_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2451)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2353)
            · exact ok_root_2_10_5_b29_b24
            · exact ok_root_2_10_5_b29_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2418)
            · exact ok_root_2_10_5_b29_b26
            · exact ok_root_2_10_5_b29_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2505)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2472)
            · exact ok_root_2_10_5_b29_b28
            · exact ok_root_2_10_5_b29_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2519)
            · exact ok_root_2_10_5_b29_b30
            · exact ok_root_2_10_5_b29_b31

theorem ok_root_2_10_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.r T4_10.r T5_5.l suffix2550 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.r T4_10.r T5_5.l ([4607926935309766342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_2_10_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.r T4_10.r T5_5.r suffix2551 = some suffix2571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.r T4_10.r T5_5.r ([0, 3952261414393433082, 3565268265270635370, 9, 3433396587612724002, 4374244829146992638, 3618510363683839678, 4562891504870034354, 0, 9, 9, 21, 4400945482105353866, 3942119065119618778, 4284270084035179674, 4608705135331891050, 4329965193678288794, 4104459602643384482, 4608661880867075346, 4609013234693715154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2571
  | decide +kernel

theorem ok_root_2_10_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add T4_10.v).add T5_5.v) T1_8 T2_10 T3_2 T4_10 T5_5 suffix1777 = some suffix2571 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_10 T3_2 T4_10 T5_5 suffix1778 = some suffix2571
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1785)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1779)
            · exact ok_root_2_10_5_b0
            · exact ok_root_2_10_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_2_10_5_b2
            · exact ok_root_2_10_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_2_10_5_b4
            · exact ok_root_2_10_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_2_10_5_b6
            · exact ok_root_2_10_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1782)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1782)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1781)
            · exact ok_root_2_10_5_b8
            · exact ok_root_2_10_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1782)
            · exact ok_root_2_10_5_b10
            · exact ok_root_2_10_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1784)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1783)
            · exact ok_root_2_10_5_b12
            · exact ok_root_2_10_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1784)
            · exact ok_root_2_10_5_b14
            · exact ok_root_2_10_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1807)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1798)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1798)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1794)
            · exact ok_root_2_10_5_b16
            · exact ok_root_2_10_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1798)
            · exact ok_root_2_10_5_b18
            · exact ok_root_2_10_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1807)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1800)
            · exact ok_root_2_10_5_b20
            · exact ok_root_2_10_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1807)
            · exact ok_root_2_10_5_b22
            · exact ok_root_2_10_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2122)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2117)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1915)
            · exact ok_root_2_10_5_b24
            · exact ok_root_2_10_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2118)
            · exact ok_root_2_10_5_b26
            · exact ok_root_2_10_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2550)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2177)
            · exact ok_root_2_10_5_b28
            · exact ok_root_2_10_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2551)
            · exact ok_root_2_10_5_b30
            · exact ok_root_2_10_5_b31

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix2571 = some suffix2788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([0, 2669000369752012962, 2831444758822129974, 0, 2409201505068329674, 1813648834735233290, 927420471651019918, 1858772791049702630, 13, 0, 3183319263884506442, 13, 3444168475914793590, 2957779578728215698, 3637545744639980858, 2895177810030344130, 3083906515626858914, 3146957911137539410, 2786660930106775138, 3200688613435381618, 2903530039657584626, 0, 13, 5, 13, 13, 2633651411500898194, 13, 13, 3511932692021113806, 2985055335804302786, 3520433927233688922, 5, 5, 5, 5, 5, 5, 1723418512295852218, 1444274500177344930, 2110270683471165746, 13, 2614946992547165378, 5, 2821681266334627370, 5, 1831725140191213218, 2695782615008008298, 0, 5, 5, 5, 5, 5, 5, 4070093919923204334, 5, 4015645820891165366, 5, 1, 5, 4357752829318787198, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3362281390618964366, 5, 3424962018942120774, 5, 3717855256168386566, 5, 5, 5, 5, 3145844386269492490, 5, 0, 2391407292318722322, 1959026260352170562, 2660989668072569210, 2291588945696537138, 3255905473201943906, 2796652248102876922, 3539297371126634042, 3039423977588774834, 2427436424025852642, 17, 2832638305900988250, 3066552343784458210, 2733373592987134178, 837612361726753682, 657186901781232646, 1660715562666539818, 1399515580422495106, 2223, 1562595350177380346, 2247, 2093184271605733570, 873695391006960734, 504399813570555158, 1062845625959583198, 675535688722910822, 2239, 1364587715460991442, 2239, 1643810020194982610, 1282801011441793154, 0, 13, 3574762995197917002, 3092877835304081498, 3493236407382235162, 2733363920829909858, 2354894426665483178, 2867803407000935178, 3291432789839177834, 2967296426963605842, 3484796830300354810, 3165172923308210634, 2092493779053607666, 13, 13, 2858035346400974938, 2416849708786661682, 2956692325972842746, 13, 1643079395540077974, 1390807447835311446, 2110754467672579222, 13, 2247, 2102569702188972858, 2885382398948227746, 2444135188817050354, 1831887772344908402, 0, 3782361085214216878, 3381645919307387962, 3980237525690684294, 3593068351627965682, 1, 3800182089936499222, 4304228954895102294, 3944077014909768398, 9, 9, 9, 9, 9, 9, 9, 9, 2223, 2751009987500176262, 2239, 2966597447494661394, 3745501771006963718, 3565766339995889710, 4159542184451723270, 3619347345780503054, 2239, 2355212953913853418, 2239, 2688135703186151074, 3584080767487902022, 3147363115531834070, 3808921661188706846, 3381259586998989710, 2093049507796219250, 0, 4169093551298065514, 3763940808026224058, 4132695035122546082, 5, 4430074262627103302, 4087976325044663190, 4456805250111632246, 5, 9, 9, 9, 9, 9, 9, 9, 9, 3591885269399237858, 3110254955517179466, 3582499589258737226, 5, 4096077978402812430, 5, 4005689030371963862, 5, 2239, 3003008839512184682, 3772416092735969058, 3245749739714508866, 4024715721676641038, 3601614438898766930, 4231493761047032850, 3817452484146754866, 2426007604472838026, 1314686059077425510, 0, 13, 3245486917628918034, 2830952175234448598, 3244958838515587530, 2758992067953686946, 2146757811697088850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2788
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix2788 = some suffix2788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2788
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix2788 = some suffix2788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2788
  | decide +kernel

theorem ok_root_2_10_9 : run_root_2_10 T5_9 suffix2788 = some suffix2788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2788
  | decide +kernel

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix2788 = some suffix2788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2788
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix2788 = some suffix2788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2788
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1773 = some suffix2788 := by
  have h12 : allH [] run_root_2_10 suffix2788 = some suffix2788 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix2788 = some suffix2790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2790
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix111 = some suffix2790 := by
  have h12 : allH [] run_root_2 suffix2790 = some suffix2790 := rfl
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

theorem ok_root_3 : run_root T3_3 suffix2790 = some suffix2886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1, 1476620876265812126, 0, 1, 1, 0, 1, 1, 1, 0, 1, 9, 1, 5, 2642031739852107782, 5, 5, 1, 0, 1, 1, 1, 5, 1, 5, 1, 1, 2471365878189387966, 1, 2264107533071282598, 2822387036000661510, 0, 9, 0, 0, 1, 3591852442804015110, 4059654739463942790, 0, 3987121641006659250, 0, 2677928773536765818, 2650959823481624562, 2731927664200323078, 5, 0, 1, 3191813424598217374, 9, 9, 9, 9, 3137040729927151622, 5, 3370831742540706326, 5, 5, 3191532971823697926, 2651241298803028686, 3380252752201380678, 2840119512026576098, 1, 1, 1, 3137225584225022550, 0, 9, 9, 9, 5, 5, 5, 5, 2309020220179608818, 5, 5, 9, 5, 5, 5, 0, 3465398563263829642, 3037996102667163410, 3272069466707457130, 3285231107498309390, 2749907607735619590, 2624114405763183062, 2524753824396760586, 0, 9, 2047767401264576002, 2209694840541370386, 2534174053485245570, 2470859913341450010, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2886
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2886 = some suffix2906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3350683631389629098, 3463274008461134618, 3422741740647262714, 0, 3215576527188994338, 3371676836776701958, 0, 9, 0, 0, 0, 9, 9, 2705205543898256666, 2741260402778592962, 9, 9, 0, 0, 3063969476564024046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2906
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2906 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3598381125287271202, 0, 0, 3688453152379083146, 3949828403816683754, 3697618028683311362, 3670438814040963506, 3517316375246412170, 0, 0, 0, 4111791268353087410, 3850582541589272434, 17, 3544338415392151618, 0, 3431748570795546554, 9, 0, 3558816399804964862, 3851285772765163142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2927 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 0, 4022466540253935194, 3878219410833331762, 1, 4174841483024430914, 3976683193959888602, 4039734147264992238, 3743542430813107698, 4184587331639947606, 0, 3931647395346961906, 3940734425335067214, 3923731084109049862, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2945 = some suffix3004 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2921094539247052354, 0, 0, 2272656320692559878, 3182247844921933934, 484887526623510534, 1525174999380721670, 4065468150436585478, 0, 1918646265753839050, 2099841650252210846, 2848573720532246534, 0, 4537915370577895430, 1, 0, 4609656011763237758, 9, 4548052385135828998, 3309448266384901754, 4611324073556525310, 3790818889431246698, 9, 1, 2373333231956714954, 0, 1, 1, 4142703018436468742, 2669973907097608198, 0, 9, 9, 9, 0, 9, 9, 17, 2404929940543792994, 2919884081108071182, 0, 3700290731262136326, 0, 4610439671116969290, 3691371322577992034, 0, 4051685971363164166, 3998950174318752326, 2777265213123156106, 2057212640661504878, 13, 0, 9, 9, 9, 9, 2362291933147183642, 1758976278097317182, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3004
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3004 = some suffix3113 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([9, 2660229376508453790, 9, 773294107834646534, 0, 3728822166791271542, 9, 1550614121635910770, 2470386470494687286, 0, 3191911507089608710, 0, 17, 4611454675769144038, 0, 17, 17, 17, 17, 1643811622661621314, 0, 17, 17, 17, 1, 1526719150093042502, 17, 0, 17, 17, 1769912704100378786, 9, 17, 17, 17, 17, 747596198774196314, 9, 17, 17, 17, 17, 17, 17, 17, 17, 1787927514490857306, 0, 2651702861412862378, 1724726778656311466, 1229252058535119314, 450358056239720938, 9, 17, 3092479437852658130, 2098685173894105378, 2198055272998639706, 2677006377079019050, 0, 3146726462682305070, 0, 3164938243720353818, 3283121633400781806, 0, 2139147388428752602, 5, 17, 2507906418674241574, 837669373254030914, 962908300381452626, 17, 5, 0, 1044834078551964642, 9, 711128708844682926, 9, 17, 17, 5, 8636908964904806, 8892339352628042, 9, 8285872865582414, 9, 17, 8548549056506998, 8382046465244374, 8179452543954262, 9, 17, 17, 1759327926240680538, 512288852023746222, 1143447148193388858, 8715928700267458, 125203284670553638, 1463457711811668418, 0, 9, 720073283183111106, 449339182160399926, 8548574868425618, 8039007322762558, 9, 387202971166788354, 2495002448134003250, 0, 1142300218428268310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3113
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3113 = some suffix3117 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3117
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3117 = some suffix3121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1896011566681443162, 0, 1750273773818245118, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3121
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3121 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 540429310388153218, 8978261009034114, 1184442730364128366, 9004340461227014, 378298397467299422, 1052718019834351614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_8.v).add T2_10.v) T1_8 T2_10 L3 L4 L5 suffix0 = some suffix3129 := by
  have h12 : allH [] run_root suffix3129 = some suffix3129 := rfl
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


end MUB6Joint.Seed0Native.Slab08_10
