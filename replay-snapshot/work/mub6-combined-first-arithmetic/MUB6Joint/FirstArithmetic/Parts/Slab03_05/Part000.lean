import MUB6Joint.FirstArithmetic.Parts.Slab03_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_5.v).add v.v) T1_3 T2_5 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_5.v).add T3_0.v).add v.v) T1_3 T2_5 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([0, 1121431489675898566, 1424017088909893110, 1621304453659110406, 0, 0, 1058900064120966694, 1, 0, 1216983447572053406, 861643279187619342, 1415568441327131926, 1123309453980183902, 1006743198931963158, 662037544244055414, 5338461530541486, 0, 1189302143251025118, 662838383208074582, 1424043477348723674, 1005723282875051022, 2081366711283404182, 17, 644023429177478074, 1585469376987761122, 1014031193305647546, 2377908906625706666, 0, 6134996673162734, 313022160197512398, 5, 6161573772499354, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

noncomputable def run_root_0_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_5.v).add T3_0.v).add T4_3.v).add v.v) T1_3 T2_5 T3_0 T4_3 v

theorem ok_root_0_3_0 : run_root_0_3 T5_0 suffix33 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_0_3_1 : run_root_0_3 T5_1 suffix33 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_1 ([0, 1657807948522462990, 2253412405193219174, 2082083036500860246, 5, 2143720873274018818, 2810252974671682606, 2504009594797202202, 3216237352049449466, 3296642325452417586, 3994699821613197730] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_0_3_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.l T4_3.l T5_2.l suffix45 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.l T4_3.l T5_2.l ([0, 1157970460089564942, 609159959402201086, 1667175804427050734, 0, 1, 1, 2081836719975440086, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_0_3_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.l T4_3.l T5_2.r suffix54 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.l T4_3.l T5_2.r ([0, 1, 854348539446808574] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_0_3_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.l T4_3.r T5_2.l suffix57 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.l T4_3.r T5_2.l ([0, 2352377333467323638, 2218130133259132766] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_0_3_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.l T4_3.r T5_2.r suffix60 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.l T4_3.r T5_2.r ([0, 2120425772670389582] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_0_3_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.r T4_3.l T5_2.l suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_0_3_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.r T4_3.l T5_2.r suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_0_3_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.r T4_3.r T5_2.l suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.l T3_0.r T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_0_3_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.r T4_3.r T5_2.r suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.l T3_0.r T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_0_3_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.l T4_3.l T5_2.l suffix62 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.l T4_3.l T5_2.l ([0, 1523936307485679262, 1200213695305924478, 5, 1786085563074354846, 1722464109481434670, 1470781516283125470, 5, 2020536694876413398, 1370211388219678230, 0, 1, 1748940366725684758, 1, 1830128305320418894, 1578410510704189294, 1, 1577271417677463038, 1, 1613396971769749062, 1123036758205341694, 1, 1622575694654053798, 1280750723185516190, 1667734836280163782, 1253966619882282782, 2252705808033292014, 1, 2396900160912514910, 2298449476765507582, 1856929580816801182, 0, 1, 1, 2280707577937403358, 1, 2010465632713186846, 1767842972428148622, 5, 2128420681279348382, 1, 1, 2884163427490602590, 1, 1748597319625940662, 1308044596252901374, 2082188666590993886, 1668815776099950590, 1, 1, 3027508923423792998, 1, 1793985159469514238, 1290356039408992254, 2091503780490124582, 1750162310476865222, 2649255517062438782, 2586987346780471294, 2928812447450013310, 3046723433535905790, 2270245217842511726, 2153912024811245566, 2865071680085040902, 3001071590861037566, 1595888348457999694, 1200187307018894846, 2073603739855363198, 0, 2028691128772992430, 1831104490548240094, 5, 2146593495287078382, 2631971030779829918, 2641514584804073366, 5, 2966054872199208774, 5, 1885332412536200774, 2173764686695112038, 2623192521269845550, 9, 5, 2921203671163231894, 1830321819593227630, 1425789500725960406, 2100792488938708102, 1822466323842604462, 2622620930093883062, 2605336262793748454, 2866096355623837126, 3038068391257595798, 1866632074274807014, 1543164565880077814, 2119053186516917254, 1894743897389669590, 2613956752579763726, 2596636901025029814, 2821359452177833262, 2957276371337952862, 2478118885698993782, 2397827726796897918, 2973910153822215574, 3190953232537394822] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_0_3_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.l T4_3.l T5_2.r suffix165 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.l T4_3.l T5_2.r ([0, 1525980113504985086, 9, 1913254651579883054, 322574090363170814, 0, 1, 1570537199324659646, 1940302371335094118, 1886759539497684326, 1, 899544118514143230, 1, 1238188236620361726, 1454659085447588870, 1, 899900819414867966, 1017775900468473182, 1292531100229107566, 1562745944504675194, 2470860213986938502, 1, 2867633665068125726, 2697186414753508406, 1310544043132284054, 2966483720365592086, 953447508100935158, 9, 1544310913540074910, 1733882970376514378, 2966633915371727842] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_0_3_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.l T4_3.r T5_2.l suffix196 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.l T4_3.r T5_2.l ([0, 5, 5, 5, 0, 5, 2551925394882174574, 5, 3407512480363061030, 2469831927884946646, 2308853756994789054, 5, 3020909685134859550, 3379154143993142870, 3726924018805497854, 4610200136595955582, 5, 2290998108890340702, 5, 3226357392367164798, 3682205222718939054, 5, 4250106500640415286, 5, 3262078060513467646, 4213259718895869854, 5, 0, 5, 5, 5, 2291165500803128414, 5, 5, 3475295104472718934, 5, 2300318011556371362, 5, 3344902070560890198, 5, 5, 5, 4024725050794974510, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_0_3_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.l T4_3.r T5_2.r suffix240 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.l T4_3.r T5_2.r ([0, 2391408894279688022, 2634533463423720950, 2310342740267863366, 2256263836349147738, 3075611106037025306, 3719080493746916366, 2607581255772896066, 2481479594413377906, 3310141926456445234, 17, 3881615455845681978, 3494630587579828634, 4224046602049317266] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_0_3_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.r T4_3.l T5_2.l suffix254 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.r T4_3.l T5_2.l ([3536780335605001726] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_0_3_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.r T4_3.l T5_2.r suffix255 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_0_3_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.r T4_3.r T5_2.l suffix255 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_5.r T3_0.r T4_3.r T5_2.l ([4609603234875612614] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_0_3_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.r T4_3.r T5_2.r suffix256 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_5.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_5.r T3_0.r T4_3.r T5_2.r ([4205548417954622002] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_0_3_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.l T4_3.l T5_2.l suffix257 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.l T4_3.l T5_2.l ([0, 17, 1810454277833166118, 968403039081730046, 1279030659336392046, 130647998674456574, 1756411756463086942, 0, 1, 1, 1693361172743061246, 1, 1306123055248416518, 501090387890589694, 1603360313263005542, 780875359847657470, 1, 1, 3062455265045143326, 1, 1333073103871011770, 5011311594253550, 1540238128895986490, 546132407677524770, 2747202312708451242, 1252008804432120778, 5249527357869190, 1441159555526724402, 649860196841222142, 2431951248922627086, 2161734085694295574, 2774224348424776642, 2828265065901243950, 2152727830887345638, 2828267664027675694, 3089475110732828158, 1477186239515741186, 17, 842180649659427834, 2080670255442373202, 801738353982749974, 17, 3080467671497468490] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_0_3_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.l T4_3.l T5_2.r suffix300 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.l T4_3.l T5_2.r ([0, 6247839376739942, 79235212884729814, 2866224509624638418, 5635944807373862, 871068303596804690, 2892806303425968482] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_0_3_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.l T4_3.r T5_2.l suffix307 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.l T4_3.r T5_2.l ([0, 2567058028076399894, 2361091277763628222, 2612094874710842670, 0, 2359892943390768990, 13, 2306562943665315214, 1533924281729167286, 3027740394440891330, 13, 3877606033388232566, 3798240934145781430, 4607724661273460238, 13, 2045053853423618546, 13, 1982021686481127866, 1226896831604645398, 9, 13, 3332669989644143418, 3117959896925702682, 4255906784290941538, 13, 3208823538477164930, 3571360795559431138, 3878536070281014138, 13, 13, 2792238215453116738, 2630898443549870234, 3217338156641085194, 3490295675980204346, 3761108228842137770, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_0_3_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.l T4_3.r T5_2.r suffix343 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.l T4_3.r T5_2.r ([0, 0, 13, 13, 1, 13, 13, 13, 13, 13, 13, 13, 2308305922594731994, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_0_3_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.r T4_3.l T5_2.l suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.r T4_3.l T5_2.l ([3179547369644067586] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_0_3_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.r T4_3.l T5_2.r suffix359 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_0_3_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.r T4_3.r T5_2.l suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_5.l T3_0.r T4_3.r T5_2.l ([4022229046127257962] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_3_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.r T4_3.r T5_2.r suffix360 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_5.l T3_0.r T4_3.r T5_2.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_0_3_2_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.l suffix362 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.l ([1306351753424248094] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_0_3_2_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.r suffix363 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.r ([0, 1405730011978079582, 789141482829483710, 1387768390169124230, 831, 2188758195131801318, 1, 2323866106710409022, 2117429920309481470, 1469123454221262062, 960687286785248758, 1460230604293053670, 831, 2216184430170259054, 2018421758265225214, 2333304408794259134, 2153810895670599678, 1216051062592826470, 248049821332368814, 1112450679262342206, 831, 17, 1873505491131248182, 2260815102680132742, 1909533914639150726, 1306554063480097754, 518863932972731550, 831, 831, 2188758006497512702, 1864498866906910486, 2260815540556754158, 831] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_0_3_2_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.l suffix396 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.l ([0, 2180014897012956190, 1918964448182492318, 2378217226864958442, 2153186753249287286, 17, 2657132385208237478, 2927348328825969846, 2981391429672181166, 2162317157717990354, 1928349879260970022, 5, 2144628137332317138, 2693319700980571358, 2648380461453311390, 2882655414397181030, 2909800088492580118, 2134714855092566754, 1810455733528705842, 2314858806016170626, 2008614014351342258, 17, 2558052712789855122, 17, 2801246938233428802, 2107878138406484666, 1801809285580708562, 2288048511968860754, 1981953270964615754, 17, 2585074671238732746, 2855290631969209122, 2855290537404504946] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_0_3_2_b24_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.r suffix429 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.r ([0, 831, 831, 835, 835, 2621103501828603806, 831, 3152545498016022526, 835, 831, 831, 835, 831, 2612501197445300054, 831, 835, 831, 835, 831, 835, 835, 835, 831, 835, 835, 831, 831, 835, 831, 831, 831, 835, 831] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_0_3_2_b24_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.l suffix462 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.l ([2431951922636664006] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_0_3_2_b24_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.r suffix463 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.r ([0, 1, 3287636202845028302, 3342461438166085630, 17, 3242598682216017446, 17, 3143520284483382950, 3098484443729718526, 3472282657790791430] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_0_3_2_b24_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.l suffix473 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.l ([3053448220568988798] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_0_3_2_b24_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.r suffix474 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.r ([0, 1, 1, 4075765042850176918, 1, 3661505082971078654, 3761559536512774142, 4193078960306987006, 4437410951587844094, 4607506242838773534, 1, 3251606251592256638, 3751504675655200350, 3652426206253911126, 4607284094989553222, 17, 1, 3395721782996749550, 4129807455987158894, 3859592175382793406, 835, 17, 4607505203307130358, 4409030857031314678, 4608076391385361518] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_0_3_2_b24_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.l suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.l ([1586278617318300594] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_0_3_2_b24_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.r suffix500 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.r ([0, 1523487706977164422, 1096182303489523022, 1523637240659008606, 831, 2252609051182185974, 2090914870266355598, 2351785000040889878, 2199265040917020670, 13, 1209132933782092982, 1578023483639094250, 1114900389276908670, 2289011681957379478, 9, 2379224412026461574, 2271859179273199310, 1379025073688636242, 831, 831, 831, 2216043692958969070, 1955160369086803574, 831, 831, 13, 1438627398092359346, 839, 831, 2270561877267250270, 2081934059442072942, 839, 831] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_0_3_2_b24_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.l suffix533 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.l ([0, 2153609025491721090, 1937695727929228218, 5, 2136012329664387906, 2675639553863253134, 2621781075969539358, 5, 2838199865345842286, 13, 1947028382474738514, 2136355351354677962, 2657959389574470718, 2613160904639945902, 5, 2793555269282438114, 2099231578822974050, 1820254692446870090, 2261413942125582826, 1982454648010971570, 2675199749623462794, 2603247708500564946, 2891390124082395962, 2900467691930319738, 13, 1838660516902828490, 2243768979363592578, 1991906049736784162, 13, 2585717094897507138, 2846793915095325378, 2846987446103579338] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_0_3_2_b24_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.r suffix565 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.r ([0, 831, 831, 835, 831, 2586060141610778198, 831, 835, 831, 1659290587171658642, 831, 843, 843, 2586548324572134790, 831, 2848073341594508422, 843, 831, 831, 835, 831, 831, 831, 835, 831, 839, 831, 839, 839, 839, 831, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_0_3_2_b24_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.l suffix598 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.l ([2720270929087134998] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_0_3_2_b24_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.r suffix599 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.r ([0, 9, 9, 3359993112792825854, 3297922519781256990, 3369466573420257174, 9, 3062456118745951630, 3413780679930548150, 3269621607157501342, 3706742907451600774, 3877607015372352918, 4391412435905302126, 3269666102477463110, 9, 3526380077321944670, 3509494885115227534, 4246902527843368558, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_0_3_2_b24_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.l suffix618 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.l ([3688456673585978590] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_0_3_2_b24_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.r suffix619 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.l T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.r ([0, 3706919585761632254, 3626966333764226782, 4094536561838792534, 4122704747697258110, 4436343794048770046, 9, 4607867122885394174, 4536780388631498182, 3689415480629534582, 3465294229915348382, 3896963178415791678, 3861927226975894838, 9, 9, 21, 4266942892097219806, 3625405805979598222, 831, 4219880639056911718, 847, 4255909147848142238, 4607945291090292118, 4607374233110162726, 4608432942079773726, 4039737649643363990, 839, 4535458591842246038, 843, 4607304580979334710, 4464371285880474822, 4607814235035958478, 4608829023644830650] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_0_3_2_b24_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.l suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.l ([1639318466410072682] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_0_3_2_b24_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.r suffix653 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.l T5_2.l.r ([0, 17, 148627058793777842, 1161936957939222970, 4968709612185946, 17, 17, 1846482902287387338, 1161937447183600178, 4793800747051554, 968282697964816754, 831, 17, 1882512493312879442, 2224786202951387746, 831, 17, 175999423257974330, 17, 1306052146015389706, 76569353733224098, 1112397328115001074, 5144498899612922, 5, 17, 1801446837852501850] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_0_3_2_b24_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.l suffix679 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.l ([2143721204250863954] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_0_3_2_b24_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.r suffix680 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.l T4_3.l.r T5_2.l.r ([0, 1112397173520967890, 851, 1324312178846459770, 835, 2341879222384912866, 851, 835, 835, 851, 831, 835, 835, 847, 831, 835, 835, 1170943526656501370, 518976029544846602, 1450658777981756786, 915806801259525130, 17, 1846481838315034274, 2449964961324574466, 2108111983445169386, 1067528226091607434, 357123872076919742, 1369805417338946690, 789996600590348990, 2278828827975337850, 1792438960681325898, 2467979686310118962, 2090309017585652574] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_0_3_2_b24_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.l suffix713 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_0_3_2_b24_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.r suffix713 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.l T5_2.l.r ([0, 17, 17, 3179548167685835626, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_0_3_2_b24_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.l suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.l ([3089476390951504242] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_0_3_2_b24_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.r suffix719 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.l T3_0.l.r T4_3.l.r T5_2.l.r ([0, 17, 3341676801317317338, 3359691947569621506, 3940654456868477450, 17, 4607239969016224458, 3170541407120984706, 847, 3490296628686678506, 847, 17, 4363993864326581114, 17, 4607565827882691194, 17, 17, 3449762175528924970, 17, 17, 3224583280237189082, 3242598426321659874, 3679445919632881210, 17, 17, 4400021833424123954] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_0_3_2_b24_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.l suffix745 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.l ([1765578178121238762] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_0_3_2_b24_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.r suffix746 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.l T5_2.l.r ([0, 1225454086201543058, 901656105170499242, 839, 831, 2224786666421799634, 1873505851984325482, 839, 831, 13, 1221966433424733230, 839, 839, 2260991728646711954, 1955090000750127786, 839, 839, 1157433805047351098, 4987092114429226, 851189125429134770, 5694559404315542, 17, 1927548344078305218, 2224786151797999570, 1738396863917479402, 13, 5642692800234350, 986992005229733066, 6345753478816230, 2296844183528171530, 1936556118581962298, 2242801005531907802, 1811343488722138022] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_0_3_2_b24_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.l suffix779 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.l ([2431952508123416266] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_0_3_2_b24_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.r suffix780 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.l T4_3.l.r T5_2.l.r ([0, 839, 831, 851, 851, 839, 831, 847, 847, 839, 839, 839, 839, 839, 839, 839, 839, 941726890234840130, 123385670154826206, 1271043224187814726, 619299945818788086, 2287836392327308962, 851, 2495001705106769114, 851, 807050330853229206, 69984932796108806, 1158871425879015830, 709882412073394182, 2305851349249434898, 839, 2558052757279720014, 851] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_0_3_2_b24_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.l suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.l ([2900326077859490162] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_0_3_2_b24_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.r suffix814 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.l T5_2.l.r ([0, 17, 3206570460655676410, 3098484323814877946, 3463275261534325658, 17, 4291937059996109846, 3152527956976855922, 3607391251908971614, 3305650275713706770, 2887316611129915550, 3913635679570594714, 4607470680125279234, 17, 3188555272946640978, 17, 17, 3350685477369530538, 3143520243123431562, 2522467622893647410, 17, 4354987334961006890] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_0_3_2_b24_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.l suffix836 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.l.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.l ([3571361988906510362] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_0_3_2_b24_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.r suffix837 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_3.l.r.v).add T5_2.l.r.v) T1_3.r.r T2_5.r.r T3_0.l.r T4_3.l.r T5_2.l.r ([0, 3332671302734015106, 847, 847, 847, 3895620817641007898, 4607417148357790554, 4282930042114894514, 4607970778555156994, 839, 839, 847, 847, 4237894638059932482, 4607962737700858554, 4607312600753457818, 4608424051908905330, 3134512584684832834, 851, 3404728261947828034, 847, 17, 4273921889437497530, 3913634692877953178, 4607416311976490906, 3341678459467278234, 855, 855, 847, 3895620775027157234, 4607425876230883338, 4228886846989428770, 4607935573186791130] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_0_3_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_5.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_5.r T3_0.l T4_3.l T5_2.l suffix361 = some suffix870 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.r T2_5.r T3_0.l T4_3.l T5_2.l suffix362 = some suffix870
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix652)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix396)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix363)
            · exact ok_root_0_3_2_b24_b0
            · exact ok_root_0_3_2_b24_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
            · exact ok_root_0_3_2_b24_b2
            · exact ok_root_0_3_2_b24_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix473)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_0_3_2_b24_b4
            · exact ok_root_0_3_2_b24_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
            · exact ok_root_0_3_2_b24_b6
            · exact ok_root_0_3_2_b24_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix598)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix500)
            · exact ok_root_0_3_2_b24_b8
            · exact ok_root_0_3_2_b24_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
            · exact ok_root_0_3_2_b24_b10
            · exact ok_root_0_3_2_b24_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix618)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
            · exact ok_root_0_3_2_b24_b12
            · exact ok_root_0_3_2_b24_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix619)
            · exact ok_root_0_3_2_b24_b14
            · exact ok_root_0_3_2_b24_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix745)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix679)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix653)
            · exact ok_root_0_3_2_b24_b16
            · exact ok_root_0_3_2_b24_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix680)
            · exact ok_root_0_3_2_b24_b18
            · exact ok_root_0_3_2_b24_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix718)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
            · exact ok_root_0_3_2_b24_b20
            · exact ok_root_0_3_2_b24_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix719)
            · exact ok_root_0_3_2_b24_b22
            · exact ok_root_0_3_2_b24_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix813)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix779)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix746)
            · exact ok_root_0_3_2_b24_b24
            · exact ok_root_0_3_2_b24_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
            · exact ok_root_0_3_2_b24_b26
            · exact ok_root_0_3_2_b24_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix814)
            · exact ok_root_0_3_2_b24_b28
            · exact ok_root_0_3_2_b24_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix837)
            · exact ok_root_0_3_2_b24_b30
            · exact ok_root_0_3_2_b24_b31

theorem ok_root_0_3_2_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.r.l suffix871 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.r.l ([0, 6574500583763910, 7198280368860910, 21, 1, 6997090535919550, 21, 7638509760048822, 18011950586645678, 1875453433228422966, 1984005433100037878, 1940019384532339846, 21, 6986402112670482, 21, 1253470933113176062, 6811514676243434, 21, 831, 21, 1442544635580682142, 831, 1535125262868413194] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_0_3_2_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.r.r suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.l T5_2.r.r ([8423831546346622] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_0_3_2_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.r.l suffix895 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.r.l ([0, 831, 432341893078252362, 835, 1134902877034248578, 2200449425361842174, 1, 835, 2417680939261950522, 831, 720572780146166402, 831, 1274514997865441522, 831, 2147799787665112042, 831, 2481215118658009674, 831, 21, 835, 1008476469564348194, 831, 1885983504714053978, 835, 2201200294626687034, 831, 414327400730040218, 831, 981780541763729026, 831, 1895465692543269138, 831, 2228573735826610138] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_0_3_2_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.r.r suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_3.r.l T2_5.r.l T3_0.l.l T4_3.l.r T5_2.r.r ([1134823548711803426] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_0_3_2_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.l T5_2.r.l suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_3.r.l T2_5.r.l T3_0.l.r T4_3.l.l T5_2.r.l ([2199359508549091022] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_05
