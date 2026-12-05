import MUB6Joint.FirstArithmetic.Parts.Slab05_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_9.v).add v.v) T1_5 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2112185871979381842, 0, 1517711666218116218, 17, 666531191144875346, 522415684772022114, 0, 8662795854161738, 21, 1668982797553674650, 0, 2058099004846240774, 0, 17, 2877271004745229634, 2535525052693431094, 2094172512599598170, 17, 17, 9, 9, 0, 1670834435439658386, 666531753575261794] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_9.v).add T3_1.v).add v.v) T1_5 T2_9 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_1.v).add T4_0.v).add v.v) T1_5 T2_9 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_2 : run_root_1_0 T5_2 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_3 : run_root_1_0 T5_3 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix24 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([0, 2166230030183891118, 1454661057647141262, 972775915101315222, 2066675386563330054, 2031121585358365778, 1107883336101905634, 522415333394388202, 1589768007254540798] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_1_0_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_8.l suffix34 = some suffix38 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_8.l ([0, 1400408280774721542, 1508705167403679982, 846676597571404406] ++ tail) = some tail from by
      intro tail
      rfl) suffix38
  | decide +kernel

theorem ok_root_1_0_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_8.r suffix38 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_0.l T5_8.r ([0, 738080162051835114] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_1_0_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_8.l suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_1_0_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_8.r suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.l T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_1_0_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_8.l suffix40 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_8.l ([0, 1, 1, 2030515811430555654, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_1_0_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_8.r suffix45 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_0.l T5_8.r ([0, 2192320364125904902, 2264092351344300462, 1, 2984254454814031878, 2596945306103054694, 3434007237061091334, 3860996650279641326, 0, 1, 13, 1124725625967862654, 2002733919435718662, 1795436515264152038, 1, 13, 9, 2082796077385777798, 1848529731858048114, 719296105742804450, 638081778818328386, 754779545221219722, 1615318917895406078, 1389945422371202138, 1497574416910246502, 1308317679326856274, 0, 13, 13, 13, 1317738294659507698, 1335638343867311890, 13, 1228018146227839310, 0, 1, 2731806430659584006, 1, 1, 2928821896733048990, 1, 2857810145023434758, 2605521334878248966, 1, 2244609005402341526, 3510312722382233606, 1, 0, 2893100963489202326, 1, 3653681191638065158, 2659687813616967686, 2569475109166334438, 2352941687415505046, 3361861399999913990, 3451784254052343814, 1, 3118043133097263110, 2667560341661410022, 2541397979334673546, 2378964927850922806, 3806394457153617926, 3842045468622635230, 3251810034797822406, 1363, 2226920061864092762, 2046353864606876374, 1965201110241248362, 3537106115523125254, 3671880522631086086, 3108710392233582598, 3045348139698774246, 2344329616369745926, 2370630630215229638] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_1_0_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_8.l suffix119 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_1_0_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_8.r suffix119 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.l T3_1.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_1_0_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_8.l suffix119 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_8.l ([0, 1427613883930599430, 963769931505328470, 17, 17, 21, 1080862718088520374, 414330424209007690, 540431076563493206, 21, 17, 17, 17, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_1_0_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_8.r suffix133 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_0.l T5_8.r ([0, 747500778881348326, 8918969211143650, 161724963404990306, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_1_0_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_8.l suffix140 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_8.l ([8434089642796106] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_1_0_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_8.r suffix141 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.l T4_0.r T5_8.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_1_0_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_8.l suffix142 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_8.l ([0, 1922490796470575110, 1, 1490655345869086726, 1193048360384757766, 1904810009093586950, 1319553726374813830, 855225800174329862, 2399607705340690438, 17, 945754395173823198, 1089790341212782598, 207164468854030662, 1922859086091304966, 1526050107083005958] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_1_0_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_8.r suffix157 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_0.l T5_8.r ([0, 1697504973426569222, 1805292537771266566, 1273717982133379078, 1282417584377979334, 2516473271819616262, 2651573014378311686, 1, 2155732869984731142, 1274518220631871798, 1481279311951434606, 612339791145455622, 711058566396023358, 2219719413178535942, 2309730254039552270, 1814043671731167238, 1714982656427069446, 0, 612128907353568142, 584852222732301634, 620511584046220158, 1643294583629385734, 1363992550931337638, 1435526665950617606, 1237218860232671726, 17, 243194145936930290, 17864863142261670, 21, 1400618640956903822, 1107885025795429086, 990536555188506630, 711199303750283726, 8672927697741394, 26379480047380426, 143015673799239122, 106815352873994034, 882608767610569038, 756006600540570722, 908517659725660662, 764173773054960722, 17, 8716350160631938, 8382158957168306, 21, 972776388074271810, 567452855201060274, 135107841065394662, 8611355876779138, 0, 13, 1327699870911959966, 1381540756141438210, 13, 135055210090567418, 13, 990668530506535994, 1107463070625568154, 719916231691998142, 818775520975607066, 125238769448413378, 13, 13, 773695543457179202, 872550434769749882, 736976253287597546, 799885910464890626, 8558166389209418, 8496782573853162, 21, 13, 270215717671286530, 261050446230272042, 89341914604717650, 242209215069841282, 116539434423271742, 413068924240413810, 0, 1, 2498349111352135686, 2218633602304221190, 1, 2462904563394105350, 2228972929071419398, 1, 1922121515936911366, 3056895680083398662, 1, 2561464999823777798, 2183348091964465158, 2218562932678025222, 1786191710198218758, 1, 3308450823215235078, 2911606737052049414, 2211265685001859094, 1778920644558639534, 1850160227800211462, 1237917729274486790, 3237135726350123014, 3102177614757703686, 1, 2660178888056291334, 0, 2354326857719451654, 2291140338049626510, 2029465366883885070, 1984244652438520310, 3191384110984548358, 3263415716166569990, 1, 2884594635602321414, 2066738081247007102, 2039417484779459414, 1643048456744800262, 1597810296125444550, 3029971174399758342, 3002914684236992726, 2678202525119598598, 2651181331107074054, 1363, 1371, 1587839923981558382, 1551644001002120274, 1363, 1371, 2803344918005448710, 2740040106446979078, 1371, 1418255176296305962, 927011445958046222, 989692404523881570, 1371, 2831962513074033126, 2471045789838835718, 2317915293609480198, 1696514777517449222, 0, 1821824794926686366, 1, 2595959845271789574, 1408285277940711470, 1408074171481612822, 1, 2326456196838588422, 1443205766443049678, 1407053823953896546, 2460587904773365766, 2325225198479089910, 2072755338459193758, 881117830506431110, 898929918649820258, 862610850729452238, 853454117708694626, 2101152889687433222, 1875806418181226534, 1839522190809202694, 1650151447613931782, 504402151398810730, 315251611243222514, 8522570682582014, 8171036140217810, 1580761969014612134, 0, 1904722238314124214, 5, 1391444505353261454, 1418149512207143774, 2760212224369758582, 5, 2453739215239065606, 2381664325300392150, 1355485462864597958, 5, 9, 5, 1418632347917587842, 1391382317804557994, 684546394819949518, 513313246875227442, 2562387697112978078, 2417929778913875042, 2075867734998241286, 1904529021002060262, 17, 5, 846675238417888722, 693544389867214530, 2283243332832335026, 5, 1823955834170856150, 1733611471692108898, 909171887439585286, 655783373713699322] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_1_0_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_8.l suffix351 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_8.l ([1228707227350065158] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_1_0_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_8.r suffix352 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_9.r.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.l T2_9.r T3_1.r T4_0.r T5_8.r ([0, 925423751437516998, 21, 21, 557407546200244230, 7595193572155742] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_1_0_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_8.l suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_8.l ([1481682842959848818] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_1_0_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_8.r suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_0.l T5_8.r ([1355045916853552970] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_1_0_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_8.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_1_0_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_8.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.l T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_1_0_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_8.l suffix360 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_8.l ([0, 2391409856171036734, 1778630623971238502, 3074848443482517510, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_1_0_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_8.r suffix365 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_0.l T5_8.r ([0, 3942280520283738734, 3923399869820114386, 0, 9, 9, 9, 9, 9, 9, 1115287416709350738, 907901931633510282, 1132510167459407114, 934281415093937882, 9, 9, 9, 9, 9, 1471115595551672282, 601815486890693746, 817266989493700434, 0, 3423650472299139078, 2775184936925524878, 1, 4310199136809455622, 2938637657417273350, 1363, 2379312330316386310, 1919901230708142934, 3969494478832320518, 1363, 1, 3333437073720094726, 9, 9, 3877826449146639674, 2650080892784842322, 1363, 2162874925860255034, 1568158466286024514, 4518387449885356622, 1363, 3143854386069894170, 0, 2423939350379165130, 2270816963039938386, 2144381922425648538, 2036286735208462050, 3967679643644252718, 3616399001440646274, 3188556951499215670, 2972384203635930346, 1363, 1363, 1685687661730063746, 1604578887888193274, 1363, 1363, 3134707648133722334, 2801494052106711998, 9, 9, 3535333361469781754, 3224585197584005250, 2918340483757053586, 2720182203173074882, 1363, 1523865387449379626, 1252880301634033922, 1189873887382723114, 1363, 1363, 2756211051623069178, 2458973682282461138, 2127523875447746566, 2117395509239174210, 9, 9, 2929699189492799474, 0, 9, 9, 9, 9, 9, 9, 2946292976029973346, 2612983052635864142, 2459350878969133530, 2206894590844205874, 9, 9, 9, 2054027432096168386] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_1_0_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_8.l suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_1_0_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_8.r suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_1.r.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_1.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_1_0_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_8.l suffix461 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_8.l ([0, 9, 900718225504421298, 45034794528491346, 216171451738121362, 21, 17, 17, 17, 21, 9, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_1_0_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_8.r suffix474 = some suffix482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_0.l T5_8.r ([0, 8496060538464450, 8276501742864850, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix482
  | decide +kernel

theorem ok_root_1_0_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_8.l suffix482 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_8.l ([8204823986759538] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_1_0_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_8.r suffix483 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.l.v).add T4_0.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.l T4_0.r T5_8.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_1_0_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_0.l T5_8.l suffix484 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_1.r T4_0.l T5_8.l ([0, 1715869251650937518, 0, 17, 8725042148026394, 8505646704829438, 7933763445589762, 2139207848778195110, 1107884358399951678, 1750852422146555910, 503532342005915926, 17, 17, 17, 8390447850342378, 17, 17, 17, 297236417780704142, 9, 9, 9, 2013105984040826410, 963381213407623442, 223934522465326874, 17, 17, 17, 21, 17, 17, 990789196265330098, 8759019928668266, 1044833440034295926, 8777415764546230, 2634303890625732614, 2238189708308750342, 1570804490254209030, 17, 495393676070250034, 657523262807130870, 8618309388445026, 1526717063604118334, 540429441381138558, 1778918769376425610, 837666928099448986, 8477493153118058, 2211201657373455794, 17, 261205618678786458, 459364036836177538, 8353790523635834, 1445404798029551578, 9003211641845146] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_1_0_8_b29_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.l suffix539 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.l ([0, 8267731344296306, 8030339928582722, 7665439721474186, 7507135816763762, 108086104021837274, 8426541895477330, 241861768709227794, 169540291846850370, 17, 8364085130873482, 21, 21, 531423194424731546, 8997369602623786, 8496207343035994, 8109316563077146, 9, 9, 9, 9, 296523726079249170, 7994733803187262, 7374953128425842, 7155136903170714, 17, 8135047053823022, 21, 21, 126098643011881866, 8565754871893046, 8099768348199410, 7796560853560002] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_1_0_8_b29_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.r suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.r ([8584725490575570] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_1_0_8_b29_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.l suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.l ([7941984638109202] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_1_0_8_b29_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.r suffix574 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.r ([7454119252322306] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_1_0_8_b29_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.l suffix575 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.l ([0, 1363, 1363, 1363, 1363, 1363, 1363, 2475152361584656390, 1363, 1367, 1363, 1367, 1363, 2706338855189688326, 1363, 2237111977358036998, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 2344534378329141782, 1363, 1367, 1363, 1367, 1363, 2571551094076985738, 1363, 3137923059251793926, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_1_0_8_b29_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.r suffix608 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.r ([0, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1371, 1363, 1371, 1363, 1371, 1363, 1371, 1363, 1363, 1363, 330579162080185154, 1363, 1363, 1363, 1363, 1363, 1371, 1363, 1371, 1363, 1371, 1363, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_1_0_8_b29_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.l suffix641 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.l ([0, 1497116960237957126, 1150216703564464942, 1163384454944658286, 2496273379010547718, 800307608491180038, 1367, 700516371224469510, 430106956584919838, 1, 1367, 1740196450545729542, 1131867631909860402, 555257766751295146, 2234373909015163622, 7400973311595602, 1367, 6513306852217718, 6407693488428682, 2335039417820524550, 1367, 1059374615303811462] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_1_0_8_b29_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.r suffix663 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.r ([0, 1015020753661928786, 987911194841491146, 1023711293710665010, 13, 2135568238454567158, 1937374670243038110, 1883181941393633774, 1748021175829664750, 1375, 286194078186522410, 357899828764124482, 375782285718759098, 1375, 1371, 1253491632610525446, 1158792894856414110, 465185774195087490, 492189779747821994, 627029488113711026, 599990298096154826, 1711596287649903874, 1432259027630020394, 1504219865114670274, 1360166249563846314, 1375, 6715418901875258, 21, 21, 1363, 1363, 554743196412597346, 527739190607501018] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_1_0_8_b29_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.l suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.l ([8820730927958018] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_1_0_8_b29_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.r suffix697 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.r ([8504552531134850] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_1_0_8_b29_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.l suffix698 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.l ([8046864006186866] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_1_0_8_b29_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.r suffix699 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_1_0_8_b29_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.l suffix700 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.l ([0, 17, 1301537881123043138, 1080861680123364362, 1367, 2976875556073652918, 2571552053315490850, 2571332336068493318, 1367, 17, 17, 17, 702559277038884690, 17, 17, 17, 1769911633427903594, 17, 972774472100006546, 1080860592550556810, 1367, 2769348740054189714, 2337363910053996530, 2364279860683236286, 1367, 17, 17, 17, 306241976818649666, 17, 17, 17, 1454658864545138618] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_1_0_8_b29_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.r suffix733 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.r ([0, 972775554816784514, 756603201998092698, 1367, 1371, 1367, 1371, 1367, 1371, 17, 900717892168079850, 351278918261241978, 99077742678997378, 2004098744974685970, 1832962336957200386, 1400616901935683002, 1134904979027621618, 531422232376986602, 216170756425334054, 1367, 1371, 1367, 1371, 1367, 1371, 17, 504400712215305326, 8855365845560138, 8591878007245778, 1733882109808728554, 1481680951406328562, 963767020373027130, 558443564800768690] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_1_0_8_b29_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.l suffix766 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.l ([0, 117092356584161526, 8495542756450614, 8118208555188350, 21, 2138134469689679878, 1367, 1, 1200793226318192646, 513408247623181434, 8908796002018850, 21, 21, 1724875757866811494, 1098875933539017222, 1435951271807623174, 494981026219139078, 8433411155379810, 1367, 7594140194710882, 21, 1607218680262787078, 1367, 1245784249868759046, 7084122190573974, 27018868952057802, 21, 21, 21, 1373594037358937078, 522414321815045626, 333263284191510558, 8266131830072434] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_1_0_8_b29_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.r suffix799 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.l.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.l T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.r ([0, 1375, 7788405741586410, 21, 21, 1375, 1371, 268461096105607174, 286150098837054294, 21, 21, 21, 21, 522415748045140902, 27020398759966010, 8364078860272222, 7968511944402122, 1375, 7444842256878186, 21, 21, 1367, 1371, 1375, 1375, 21, 21, 21, 21, 1367, 1375, 1375, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_1_0_8_b29_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.l suffix832 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.l ([62802188630694634] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_1_0_8_b29_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.r suffix833 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.l T5_8.r.r ([8187865530633366] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_1_0_8_b29_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.l suffix834 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.l ([7708239113361746] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_1_0_8_b29_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.r suffix835 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.l T4_0.l.r T5_8.r.r ([7259981991504546] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_1_0_8_b29_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.l suffix836 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.l ([0, 2002563621715573766, 1425901302301678894, 1515287552049805922, 826070318681373766, 3618818227678394554, 3226785363242515290, 1363, 1418435975351188870, 504188440065044478, 440443437645298846, 7663476222164406, 2948529551923972386, 1367, 2704930551608621042, 1367, 9, 5, 2857402078047764030, 1696893891979296526, 1133803896728363006, 998295642616889126, 412634980137312254, 2777102494653664066, 2425856907742870814, 1875819833258409470] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_1_0_8_b29_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.r suffix862 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.l T5_8.r.r ([0, 1105979152746503654, 970730830163725902, 510713238325460294, 402539182690819550, 1363, 1379, 1363, 1363, 296531225293213694, 260177582734290942, 7347409721007590, 7163078297570862, 1379, 1371, 1363, 1363, 9, 9, 9, 9, 2361857324156182262, 2064505987950690126, 1910750668772081014, 1568270826724130502, 854374685996945406, 710101666445930494, 187279712655450110, 97076225414234110, 1957526526399610862, 1669077029589340158, 1245122989519798246, 1006274622648868862] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_1_0_8_b29_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.l suffix895 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.l ([0, 5, 358214532683790842, 6758381045529450, 5, 1383, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_1_0_8_b29_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.r suffix902 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.l.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.l T3_1.r.r T4_0.l.r T5_8.r.r ([0, 194736295665204230, 5497433752419590, 1639836768205273442, 1306315725450771162, 1179951431407344034, 6635527850949638, 6538989837261958, 21, 21, 1363, 1363, 653821434111457538, 221212459296357034, 1342634136191368422, 6503113556631142, 6441815833452134, 996696107297799502, 555132726949183158, 482631592007695574] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_1_0_8_b29_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.l suffix922 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.l ([8494544881027794] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_1_0_8_b29_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.r suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.l T5_8.r.r ([8160808708336570] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_1_0_8_b29_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.l suffix924 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_1_0_8_b29_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.r suffix925 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.l T4_0.l.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_1_0_8_b29_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.l suffix926 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.l ([0, 17, 693550542904962614, 288226378983009470, 8450083228568934, 2588615416140204402, 2201534546445445882, 2228274669451659458, 1367, 17, 17, 17, 8942214069611870, 17, 17, 1337230446569745162, 873236761355620350, 656905426221473638, 143240858101202942, 2174086337784179830, 2218849655300467490, 1606456862716280134, 8712973974032342, 1507786689775889566] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_1_0_8_b29_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.r suffix950 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.l T5_8.r.r ([0, 135104777257119662, 17739134984237054, 8046115734015358, 7831032277716406, 1679451240919928134, 1371, 1367, 1371, 17, 144112251913424662, 8511888268602718, 8274831717723518, 1535599936171109558, 1166428255424818726, 531420553624259926, 8968422085488382, 611782422457438206, 476490243896569854, 7847722131247038, 7637105524780918, 1741903500975533694, 1363610263095767038, 845410286909489150, 655987265409847294, 21, 21, 1625108978354654638, 1143522885128572886, 773972629163323150, 395556486562287614] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_1_0_8_b29_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.l suffix981 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.l ([0, 8019272482912962, 7602119446989690, 21, 21, 1453501602043016994, 1367, 78656968050341882, 8643241614781234, 21, 21, 21, 1346008947691735154, 8906102799018762, 8563175896766058, 7768481800907010, 7767865872408198, 21, 5, 700723533403127270, 21, 21, 21, 1543582390489590538, 584513581768334734, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_1_0_8_b29_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.r suffix1007 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.r.r.v).add T2_9.r.r.v).add T3_1.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_5.r.r T2_9.r.r T3_1.r.r T4_0.l.r T5_8.r.r ([0, 7373807516535786, 21, 21, 21, 1367, 1375, 1375, 1375, 21, 21, 21, 21, 1367, 1387, 21, 21, 21, 21, 21, 21, 6958844508790686, 6757298856222574, 6229885777247502, 21, 21, 21, 21, 21, 7895186767064798, 7592473042595510, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_1_0_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_1.r.v).add T4_0.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_1.r T4_0.l T5_8.r suffix538 = some suffix1040 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.r T2_9.r T3_1.r T4_0.l T5_8.r suffix539 = some suffix1040
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix832)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix696)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix575)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix572)
            · exact ok_root_1_0_8_b29_b0
            · exact ok_root_1_0_8_b29_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix574)
            · exact ok_root_1_0_8_b29_b2
            · exact ok_root_1_0_8_b29_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix641)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
            · exact ok_root_1_0_8_b29_b4
            · exact ok_root_1_0_8_b29_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix663)
            · exact ok_root_1_0_8_b29_b6
            · exact ok_root_1_0_8_b29_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix700)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix698)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix697)
            · exact ok_root_1_0_8_b29_b8
            · exact ok_root_1_0_8_b29_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix699)
            · exact ok_root_1_0_8_b29_b10
            · exact ok_root_1_0_8_b29_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix766)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix733)
            · exact ok_root_1_0_8_b29_b12
            · exact ok_root_1_0_8_b29_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix799)
            · exact ok_root_1_0_8_b29_b14
            · exact ok_root_1_0_8_b29_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix922)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix836)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix834)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix833)
            · exact ok_root_1_0_8_b29_b16
            · exact ok_root_1_0_8_b29_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix835)
            · exact ok_root_1_0_8_b29_b18
            · exact ok_root_1_0_8_b29_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix895)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix862)
            · exact ok_root_1_0_8_b29_b20
            · exact ok_root_1_0_8_b29_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix902)
            · exact ok_root_1_0_8_b29_b22
            · exact ok_root_1_0_8_b29_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix926)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix924)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix923)
            · exact ok_root_1_0_8_b29_b24
            · exact ok_root_1_0_8_b29_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
            · exact ok_root_1_0_8_b29_b26
            · exact ok_root_1_0_8_b29_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix981)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix950)
            · exact ok_root_1_0_8_b29_b28
            · exact ok_root_1_0_8_b29_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1007)
            · exact ok_root_1_0_8_b29_b30
            · exact ok_root_1_0_8_b29_b31


end MUB6Joint.Seed0Native.Slab05_09
