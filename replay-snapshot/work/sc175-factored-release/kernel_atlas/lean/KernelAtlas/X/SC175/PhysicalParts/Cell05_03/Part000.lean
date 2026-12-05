import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_3.v).add v.v) T1_5 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1580759979748015190, 1922269507120798322, 2625112068474280314, 2309447442715646266, 5, 5, 3137866280984385474] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix7 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 5, 5, 0, 0, 844692427859041350, 1479295217692580786, 673555303240834094, 0, 2028276898278152954, 9, 3197563135048339478, 0, 0, 9, 9, 3254457669117937802, 3110360073010243818] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix26 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([5, 0, 0, 1686416751216040946, 2163252971238857666, 2747564417301355482, 0, 0, 961592401086913734, 1677084105352682542, 7225001317326158, 0, 1560034156237299086, 1105338161820605862, 1955643220251647278, 7022716805103134, 798723891605282430, 2046484600137456618, 1488381002165263550, 2280144032443145374, 1577951754832584134, 0, 2261843988833115074, 0, 17, 1990607656489852366, 2235327397819849758, 2423524506740989366, 2855289399739475306, 0, 7294472829271078, 6978002186562806, 97032050724634622, 0, 835419633544460994, 604082172313856826, 2729187683298674546, 7205292272413362, 1451365643697209198, 0, 3643418613612941470, 3244711597739935906, 7320173424699714, 0, 7592663212881802, 7904344971613874, 1246780221621622522, 0, 647908747091341318, 0, 0, 1966668344688820230, 0, 2363567375220586402, 2975837021248649602, 3218961033686275690, 0, 1652817859308369346, 0, 2724304572259497106, 0, 0, 0, 3425992238321469450] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix90 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3332671277902314630, 7497903354420622, 0, 1721174409990905774, 0, 17, 0, 0, 420649495086006270, 0, 1040338732770577966, 1738457766727667710, 0, 3152526700214031246, 3716327319308105586, 21, 0, 1378388952430647186, 1904059476335524210, 7663109433837546, 1400615160996468130, 423334368140826274, 81062320032737354, 8362776275260190, 0, 0, 1292284991370637318, 8662761579884822, 1454203616364557006, 1489924465976774662, 0, 2580278011479691270, 3317993172541240402, 3164353603023785990, 2696462109292355590, 4610626661626716210, 3731312784885911558, 0, 1886690073218953222, 1152833049763180646, 0, 9, 2497872972710770130, 9, 9, 2850274155054494014, 1787654784052212518, 3083340142584862394, 9, 2804816685477539846, 1850653007968448518, 3209327081158325314, 2344804006182827522, 2110942525814212090, 2084127680372842502, 1616035257586290694, 2588263149319966814, 2101953614530413214, 2399251574773366790, 0, 2831925644071239686, 3611171004098490374, 2643611186178961430, 2759565100261883910, 2291442088873115654, 3263836179030831110, 2597722321891221510, 3011581858646933510, 2624479617236615174, 0, 1598645922351718438, 2390059932468117510, 2165029686351552518, 0, 1, 2318235168649306118, 3065414385308516358, 2552303867726143494, 1, 2912169144859066374, 2507065655995088902, 1, 2597260279178133510, 1, 2471151633152049158, 2696269964383944710, 0, 0, 3434023217280423914, 4609893024694243982, 4608741050666009278, 0, 0, 9, 9, 0, 3307421634527606522, 9, 9, 2560563874435278498, 0, 3898324154234484226, 9, 4177354401200796294, 3020238405761918114, 9, 9, 3664383712766590982, 3110793832852455430, 4609277641998095102, 4087336611139191574, 0, 9, 3618636708551182178, 0, 4060059179740295174, 3128202239927275902, 4005013349480109658, 9, 3564575638368382982, 3010959331235598342, 4148834409605813274, 3271156429623354778, 3353407147041595398, 2939331780792434694, 4582019211440943110, 3996974841913278470, 1, 2822071176508391430, 3933483685712486406, 3492422073432276998, 3038350845715816630, 3861207532192490570, 3307827633489814930, 3173537664140493022, 0, 2552217172481090286, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix228 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2972382783201727522, 0, 0, 2504008412768807746, 17, 3152527009158492662, 0, 3556226669338882054, 0, 1832116231791675866, 1044831692133602882, 252198419567032234, 1580436511989358598, 756603192329187734, 0, 2479833814485835782, 2110899593564655710, 2614905949947101190, 2443971637195317254, 2597067627556241414, 0, 0, 0, 2938304083480470302, 2542409219473966282, 3028736236126208006, 2848918006655385606, 3527607132292104854, 3244416917056144254, 2713704250351370246, 3073156986341769774, 2948111418700414982, 9, 0, 2525019653242675398, 2929631067015308450, 13, 2840227637952675846, 3261956326307497506, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix268 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2909949877606377690, 3242600214719039610, 2847021079803719958, 0, 0, 2422944126207252530, 2991057412472696838, 0, 3308925080568999942, 0, 0, 2839365630219051134, 3119002222427324526, 2883368085222925626, 3099993564741780842] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix283 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 2225877199275166290, 0, 0, 0, 2118252190784883538, 2243992452206594906, 2072323872105995266, 2271339183289953226, 2072763358929210574, 9, 2541041315339938250, 2514393250881137354, 0, 0, 9, 2127347204940451174, 0, 2397404678204682702, 3164370997088350246, 2397739259063416242, 3236173359527260166, 3574576219610534702, 2460931319357244514, 2605186772164920650] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_3.v).add T3_7.v).add v.v) T1_5 T2_3 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix309 = some suffix312 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0, 0, 1721901029478586450] ++ tail) = some tail from by
      intro tail
      rfl) suffix312
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix312 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 9, 2118472093110528554, 9, 1479823598795822290, 1795092318788949986, 0, 1578066775213230866, 1641327992760880130, 241430492651334378, 1316920231041430630, 0, 1801914543625612958, 1095483013353499734, 2072367972829695302, 1568532497948994218, 0, 9, 9, 9, 1235336201832410710, 9, 1289537512286744294, 9, 2162597702346100278, 2171798248143515262, 2135976197965507790, 1703485962059459966, 9, 0, 9, 1730357957731872766, 195, 9, 1253174653021466622, 195, 195, 9, 2036417773846130686, 195, 195, 1991478508691771358, 1622254043174940670, 195, 195, 9, 9, 195, 9, 195, 9, 1721289357415043070, 9, 195, 9, 9, 9, 2036932723111201754, 2073110813193235606, 0, 1442092792135602046, 1442290575379419094, 699531283979677262, 627579242898427798, 1829103078178565926, 1351572465324896246, 1829322800115347334, 1405958442302058494, 1050394240253103662, 663405730474208574, 996460909786558406, 582464082374512294, 2090514140935704022, 13, 2090707500363230774, 1703187410292051838, 1559472521884331086, 1181407648392637394, 1559604334304619918, 1140989600837872910, 727731558352892962, 7155524444435674, 0, 357935011730828146, 231904590648405326, 1488091745847744850, 628107008782666010, 1274019799742764418, 0, 591664795549839006, 195, 701570371001775678, 8086916872201874, 195, 195, 115224417434478938, 7305041179945218, 7164362928171786, 195, 807811189166427886, 1147514999782749458, 571151549963306282, 9, 195, 286563514025871346, 223530711327926522, 8364584656691230, 621073511589289990, 8540162936258990, 1434418467865986650, 9, 1380445640695679066, 1201712580404527110, 0, 7005921982704626, 141973336608688354, 7049843048196314, 6997228902075074, 7155310222871058, 8074099081347830, 8205868719662086, 21, 934686035720414882, 484493199345927954, 844728392214235202, 412558750559619186, 575703788688441350, 314873336957591558, 8470198500934246, 2325638217135425426, 2163271531192338218, 2370858519045523730, 0, 1928961205408688762, 1929049088869919682, 1568945914588613498, 2002390990386688190, 1597067024514539702, 2065687675271078382, 0, 1506775129774965874, 1479841492789683682, 1043133067051755122, 0, 330341668272221502, 7365892796999762, 1776261031138216274, 836495250235572990] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix460 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 2065386774073362978, 0, 0, 9, 9, 9, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1839222068372352846, 9, 0, 699874099553054718, 1838584914268884950, 1442325657082957822, 1856876183575154686, 1478670898794418174, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 474606363882147838, 1262849771238641662, 655075409432547326, 9, 1685454357909999614, 1595879181409799766, 1060135913685110342, 1641170006682889990, 970327803802116030, 1896013841180319054, 0, 1598775595698697958, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 0, 195, 8777240835720078, 1416650067298945658, 999551948763725830, 0, 7225660965219446, 7339899335355194, 7498021953875526, 7550833785625686, 8372775493772594, 8152954898122322, 8548431091099298, 709857897723972106, 304709854005483986, 503044158308494454, 151895329913322346, 144114714548494550, 8646008784081790, 0, 9, 0, 9, 2272975647433803186, 0, 1444006209644865378, 989300977730222002, 0, 340201908323557374, 7831957044927058, 1098288694256735674] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix309 = some suffix570 := by
  have h12 : allH [] run_root_7 suffix570 = some suffix570 := rfl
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

theorem ok_root_8 : run_root T3_8 suffix570 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([738237821687967750, 7977091944723134, 1436295063834005510, 0, 1237705630000562182, 0, 746945238386024454, 8469412376363286, 1975961691894431750, 1642844904958853126, 0, 1895160469761381246, 0, 0, 558391819103698950, 8820998620955142, 1724191070408556550, 0, 0, 0, 8204687009236490, 8275441948857086, 8952723587674686, 1454203616364557006, 1346574742680302006, 1498870469933789190] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix596 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2579513652397533066, 594472866585949706, 7967123702613906, 0, 0, 0, 1192854109078099514, 666530100471747618, 8459550586885218, 0, 1551591222579688238, 1052377760115568678, 2325954362988482566, 2137233934154301446, 0, 1795373828125206410, 701496746470413698, 1300329558216485026, 1876535907125645318, 2066051222694245698, 1408249258778701830, 729142574782067174, 0, 0, 0, 0, 1354284966723203078, 35641087187857414, 8653150499525150, 8951891219145754, 909241503408640006, 1400617183489397158, 1760175739324641286, 2418396046392750086, 2182902853359841286, 2327303931345055750, 2886102145339146246, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add v.v) T1_5 T2_3 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix635 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([0, 1490687392807639626, 8335494407350850, 7777861916559794, 8829356592916210, 0, 0, 3589376846038951450, 0, 3743629555469404146, 9, 3483273392514918170, 3805549040186173514, 0, 4609338923088857250, 4518129425752174598, 4608085849323370006, 4609709457429661346, 21, 0, 0, 4145239487618292510, 0, 4608546771490576346, 4610583878747358086] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

noncomputable def run_root_10_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_1.v).add v.v) T1_5 T2_3 T3_10 T4_1 v

theorem ok_root_10_1_0 : run_root_10_1 T5_0 suffix660 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_0 ([0, 3345511577761187882, 3336987901629589442, 4070845050141812858, 3998692317260244394, 4611594462867023426] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_10_1_1 : run_root_10_1 T5_1 suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_1 ([2139205430129408138] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_10_1_2 : run_root_10_1 T5_2 suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_2 ([8704565200615554] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_3 : run_root_10_1 T5_3 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_4 : run_root_10_1 T5_4 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_5 : run_root_10_1 T5_5 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_6 : run_root_10_1 T5_6 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_7 : run_root_10_1 T5_7 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_8 : run_root_10_1 T5_8 suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_10_1_9 : run_root_10_1 T5_9 suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_9 ([4598183395713499430] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_10_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_10.l suffix670 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_10.l ([0, 4049008296090877958] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_10_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_10.r suffix672 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_10.r ([0, 1253588387549951378, 9, 1190810672052900898, 998149312971102218, 4229750859072054514, 3645152728535177258, 0, 467, 467, 467, 1343, 467, 467, 1343, 467, 467, 467, 1343, 467, 1343, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 9, 467, 627, 627, 467, 467, 467, 467, 1513983528645890558, 997182275759928610, 1469237803693428918, 880238219465741286, 4607599860263637878, 0, 467, 467, 467, 467, 467, 467, 627, 467, 467, 467, 467, 467, 627, 0, 467, 627, 3535333090448842862, 467, 1343, 467, 627, 627, 467, 627, 3968162473623633926, 1343, 627, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 627, 467, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 467, 627, 467, 3462298859594008514, 4096589937789543366, 3879185915500765190, 4610378849666703446] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_10_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_10.l suffix790 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_10_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_10.r suffix791 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_10.r ([0, 1218201706063499926, 674224743522596522, 539473177134114050, 0, 1343, 1343, 1343, 1343, 1343, 1343, 467, 1343, 0, 1343, 467, 1343, 1343, 467, 467, 1343, 1343, 467, 467, 627, 627, 467, 467, 1343, 467, 1343, 2832427319926295654, 627, 627, 627, 1343, 467, 1343, 627, 4223095809513672710, 0, 1343, 647, 647, 1343, 1343, 1343, 647, 647, 647, 647, 1343, 1577785792258084870, 853498097017770622, 880845150550708478, 0, 627, 627, 1343, 627, 1343, 627, 627, 1343, 627, 627, 1343, 1343, 627, 627, 0, 627, 467, 627, 627, 467, 467, 627, 467, 627, 627, 627, 627, 467, 467, 627, 627, 627, 627, 627, 627, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 0, 1343, 1343, 1343, 1343, 1343, 1343, 0, 627, 627, 1343, 1343, 627, 627, 1343, 647, 627, 627, 1343, 627, 627, 627, 1343, 627, 627, 1343, 627, 1343, 627, 627, 627, 627, 627, 1343, 627, 3971847843945895466, 4349358917647818758, 4214426645140656134] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_10_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_10.l suffix932 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_10.l ([4607859157315118378] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_10_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_10.r suffix933 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_10.r ([0, 4608135790622722130, 4577085014572354170, 0, 467, 467, 467, 467, 467, 1343, 467, 467, 467, 4441978594268919278, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 4610130103560002226, 4609514837700163658, 4610279697606130162, 4607946232791139930, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 21, 467, 0, 467, 1343, 467, 467, 467, 467, 467, 467, 467, 21, 4608679484676944962, 4608041974737551870, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 21, 4608925542971414154, 4609699156121352242, 9, 4610742191542106290, 4609875819879327378, 4609023055531783030, 4608870320140785086, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_10_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_10.l suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_10.l ([4501297811270144958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_10_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_10.r suffix1047 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_10.r ([0, 0, 467, 1343, 1343, 1343, 467, 1343, 467, 1343, 1343, 0, 467, 467, 1343, 467, 467, 467, 1343, 467, 467, 467, 467, 467, 467, 467, 467, 467, 4430597562877090450, 467, 1343, 467, 467, 467, 1343, 1343, 467, 467, 1343, 467, 4285775192405317122, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 1343, 1343, 4438668400339720146, 4430223824042072378, 5, 4608237831910142774, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 627, 467, 467, 467, 467, 467, 467, 467, 1343, 467, 467, 467, 1343, 467, 627, 467, 627, 627, 467, 467, 1343, 467, 4609489077237175046, 0, 1343, 627, 647, 647, 1343, 647, 647, 647, 627, 627, 1343, 627, 1343, 627, 1343, 647, 1343, 627, 1343, 1343, 1343, 1343, 1343, 627, 627, 1343, 627, 1343, 627, 1343, 1343, 4609312588302652970, 4609936706626598834, 4555594899763762682, 4511042344547522402, 4610856549831686098, 4304497503740368714, 4421331205765470362, 4609418854106993406, 4609328417266471950, 4610430026276549794, 4610139282835945210, 4493168932449949378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_10_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_10.l suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_10.l ([3599149061747851270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_10_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_10.r suffix1185 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_10.r ([0, 1442128244722569374, 1388344431135682566, 3368779386104659974, 4607734906900620010, 3252239837967212550, 0, 627, 627, 627, 627, 627, 467, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 3279630459279622150, 3897384666489405446, 3681396559723077638, 3424339323139768326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_10_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_10.l suffix1222 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_10_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_10.r suffix1222 = some suffix1293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_10.r ([0, 1, 1514858336610537478, 1650317920178302982, 3216760659272540166, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 3208219549834919942, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 1, 3225961046148005894, 3199308832717307910, 4010055118364672006, 3573864142498062342, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1293
  | decide +kernel

theorem ok_root_10_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_10.l suffix1293 = some suffix1294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_10.l ([4237894614060622574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1294
  | decide +kernel

theorem ok_root_10_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_10.r suffix1294 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_10.r ([0, 21, 0, 21, 467, 467, 21, 4607734437681611038, 0, 467, 467, 467, 467, 467, 467, 467, 467, 627, 627, 627, 627, 839, 21, 627, 627, 627, 627, 467, 21, 467, 21, 467, 627, 627, 627, 21, 21, 627, 21, 21, 4609136241148810818, 4608138542522851534, 21, 21, 4608548778018739238, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_10_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_10.l suffix1341 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_10_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_10.r suffix1341 = some suffix1426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.l T2_3.r T3_10.r T4_1.r T5_10.r ([0, 4608314936871018654, 0, 627, 467, 627, 627, 467, 467, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4608864666897944654, 0, 627, 627, 1343, 627, 1343, 627, 1343, 627, 627, 627, 1343, 627, 1343, 627, 1343, 627, 627, 627, 1343, 627, 1343, 627, 1343, 627, 627, 627, 627, 627, 627, 627, 1343, 627, 4608784883300111458, 4609417754855437794, 4609189520733516850, 4609699290011727266, 4608538781985251406, 4590972992792731654, 4608951613930845210, 4609277103723738086, 4608835158183010934, 4609858349629575654, 4609664320103044370, 4609893061546505442, 4482930813684858886, 4429213082187907078, 21, 4609497280725832454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1426
  | decide +kernel

theorem ok_root_10_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_10.l suffix1426 = some suffix1426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1426
  | decide +kernel

theorem ok_root_10_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_10.r suffix1426 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.l T4_1.l T5_10.r ([4610483968840237638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_10_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_10.l suffix1427 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_10_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_10.r suffix1427 = some suffix1428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.l T4_1.r T5_10.r ([4610972058427281510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1428
  | decide +kernel

theorem ok_root_10_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_10.l suffix1428 = some suffix1428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1428
  | decide +kernel

theorem ok_root_10_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_10.r suffix1428 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.r T4_1.l T5_10.r ([4610219528525141282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_10_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_10.l suffix1429 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_10_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_10.r suffix1429 = some suffix1430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.l T3_10.r T4_1.r T5_10.r ([4610760377284867090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1430
  | decide +kernel

theorem ok_root_10_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_10.l suffix1430 = some suffix1430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1430
  | decide +kernel

theorem ok_root_10_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_10.r suffix1430 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.l T4_1.l T5_10.r ([3979390349366927366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_10_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_10.l suffix1431 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_10_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_10.r suffix1431 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.l T4_1.r T5_10.r ([3727426179273924614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_10_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_10.l suffix1432 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_10_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_10.r suffix1432 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.r T4_1.l T5_10.r ([4608553296403801154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_10_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_10.l suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_10_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_10.r suffix1433 = some suffix1434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_5.r T2_3.r T3_10.r T4_1.r T5_10.r ([4608857560991977938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1434
  | decide +kernel

theorem ok_root_10_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_10.v) T1_5 T2_3 T3_10 T4_1 T5_10 suffix669 = some suffix1434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_3 T3_10 T4_1 T5_10 suffix670 = some suffix1434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_10_1_10_b0
            · exact ok_root_10_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
            · exact ok_root_10_1_10_b2
            · exact ok_root_10_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_10_1_10_b4
            · exact ok_root_10_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_10_1_10_b6
            · exact ok_root_10_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
            · exact ok_root_10_1_10_b8
            · exact ok_root_10_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_10_1_10_b10
            · exact ok_root_10_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1294)
            · exact ok_root_10_1_10_b12
            · exact ok_root_10_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
            · exact ok_root_10_1_10_b14
            · exact ok_root_10_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_10_1_10_b16
            · exact ok_root_10_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_10_1_10_b18
            · exact ok_root_10_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_10_1_10_b20
            · exact ok_root_10_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_10_1_10_b22
            · exact ok_root_10_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_10_1_10_b24
            · exact ok_root_10_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_10_1_10_b26
            · exact ok_root_10_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
            · exact ok_root_10_1_10_b28
            · exact ok_root_10_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
            · exact ok_root_10_1_10_b30
            · exact ok_root_10_1_10_b31

theorem ok_root_10_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_11.l suffix1435 = some suffix1503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_11.l ([0, 9, 9, 0, 467, 467, 467, 467, 467, 467, 9, 9, 2704758016895489166, 9, 0, 467, 467, 627, 627, 467, 467, 627, 9, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 627, 467, 627, 467, 467, 467, 467, 627, 627, 467, 467, 467, 627, 627, 627, 627, 467, 627, 467, 467, 0, 467, 627, 627, 627, 627, 467, 627, 627, 627, 9, 9, 9, 3309281810631673674, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1503
  | decide +kernel

theorem ok_root_10_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_11.r suffix1503 = some suffix1504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_1.l T5_11.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1504
  | decide +kernel

theorem ok_root_10_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_11.l suffix1504 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_11.l ([0, 1097720527636310434, 9, 854794617573992706, 0, 9, 1345800385568369678, 9, 467, 467, 2409062558084705566, 9, 467, 627, 627, 627, 467, 467, 467, 627, 9, 627, 627, 627, 467, 627, 627, 627, 2381610407029394250, 0, 1336872359740705798, 647, 2327971376513019222, 627, 1246712457802755110, 1343, 1237775627292150822, 647, 2337004989816606006, 647, 647, 1343, 1343, 2571236107955162350, 2408887091491007298, 2291285148851335838, 989598960797411722, 170169211437798674, 710600247481288978, 0, 467, 627, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 467, 627, 627, 627, 627, 627, 467, 467, 627, 627, 627, 627, 627, 627, 467, 627, 627, 627, 0, 627, 627, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 9, 1174646127801355326, 17, 627, 2147651606996905302, 2300976209977503046, 17, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 3111413560657676618, 3427140532186175658, 1660833560965956970, 9, 1580217686244893534, 3638546029451003362, 3030322258827135242, 3927137045793535082, 3246873264350546042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_10_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_11.r suffix1684 = some suffix1691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.l T4_1.r T5_11.r ([0, 9, 1025772674307680930, 2372576725006445378, 2336767830312864586, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1691
  | decide +kernel

theorem ok_root_10_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_11.l suffix1691 = some suffix1740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_11.l ([0, 9, 3980712811063679994, 9, 4611040172228918218, 4491744272099899862, 9, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 3989781235077549002, 4610367159901371010, 4610446402366446058, 4611118933322775474, 9, 9, 4496917427062953826, 9, 4610627074209044738, 4611233711793904290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1740
  | decide +kernel

theorem ok_root_10_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_11.r suffix1740 = some suffix1741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_1.l T5_11.r ([3674125057495189978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1741
  | decide +kernel

theorem ok_root_10_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_11.l suffix1741 = some suffix1867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_11.l ([0, 4395510006645062594, 3566592768758078542, 4143009558681360986, 3801034941756988462, 4457847605581322970, 4530564553557154998, 4214495145497729538, 4278037828794850186, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 4314444848238721962, 0, 627, 627, 647, 647, 467, 467, 647, 647, 627, 627, 627, 627, 467, 467, 627, 627, 627, 627, 1343, 627, 1343, 627, 1343, 1343, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 3147880908196716142, 3611883358050934318, 3256063983262236318, 4269179699000778158, 4044228449957715630, 647, 4134291629341154966, 627, 627, 627, 627, 627, 627, 627, 4341175651793902966, 627, 9, 3755998597683084734, 3409203988548582990, 4269153448152276294, 4089264549285445214, 4232984016925498566, 4152262184849645086, 627, 627, 627, 627, 627, 627, 627, 627, 4610560837743212890, 4611145425020492570, 4520537387134097626, 4557075996158728826, 4584661457265785418, 9, 4296088171705276730, 4475915068285917706, 5, 4520157301827184130, 4467567609197885954, 3926557775122928762, 4530618030228658514, 4610697511982782594, 4611216188721306138, 4511618436404615194, 4566118740411816338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1867
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
