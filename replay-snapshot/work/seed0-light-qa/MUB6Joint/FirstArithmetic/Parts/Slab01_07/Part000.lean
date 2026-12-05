import MUB6Joint.FirstArithmetic.Parts.Slab01_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_7.v).add v.v) T1_1 T2_7 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_7.v).add T3_0.v).add v.v) T1_1 T2_7 T3_0 v L5

noncomputable def run_root_0_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_0.v).add T4_0.v).add v.v) T1_1 T2_7 T3_0 T4_0 v

theorem ok_root_0_0_0 : run_root_0_0 T5_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_0_1 : run_root_0_0 T5_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_0_2 : run_root_0_0 T5_2 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_2 ([3398461317831466798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_0_3 : run_root_0_0 T5_3 suffix1 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_3 ([0, 2271172845423828334, 0, 5, 13, 1614104344855059966, 13, 1946442798748147142, 1, 1469417582648893294, 5, 5, 5, 1407193737343278342, 5, 2009998659684408510, 1, 1604973803006336534, 13, 13, 2306484881741323550, 2172005666653216566, 1874579310413618966, 5, 13, 5, 13, 5, 2325180496524352514, 5, 1983258862542658942, 1767271020416655358, 1352852005760491518, 0, 1910149860737605630, 2279515262149467686, 1, 1901547101590937598, 1, 2324208845192585214, 2630708338165292374, 2342856219103862630, 2792555817751683070, 1, 0, 1, 1, 1, 1, 1946913241654439934, 1974330397622427646, 1, 1, 1, 5, 0, 5, 5, 1722410161907178758, 5, 5, 5, 5, 5, 5, 1290144564484513726, 0, 5, 1, 1, 1, 5, 2361543016486804934, 2829173618271977470, 5, 0, 1, 1, 1, 1, 2010781128285413374, 1, 1, 1, 2092232554986872510, 1, 2838732311644781514, 2811657937381219226, 2379892888261361094, 0, 2882523660441951910, 3134768920855059590, 2982112897062149942, 2667814859991928294, 0, 5, 5, 5, 2452064111811369930, 5, 3082674178701138666, 5, 2497426266311892446, 0, 5, 2829926452428807486, 3464067099310219262, 5, 3690096946229288118, 5, 0, 2605432521969885182, 9, 3064314915483295742, 9, 2596846981921906318, 3109930964739375102, 1, 9, 3254698041927941550] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_0_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.l T4_0.l T5_4.l suffix122 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.l T4_0.l T5_4.l ([0, 13, 933265330631876502, 13, 13, 1730643747793804414, 1159029762694323710, 411291959949270462, 13, 13, 13, 2117856850538928994, 13, 1595844102501440758, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_0_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.l T4_0.l T5_4.r suffix137 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_0_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.l T4_0.r T5_4.l suffix137 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.l T4_0.r T5_4.l ([0, 339867357180780542, 13, 808312567377370974, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_0_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.l T4_0.r T5_4.r suffix142 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_0_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.r T4_0.l T5_4.l suffix142 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.r T4_0.l T5_4.l ([0, 1513393692873375742, 17, 17, 1450844503895203838, 671159489013063606, 17, 17, 17, 2053650137985326766, 13, 17, 2486180112018447518, 2269822809834707578, 2000160967853350646, 1603721270460546086, 17, 2603088249208405614, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_0_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.r T4_0.l T5_4.r suffix161 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.r T4_0.l T5_4.r ([0, 13, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_0_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.r T4_0.r T5_4.l suffix164 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.l T3_0.r T4_0.r T5_4.l ([0, 1059492975413997566, 1, 1014852606067744766, 23797389740449790, 1, 1, 1040585391748239358, 1, 492372964628058110, 1469158396905508862, 1005111954230086974, 2233907551989247998, 1972584562155154606, 1433661489093009406, 717396150010007038, 1015758670410764286, 6944141902925574, 2189522101933207550, 1666339942347026118, 1758271289340293118, 1113993106454371990] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_0_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.r T4_0.r T5_4.r suffix186 = some suffix190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.l T3_0.r T4_0.r T5_4.r ([0, 13, 1215980186314725754, 591470276273764946] ++ tail) = some tail from by
      intro tail
      rfl) suffix190
  | decide +kernel

theorem ok_root_0_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.l T4_0.l T5_4.l suffix190 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.l T4_0.l T5_4.l ([0, 5, 1132729169789066270, 1803140845843520442, 1442773943059487554, 1317051221768412382, 736060782571166854, 5, 1542222282955430610, 1452440415075572750, 952558667973008330, 5, 1506563294712830786, 5, 1857131685833873866, 1740433747242654698, 1236022154030488322, 5, 5, 5, 5, 1425515905055464090] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_0_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.l T4_0.l T5_4.r suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.l T4_0.l T5_4.r ([483798051920550714] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_0_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.l T4_0.r T5_4.l suffix213 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.l T4_0.r T5_4.l ([0, 529334866198666982, 21, 799779186012069270, 21, 1060874228531731958, 115233214750006606, 286906045371588606, 1317781228190964910, 637843572950834198] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_0_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.l T4_0.r T5_4.r suffix223 = some suffix224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.l T4_0.r T5_4.r ([6961126748408854] ++ tail) = some tail from by
      intro tail
      rfl) suffix224
  | decide +kernel

theorem ok_root_0_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.r T4_0.l T5_4.l suffix224 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.r T4_0.l T5_4.l ([0, 2063755806511209638, 1730217069162535950, 1586686489859726918, 960440285341425110, 17, 17, 2090152357529993214, 1612296238035148526, 5, 1784906395166972762, 1686266706869099798, 1172751105868700830, 9, 2072845683970285366, 1523015524827537062, 2424070340834499474, 2189610842545199714, 0, 5, 1974119117631789882, 1929505041199144214, 1587205476595014686, 2613211831732280598, 2405897076337548302, 1, 2054990173304790366, 5, 5, 5, 1713517071762988026, 5, 2379293060962982890, 1, 2091405714940501222, 5, 2100140944140540586, 2046589998391631094, 1677277722327391154, 2811247173004434670, 2603888505897622426, 2577460179704487542, 2253034430815804694, 5, 5, 5, 1803615598458968994, 5, 2523337974708444042, 2505798186623311294, 2244510630180560030, 0, 1649798797296933370, 13, 1105303252859099858, 13, 2108448880398965418, 1748073447772387442, 1586431725859249114, 933256673366317370, 1758183898908465738, 1406885944094628106, 1353238271559211770, 853365608316672410, 2135993489014397650, 1793588444467829074, 1740055013633301434, 1226548505108027914, 13, 13, 13, 2315386065487141298, 13, 1748381439054846706, 13, 1857236878466488738, 13, 1416324073910180426, 13, 2280020870736910890, 1937593947694045226, 1884135223361280794, 1316576895080339650, 2882346628700708158, 17, 2630382406057598958, 0, 17, 17, 2359893681915428222, 17, 17, 17, 2639679448164604850, 17, 2315736891065900294, 1847090517167413994, 17, 17, 3062454150043606574, 17, 17, 17, 2675145810031123458, 2170743317721065482, 17, 17, 2855685241933142802, 2549396946570000538, 2567806700476177526, 2090038984397904290, 17, 17, 3314655823397387582, 2909332432636312074, 5, 2163314424121661986, 2100694758123904022, 0, 5, 1551229482528938402, 1506509896076499746, 1141753867348744738, 2145334690561661690, 1875057484134095330, 1839424175781977018, 1461087043919551106, 5, 5, 5, 1317490721992743554, 5, 9, 1902667886992825282, 1596414634292681434, 5, 1632303213614995690, 1587618798570052266, 1191355224787261794, 5, 1992124832170383650, 1956535469839752002, 1560192800010541498, 5, 5, 5, 1389601195584133626, 5, 5, 5, 1704536304127056466, 5, 2558790997328796410, 2523408153983327702, 0, 2550152589836557226, 2306791471090506330, 2280257600601726118, 1919811773586742082, 17, 17, 2927970512053214774, 2594511132723207198, 5, 9, 2271584480982473854, 1974268093219740522, 2928287283121495174, 9, 2766434584252915110, 2505028280705358950, 2712229468532906802, 2477849220934015386, 2460375274617838654, 2099920737442732650, 3305921320734170182, 3008684166335527434, 3180101782453886422, 2882574511956474746, 5, 2406288305235696170, 2406710113428577326, 2118400959297100514, 5, 2910053377708677834, 2937571404343680334, 2703177936852229082] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_0_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.r T4_0.l T5_4.r suffix411 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.r T4_0.l T5_4.r ([0, 23441459051215942, 1179950927513332666, 9, 330472882666740674, 9, 1059145064108375002, 1801897247764494290, 960392619937519842, 17, 1828469599945189618, 1378109903975244806, 1820900467677337746, 1033201721733552506, 456820332281116202, 2279330639948028098, 0, 9, 1496438718423406834, 1163278242712180330, 9, 2198318000443734338, 9, 9, 9, 1577872625424669170, 9, 9, 9, 9, 2171675162960099162, 9, 1640501396229109658, 1271338537547879602, 17, 9, 2423375016898615314, 2009211419330159890, 9, 9, 1722005551665125650, 1343747571579246242, 9, 9, 2342846484632107370, 9, 1244065752916764106] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_0_0_4_b14_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.l suffix459 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.l ([952206612880490494] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_0_0_4_b14_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.r suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.r ([6345623825997734] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_0_0_4_b14_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.l suffix461 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_0_0_4_b14_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.r suffix462 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_0_0_4_b14_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.l suffix463 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_0_0_4_b14_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.r suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.r ([915161549634768894] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_0_0_4_b14_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.l suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_0_0_4_b14_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.r suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.r ([420798804038569982] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_0_0_4_b14_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.l suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.l ([1015678911259877206] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_0_0_4_b14_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.r suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.r ([69888252332482326] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_0_0_4_b14_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.l suffix469 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_0_0_4_b14_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.r suffix470 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_0_0_4_b14_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.l suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_0_0_4_b14_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.r suffix472 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.r ([0, 1, 21, 1, 1, 1, 1, 1, 21, 1, 1, 1060072759452769670, 1, 21, 1, 1811086772692746134, 1, 1, 1, 1326127875690077470, 1, 21, 1, 1883843484117376726, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_0_0_4_b14_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.l suffix498 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_0_0_4_b14_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.r suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.r ([340199817673756670] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_0_0_4_b14_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.l suffix500 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.l ([0, 1, 943780269406559654, 1, 7950986677370766, 1, 1434082873903685558, 1, 1, 1, 1245617793617894678, 1, 440234536408719118, 1, 1650554345441205878, 1, 1, 1542837904823295710, 925933408478043518, 9, 8312003530161934, 2199826261596217342, 1578224797555376126, 1, 1007393332844933118, 1723060685748837878, 1299784340296703198, 1133885283096436734, 341542702740938566, 2200081125341142934, 1794748852629151342, 1, 1165142105103228926] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_0_0_4_b14_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.r suffix533 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.l T5_4.l.r ([0, 142245853648657462, 13, 21, 537779545290317374, 168572723466705378, 7453998782221870, 21, 718767491534298114, 21, 21, 1096603362419285310, 186903506903374682, 7717633051058054, 21, 13, 13, 8013005679020762, 13, 781062271966526630, 655093424014632914, 7779934250020166, 7560135704823914, 691913345661410146, 13, 8171138312600614, 21, 419, 412206908003645850, 8074269150355198, 7779789525289466] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_0_0_4_b14_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.l suffix564 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.l ([1007111806563577854] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_0_0_4_b14_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.r suffix565 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.l T4_0.r.r T5_4.l.r ([7383577991335670] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_0_0_4_b14_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.l suffix566 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2586256022830858238, 1, 2046897034964389886, 1, 3315227018057306110, 1, 1, 1, 2514664381648961534, 1, 1, 1, 3180620260861345790, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_0_0_4_b14_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.r suffix596 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.l T5_4.l.r ([0, 1612955875474423806, 545199436843805710, 916300659284422654, 6548078520069122, 2774223738354667382, 17, 1, 968316260758183934, 1126676795791831038, 419, 654660628008443902, 6952364511874462, 2693721663463940094, 419, 1, 419, 1801448296080735862, 1144173787582282390, 1069572956950327262, 253050398794869866, 2639116628824133054, 1981591598993640226, 2541109558561697790, 1738959716479925286, 419, 419, 419, 419, 419, 419, 419, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_0_0_4_b14_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.l suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.l ([1758719486877069310] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_0_0_4_b14_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.r suffix630 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.l T3_0.r.r T4_0.r.r T5_4.l.r ([0, 1, 21, 1, 871457669049621726, 1, 21, 1, 1, 358486832879788030, 1, 21, 1264045150513744918, 665146149026822514, 9, 1, 1506588439120452210, 1, 1489101668753201602, 926728056991886966, 44208038255365002, 1, 21, 1, 1173708905809018006, 1, 1282217432021605082] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_0_0_4_b14_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.l suffix657 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.l ([0, 1, 1434821496936602822, 1, 872443383564475950, 1, 1776830825057230286, 1, 1, 5, 1, 1, 1, 1, 5, 1506975959448820886, 1, 890682245260516910, 1, 1903002069032246702, 1, 1300320179770630142, 5, 5, 5, 1, 5, 1, 1543408766425243358] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_0_0_4_b14_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.r suffix686 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.l T5_4.l.r ([0, 1043061458302147570, 21, 21, 1371516058657103062, 799594618965465986, 548113910494928598, 21, 1245749572156791794, 21, 21, 1533750957874093214, 1123958954360052642, 971372775841209862, 21, 1088220758582238082, 511892489125239314, 233350759389863158, 21, 700625746309160770, 853761225887062698, 575421612732456622, 7977444472986530, 1317895212864904098, 908155981584669338, 746514349874486446, 21, 1641916582319889494, 1209624232997165850, 1061620801624612302, 377228161408048238] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_0_0_4_b14_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.l suffix717 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.l ([998464921270886398] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_0_0_4_b14_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.r suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.l T4_0.r.r T5_4.l.r ([7770241762131702] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_0_0_4_b14_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.l suffix719 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2442984848088899414, 1, 1, 1, 1, 1, 1, 1, 2398195039474818686, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_0_0_4_b14_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.r suffix743 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.l T5_4.l.r ([0, 1857385350842818126, 5575300521311938, 1227637763076349950, 7312665676570470, 2595209648093208574, 954932273350492158, 1, 419, 1929715434785873334, 1506342323850583182, 1, 655909678873583254, 1, 2100113134713839134, 1, 1452359815761608702, 419, 419, 419, 419, 419, 419, 419, 419, 2082899454712618350, 419, 1534199059638656934, 419, 2721838151566892838, 419, 2308219288102125566, 419] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_0_0_4_b14_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.l ([1759158853965287422] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_0_0_4_b14_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.r suffix777 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_7.r.r T3_0.r.r T4_0.r.r T5_4.l.r ([0, 1, 21, 1, 1, 664977632867201022, 1, 21, 1, 21, 1, 1, 1, 21, 854934105779212286, 8416461590433094, 1, 21, 1, 419, 1, 998890671570967718, 1044049883151745022, 8609675671863038, 1, 21, 1, 423, 1, 540147679995817886] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_0_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_7.r T3_0.r T4_0.r T5_4.l suffix458 = some suffix807 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.l T2_7.r T3_0.r T4_0.r T5_4.l suffix459 = some suffix807
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix500)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix461)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix460)
            · exact ok_root_0_0_4_b14_b0
            · exact ok_root_0_0_4_b14_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
            · exact ok_root_0_0_4_b14_b2
            · exact ok_root_0_0_4_b14_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix464)
            · exact ok_root_0_0_4_b14_b4
            · exact ok_root_0_0_4_b14_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
            · exact ok_root_0_0_4_b14_b6
            · exact ok_root_0_0_4_b14_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix471)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_0_0_4_b14_b8
            · exact ok_root_0_0_4_b14_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix470)
            · exact ok_root_0_0_4_b14_b10
            · exact ok_root_0_0_4_b14_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix498)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
            · exact ok_root_0_0_4_b14_b12
            · exact ok_root_0_0_4_b14_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
            · exact ok_root_0_0_4_b14_b14
            · exact ok_root_0_0_4_b14_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix657)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
            · exact ok_root_0_0_4_b14_b16
            · exact ok_root_0_0_4_b14_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
            · exact ok_root_0_0_4_b14_b18
            · exact ok_root_0_0_4_b14_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix629)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix596)
            · exact ok_root_0_0_4_b14_b20
            · exact ok_root_0_0_4_b14_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix630)
            · exact ok_root_0_0_4_b14_b22
            · exact ok_root_0_0_4_b14_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix719)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix717)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix686)
            · exact ok_root_0_0_4_b14_b24
            · exact ok_root_0_0_4_b14_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix718)
            · exact ok_root_0_0_4_b14_b26
            · exact ok_root_0_0_4_b14_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix776)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix743)
            · exact ok_root_0_0_4_b14_b28
            · exact ok_root_0_0_4_b14_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix777)
            · exact ok_root_0_0_4_b14_b30
            · exact ok_root_0_0_4_b14_b31

theorem ok_root_0_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.r T4_0.r T5_4.r suffix807 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_7.r T3_0.r T4_0.r T5_4.r ([0, 21, 5162266313698702, 21, 21, 5984259065113958, 21, 21, 6513359303477818, 21, 0, 491842336395994730, 21, 17, 599699177118627850, 176867440155686954, 21, 21, 1468181226347784434, 752127354249708502, 5435107581114962, 21, 996443406171939946, 159882181734864082, 17, 17, 1343237197595145738, 1172426065218368278, 419, 636709590416966358, 419, 21, 419, 1189152611260883302, 419, 321237567104086526, 5198266764768274, 0, 21, 21, 21, 1200317757703321378, 21, 529668561426184242, 21, 21, 7067118575491802, 21, 21, 0, 357503482758060554, 21, 21, 1468858134961109650, 987167103060043378, 423, 21, 880324985216834282, 21, 21, 1550542674854149034, 1131805216288405586, 6608455502872358, 21, 419, 375755899321730138, 419, 21, 419, 1113145185410999286, 419, 427, 427, 303997115192145554, 423, 21, 427, 427, 423, 427, 6231206918096442, 0, 21, 21, 21, 423, 21, 21, 21, 423, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_0_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.l T4_0.l T5_4.l suffix900 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.l T4_0.l T5_4.l ([0, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_0_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.l T4_0.l T5_4.r suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_0_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.l T4_0.r T5_4.l suffix905 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.l T4_0.r T5_4.l ([0, 1659642429605575822, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_0_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.l T4_0.r T5_4.r suffix908 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_0_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.r T4_0.l T5_4.l suffix908 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.r T4_0.l T5_4.l ([0, 2675314097466534882, 13, 3035434908953909890, 2846283750676813666, 2693803485333879878, 2387593895473383578, 17, 3143520457258765454, 2909333371486169378, 3333569718259198194, 13, 3778528278761875994, 3544341167383078410] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_0_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.r T4_0.l T5_4.r suffix922 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.r T4_0.l T5_4.r ([0, 13, 2702167866281248082, 3350686452596208014] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_0_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.r T4_0.r T5_4.l suffix926 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.l T3_0.r T4_0.r T5_4.l ([0, 9, 9, 2657131988006722130, 2190389739932356134, 1757982749628590634, 9, 9, 2919052837442809598, 2666139496339290994, 9, 2118708990621973082, 9, 13, 9, 3180675118103025466, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_0_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.r T4_0.r T5_4.r suffix943 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.l T3_0.r T4_0.r T5_4.r ([0, 13, 2216052101782435098, 1785319713639757562, 2919413649678267078, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_0_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.r T3_0.l T4_0.l T5_4.l suffix949 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.r T3_0.l T4_0.l T5_4.l ([0, 13, 13, 2523699640243591538, 13, 2181839647565421242, 13, 5, 5, 5, 1857993625099573514, 3145117807679641330, 13, 2830499168618084442, 13, 5, 2767465886594897274, 2713800741645981914, 2416739543769159194] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_0_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.r T3_0.l T4_0.l T5_4.r suffix968 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.r T3_0.l T4_0.l T5_4.r ([0, 1263694894921160346, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_0_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.r T3_0.l T4_0.r T5_4.l suffix971 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.r T3_0.l T4_0.r T5_4.l ([0, 1570027834330594606, 1088169063039515170, 9, 1777342144118266858, 1133512536642034314, 9, 13, 2399345182186150586, 1841048654610560890] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_0_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.r T3_0.l T4_0.r T5_4.r suffix981 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.r T3_0.l T4_0.r T5_4.r ([620252098832148170] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_0_0_4_b28_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_4.l.l.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.l T5_4.l.l suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_4.l.l.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.l T5_4.l.l ([2874325059441269306] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_0_0_4_b28_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_4.l.r.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.l T5_4.l.r suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.l.v).add T5_4.l.r.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.l T5_4.l.r ([2774885769523763162] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_0_0_4_b28_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_4.l.l.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.r T5_4.l.l suffix985 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_4.l.l.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.r T5_4.l.l ([0, 5, 2289134142295644610, 2235732665410002142, 1794345439370156786, 3117245802943093950, 2936820923057052394, 2928574004832771774, 2613054544975764662, 5, 5, 5, 1920753405207255842, 5, 2748386160626637578, 2739941463814053326, 3689718568913476590, 2937511613093124810, 13, 2632023661900471486, 13, 3715732246766820478, 3481290705656346946, 3734300926467383190, 3369185099806759754, 5, 5, 5, 2109993039626770986, 5, 3144434904570272306, 3181215190796475910, 2919857596380748730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_0_0_4_b28_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_4.l.r.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.r T5_4.l.r suffix1018 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_0.r.l.v).add T4_0.l.r.v).add T5_4.l.r.v) T1_1.r.l T2_7.r.l T3_0.r.l T4_0.l.r T5_4.l.r ([0, 13, 13, 2657150056536217586, 13, 2081569024076388554, 13, 1974269196724344970, 13, 1461422054954768690, 13, 2505029590276118818, 2135524096811775530, 419, 1559780388535391898, 13, 13, 3044512512080680234, 13, 2541103310989370834, 13, 13, 13, 13, 13, 2918965472982472466, 2459792228865438614, 431, 1965227499634983942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_07
