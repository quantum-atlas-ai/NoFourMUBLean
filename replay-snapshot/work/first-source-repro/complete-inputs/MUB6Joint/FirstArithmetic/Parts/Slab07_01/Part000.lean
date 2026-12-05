import MUB6Joint.FirstArithmetic.Parts.Slab07_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_1.v).add v.v) T1_7 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2552542639376738866, 8801030055554894, 1053178214066614158, 1813925911999540302, 1256332779228253462, 21, 0, 485408002491641342, 8547287682640746, 8521096393820882, 8037294097779806] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([21, 8160661677420134, 990391702434663950, 297233819786308958, 8334751796522726, 0, 792631550568073930, 908793218456734790] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix19 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([6793930837158850, 214469694444534822, 592815773144053818] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix22 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4293425786613747302, 4237893649124719466, 3888042526513837834, 4132239429068321486, 0, 3926580621110243334, 17, 3868597437676992906, 4229932099391452490, 3709155885842960390, 17, 0, 2954367353573062826, 0, 5, 3450892017456584602, 0, 0, 1414402107280194798, 1847868379252127906, 6055891261946998, 519896639150749746, 2260814410957502546, 2198045242001716674, 959275454273533722, 0, 1451490877389141346, 5, 1729909479123710550, 1811620347108127126, 13, 1172619888988901382, 1288477388014875438, 1415193543206498886, 302796704665547030, 600513211724198006, 1720382121178003154, 131500799036486754, 0, 2225893217327379482, 5, 1199587950195634574, 5, 5, 348266986867782198, 1794607599673405718, 6495165260655594, 0, 6354797585936990, 0, 60670388866019334, 4133091859815066602, 3664261038035944778, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix76 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3643999495978481258, 3645551774653214990, 3146276739604500486, 0, 3278626672562575642, 3554155352649888898, 3110019218523140102, 17, 3008409832462400010, 2981484115606633838, 0, 2359893388883981418, 2017620680441427090, 0, 17, 2009387399900762118, 13, 1622768462687678470, 17, 1874837971932266502, 1621787604171026438, 13, 1190238258126630918, 1568408531092246534, 2054097838496034822, 878289123385798886, 0, 2270111444253012510, 5, 2248183508977578490, 1677127652113461254, 1883730483061215238, 1, 1999649038906946342, 5, 888210776961847302, 996802762743836678, 1442074263354134534, 1397482426652053510, 1765946729435230334, 1468717907381842142, 2235524016708252086, 0, 1059906453599612934, 1730907283093544966, 5923489776660598, 1068649538647109638, 0, 1172891937748856838, 1, 1641222155447001094, 1, 258538184608378886, 339805253554892806, 1051109918690443270, 1015274704378585094, 646366571793063942, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix134 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 0, 1, 0, 0, 1957318356556079110, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix145 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 1, 2714520823885807622, 0, 0, 0, 9, 5, 5, 3063708056803089050, 8238235333619030, 0, 2577495897378134450, 2829314718051604738, 1574466832398936706] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix160 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2165081694974410758, 1170934665847062878, 0, 8882446846674734, 3117236569564519258, 17, 1991939135207644278, 2495001860000537194, 2747203034970990954] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix169 = some suffix176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([17, 0, 2909332311917233898, 0, 3877607035622826142, 3053448014278338098, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix176
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_1.v).add T3_9.v).add v.v) T1_7 T2_1 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix176 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([3904627191479908482, 3762487464082003018, 0, 0, 4413060527069876894, 3656015698561340938, 4088237808550941946, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix185 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix186 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix186 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix186 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix186 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix186 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix186 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix186 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0, 1052218497335800502, 7628904237754562, 860187471546552610] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_1.v).add T3_9.v).add T4_9.v).add v.v) T1_7 T2_1 T3_9 T4_9 v

theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix191 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix191 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix191 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_2 ([0, 0, 9, 2368900459779254154, 9, 1130567939291621970, 0, 2188755726710758010, 0, 7169988085574306, 6351285790846150, 0, 797572711449624278] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_9_9_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.l T4_9.l T5_3.l suffix205 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.l T4_9.l T5_3.l ([0, 2180959464915927574, 2641180001761116166, 0, 17, 2981857941492809830, 17, 2017919955149488918, 2450696879753388038, 17, 3260614572647850678, 9, 1937835796826742790, 17, 2531383268661223430, 17, 2432322030315115890, 17, 9, 17, 0, 3090586189185196038, 3724872714119348374, 2721629437578551302, 2893153079285153798, 3616891816074518534, 3572607576164220934, 2253509828085563398, 2739313861989040134, 2874865907160039430, 2712037788018848678, 2946607598357377566, 3314895614748255530, 3482021381851562894, 2234788169240707366, 2774639581777814142, 2991252168240791814, 0, 9, 9, 1105751094268174870, 9, 9, 466890016251872282, 9, 9, 9, 9, 1253781063428912578, 9, 9, 673431720750421802, 9, 0, 1124311065284837382, 1497766837983313926, 1957221943138344966, 584318261825044974, 647298236324667726, 1219273246979833862, 1335584354371559430, 475985726134444038, 1124442602324967430, 1479146149297828710, 1785620077610446982, 9, 844762347054380322, 1061164235608494742, 9, 583527240518058806, 772872261036630222, 0, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 9, 1105179597230112774, 1139664508226343678, 1694161780763447302, 9, 268300804479066630, 150159860623226274, 1487, 1378848200396093738, 1640154259792631490, 17, 1783, 681682129587858050, 1783, 914510279479504494, 1487, 9, 1208129615522350098, 17, 1756412461492921586, 9, 528824149034575298, 545743150495271282, 1487, 0, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1499, 1695476577366130694, 2064956438570475526, 2226303340297175046, 2523919104342695942, 808909007630409734, 1461966274797633542, 1499, 1499, 2054780523855213542, 2478567488993612286, 1499, 1499, 1499, 1499, 1499, 1499, 1460507614731706614, 1938302444963921926, 2198293179065434726, 2568133705794928806, 691156453781291798, 1006655147664367622, 1499, 1499, 2080671058678231406, 2478188457590841350, 266010371377066550, 1397711515220676614, 2576066931720358042, 3062685240197182914, 1005950777455638978, 1389328959660889906, 0, 17, 1901239901047757298, 17, 9, 1172179631025953626, 17, 1747686161410694614, 17, 9, 1022598100760066706, 17, 0, 2171702366636611650, 2451158854528931458, 2801397296690993626, 3036068262053214186, 1496667734275004818, 1821155863293859770, 2126296710798908354, 2531920079042386314, 1667281839976887698, 13, 2252125268326799074, 2522781050263770402, 933753146009319114, 1141086335671972954, 1315499691756566594, 1838462605695178202, 17, 13, 1838835614963735266, 2037152456923683282, 2252608357275802702, 2468974807828405026, 1693749163327494906, 1991303518031542586, 626008482602362874, 950954412109513826] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_9_9_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_1.l T3_9.l T4_9.l T5_3.r suffix389 = some suffix444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_1.l T3_9.l T4_9.l T5_3.r ([0, 3316649696094543878, 2227904229292769286, 0, 2713606876118958086, 1, 3361720798969995270, 3433980668619874310, 1503, 2533981538197135366, 1503, 3182253713295777798, 2713298961080877062, 1885313529970982918, 2326393665539137542, 1, 2812168112522047638, 3046601454523629574, 3491657501447078446, 3681142937029607678, 1503, 2560749041844600838, 1503, 3501500329060925542, 2280866046696660998, 2829804089668173830, 13, 1668842450033852422, 2074254282497810438, 1787, 2596328979977854982, 3074361287398891526, 2118973455669633030, 1, 13, 1921281764186133634, 0, 13, 3243629668779669058, 13, 2163640798636152274, 2506134444126065698, 2892599586596280146, 3172174606828508562, 13, 1596231398330102438, 13, 2244195590018683902, 13, 13, 2703351276015458794, 13, 13, 2911942194548593422, 1695055502508958142] ++ tail) = some tail from by
      intro tail
      rfl) suffix444
  | decide +kernel

theorem ok_root_9_9_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.l T4_9.r T5_3.l suffix444 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.l T4_9.r T5_3.l ([0, 3035433521296254682, 3724485075387015990, 3571362266415994514, 0, 17, 1527, 17, 2116696908121439702, 1487, 17, 3796610867747879950, 17, 2666138725774856918, 17, 1234608049088362490, 1487, 17, 2729715643795371930, 17, 17, 1487, 17, 17, 17, 1487, 17, 0, 1527, 4607859379104051334, 4472082066539083538, 4445746722843538738, 1527, 1503, 3914461497416890610, 1527, 3089987624450445318, 3198843553085304838, 3787535211848028982, 4310217149051269126, 1527, 1527, 1527, 1527, 3571362782678476906, 4093947980113642994, 17, 4391017990840256562, 1527, 1787, 3832570670796385334, 4238238075176020490, 2945362684287304914, 3297039545327133294, 17, 3832571835366065370, 1527, 1787, 1527, 1795, 2945361020987128274, 3490297236103829586, 17, 2990398456989323438, 17, 1774425531521807882, 0, 2324995512278093830, 2559640037888249862, 3017683670887559270, 3135489684377563142, 1613910002337050638, 2091652313909866502, 2379046828801782486, 2712603772617486550, 2577381783149965318, 1334897974882095110, 1767489880909623302, 5, 2181372548443148294, 2314859003406713166, 2630788181559803910, 3278629296644600206, 1139419432502202478, 1928604571168526342, 2368901381944161514, 2864298027638362406, 897104146538713094, 1550719639182561286, 17, 2090373414500667398, 17, 2729364933694191034, 3215578275105294266, 2179749356404399174, 0, 3260614486143072986, 3652472071932017010, 3886614833324665466, 2945362306093677894, 3472284089066118106, 3404729063512059238, 3868600254086827134, 17, 3089671652654720642, 17, 2260815403914865138, 2648354073636743082, 17, 3278628892572420442, 3404730060807199626, 2819261671481048654, 3089697774476729606, 3508312370462727574, 17, 2603186136235293338, 17, 3035433867976354434, 17, 1945563317886846650, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_9_9_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_1.l T3_9.l T4_9.r T5_3.r suffix565 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_1.l T3_9.l T4_9.r T5_3.r ([0, 4085758653962772486, 0, 4410417774001577990, 4248710288253919238, 4356189379047187454, 9, 1503, 4159139234444406830, 3915354910743483778, 9, 3271323290692444166, 1, 4094862223283326982, 3996235935815823366, 1787, 3118807502774472710, 3843121876016558262, 3933528261782106118, 4202650097409565714, 4293157496335164086, 4607613191242040914, 4572085754244834546, 1787, 4455603741590045366, 4166840265424127954, 4122230922611648098, 3500229293813014766, 3635763824182976518, 4130187882925793990, 4220752456481104254, 1787, 3379427883543478278, 4238283069321360062, 4256992273212961142, 3690827072913891518, 3414954464429577850, 9, 3108718930067304454, 0, 1, 3199001796608872454, 1, 2389109851519471622, 1, 2947125350594514950, 3073472465041068038, 1, 2424857233557352454, 1, 2811525619121741830, 13, 3481836663119810574, 3482430132976459782, 2361499675999993862, 2614017793945493510, 3153346345632772102, 3262017453402812422, 1947379341980573702, 13, 2415234939335593990, 2622769846222483462, 2866465662844358662, 3054257867277202238, 3334189421199978806, 3697921484276778274, 0, 3797071044839053234, 13, 4346017617292814642, 3698088609816697146, 3869709180467033922, 4490097577459698482, 4454728409990727938, 13, 3787694409485338194, 13, 2964168997086823826, 3216788390302712822, 3706629615853061978, 3860288564598048146, 3369167464981076906, 13, 3922643956630281454, 4112155892135844706, 13, 3422753306346224162, 13, 3370552891186783514, 3463610735881120066, 3343108444774762370, 2333585884159116198, 2721814643313525158, 2891319538617873938, 3162432931909383150] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_9_9_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.r T4_9.l T5_3.l suffix660 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.r T4_9.l T5_3.l ([0, 7592578482325730, 8266089450005922, 0, 7635755797596450, 1783, 223411974563855242, 1487, 7991610682526202, 8229182453287106, 422062938970368850, 440328025963387458, 7434059738015466, 7662947160442090, 7108153165846530, 6017700014700410, 21, 7644293631301954, 7864281755727818, 33989705457920922, 1783, 6255087221124990, 1487, 21, 7697753498774210, 7274823606750758, 7494820287376758, 9, 7091871362787170, 6396507467311786, 1487, 21, 21, 7302049304177122, 0, 1503, 1503, 1503, 1503, 8554723735848722, 36025059582665890, 485759846171703466, 1503, 7966661511533086, 485454144169095174, 1527, 1503, 8150786373588282, 8458821403063022, 8167858500203962, 107625496828703454, 1783, 1503, 1771, 1503, 7948613923383690, 8309485631915970, 1779, 1779, 7320887676052778, 70670779160683038, 1783, 1783, 21, 7931691694024034, 1783, 1791, 21, 21, 7679529303337986, 0, 8598386172102818, 8906300866955058, 557773459693935018, 603143707251046514, 620999776161429866, 21, 8334640531617730, 8642563749426698, 21, 8405645336365354, 8202578968439870, 8580870854765370, 21, 8624576425364354, 21, 21, 8106706683652130, 21, 6528791748089698, 7039549619290998, 21, 21, 7039292296477602, 7550058354719242, 0, 366649954917711182, 438822190222474358, 699194935769382910, 726203725965893630, 21, 78770588894511102, 9, 203940332999625698, 21, 1059949889028365558, 1424165348793392846, 690680489295683582, 0, 547076085003631418, 916582682509449538, 1771, 1775, 7355668227603458, 7619877452282578, 1783, 1779, 276895351863982122, 394182847063995938, 267096783410076194, 1783, 21, 21, 6880790555708138, 1783, 1280767162675370978, 1515104018412608194, 1685554627208027542, 1937941108713593942, 493129345590631734, 781491860454513666, 861923094372032374, 1181854829958405646, 564616005591128706, 726886638843599130, 816039396628241558, 1158559516300679882, 21, 6204273453342110, 6327878316850342, 21, 7152730168479070, 0, 21, 21, 7600897296649814, 7873743507787214, 21, 21, 21, 21, 21, 160090803690512382, 160266983148027902, 21, 21, 6010475211327986, 6130025990473454, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_9_9_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_1.l T3_9.r T4_9.l T5_3.r suffix819 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_1.l T3_9.r T4_9.l T5_3.r ([0, 486387474819752102, 0, 1503, 1976198756959772678, 1503, 2723655547859562502, 594471915464114838, 1503, 1868990797202501950, 1210344851093938182, 1, 1503, 2119790680219914246, 107881318447427590, 639156290878173302, 1381969286565326854, 1503, 1669963831294754822, 1503, 1503, 8846390844859666, 585465970569118334, 1503, 1503, 647263773079363590, 1381253780445601798, 1503, 1503, 8266252466578142, 215731288892874758, 1503, 1503, 0, 3011758646765666310, 1, 3236798994421964806, 2274316318069285118, 2362757164820701190, 1597914375248429062, 0, 783622063762536122, 108047373942387670, 8748843187423162, 153118468561643922, 783622999963780962, 8976437066197674, 21, 8432329453209170, 8925159502377902, 21, 882703801468339514, 0, 1, 1426086727360204806, 1, 548565861787308038, 1183389000161284102, 665014176978518022, 1042991149875011590, 1605993896597979142, 21, 7888209110618374, 710419221895548934, 943850299585429510, 21, 1732455535609708550, 7848531183457682, 530421210433984330, 0, 1326612876223321906, 1750153877400851746, 1775, 1775, 8011793242806546, 548637695920838322, 1775, 1775, 547543244302111606, 989116262003699966, 1787, 1787, 7681991169492442, 8038744088167190, 1787, 1787, 1749432099531659682, 13, 2208342001600961298, 2487741314829916618, 1069845579233761994, 1353695685492349330, 1506281386263190694, 1848731132854541114, 13, 1505570058640824538, 13, 21, 331537527708063474, 312784197020293826, 781405217819203706, 0, 3046874261307708626, 2111440485833774578, 2308301515360837934, 1025879531503075414, 13, 2191163291554814426, 1389602376276751970, 8125797828106746, 0, 8195436935449114, 8582774181976250, 1779, 8969517804755922, 8405507356093590, 8801477268958194, 21, 21, 7848119708379346, 8204704884426482, 21, 21, 21, 422083387763727106, 394648021112987414, 836159457418288486, 21, 8169030842719838, 21, 7523798346316306, 21, 8848153722698282, 0, 304331117620150646, 465907056933404878, 1245293502755921926, 21, 7259932988711978, 7577172133011638, 393972187190976518, 21, 21, 13, 21, 60882157615125682, 1007245007949676998, 7391589762959450, 7832068287686170] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_9_9_3_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.l suffix969 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.l ([0, 1344060612668849462, 1487, 2361152847652790014, 2793718786044198158, 1160195880275622974, 1281977787824389002, 2065102744753781974, 546897606429637082, 1487, 5, 2028221865297705274, 5, 448882380703267130, 5, 1352193704909287422, 1487, 2324557944448430078, 2738801363322114046, 718289143782223870, 799521062473347070, 1974336367897841662, 5221790761594454, 1487, 1801445960249384470, 6694427203456358, 6852885504777318, 762595149355155342] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_9_9_3_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.r suffix997 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.r ([0, 1527, 1503, 1527, 1527, 1480426441995459170, 1779, 2407543596170345434, 2794985603249207826, 1527, 1527, 1527, 1527, 863328333306263370, 1282277876955084114, 1794984306028837058, 2137381413471647522, 1527, 1779, 1527, 1779, 1779, 1779, 2361733990445203454, 1779, 1527, 1787, 1527, 1527, 1791, 1779, 1527, 1527] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_9_9_3_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.l suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.l ([2378416747725192254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_9_9_3_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.r suffix1031 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.r ([0, 3451271745812060954, 3492068411795888506, 3037529097988021310, 3154755200925334138, 3045824797675092194, 3334275427962189626, 5, 5, 5, 2776435317652060298, 5, 3617126976007892438, 3626605075476827026, 3635621079414524794, 3108927397365554958, 3226320574530763918, 9, 3368699169932672150, 3482063568947894714, 17, 3581257015469791826, 2523213211365277078, 2874828757493685050, 3216979415799364402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_9_9_3_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.l suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.l ([358388020853423630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_9_9_3_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.r suffix1057 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.r ([0, 1237429974570769066, 1390816244264491450, 1876567286915668914, 2138004763088747274, 1192649064927590962, 458483161341294818, 773832218345731922, 5, 1624463006047926410, 530813434095016122, 5, 755382086989147606, 881839117786283334, 1651061850104946454, 1957561710612684542, 728549605384260798, 791819902174379102, 1507509611999321438, 7784910177008466, 8123645288937962, 682858299510447462, 1142366670891776898, 21, 8325637709724338, 665257317699730550, 737539211665431538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_9_9_3_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.l suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.l ([1550954030933474790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_9_9_3_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.r suffix1085 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.r ([1866540972632964286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_9_9_3_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.l suffix1086 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.l ([708135888088987786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_9_9_3_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.r suffix1087 = some suffix1120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.r ([0, 1015695601414697686, 1407693830219624654, 5, 2145800340228797222, 520905825506555162, 890306882772661086, 5, 5, 5, 1105917694546186246, 5, 5, 5, 5, 5, 5, 5887424567554998, 1787, 1450878618094794386, 1527, 7012164384069386, 1791, 771990661141362842, 1527, 6204212865987062, 591962684174061574, 960355892807594998, 1370487224386187710, 21, 7162376616719022, 5, 808292867364615210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1120
  | decide +kernel

theorem ok_root_9_9_3_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.l suffix1120 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.l ([1774996537953220978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_9_9_3_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.r suffix1121 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2477294617326778538, 2855966765081425530, 3450142779307456594, 5, 2172329107017168938, 5, 5, 17, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_9_9_3_b6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.l suffix1144 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.l ([6695057805335202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_9_9_3_b6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.r suffix1145 = some suffix1146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.r ([34042582895950082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1146
  | decide +kernel

theorem ok_root_9_9_3_b6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.l suffix1146 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_9_9_3_b6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.r suffix1147 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.r ([1298841782758406578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_9_9_3_b6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.l suffix1148 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.l ([0, 1631048511217905662, 1856176016415784958, 2630487185041207294, 1208646302877306878, 1, 662036536364470094, 17, 5991860956720990, 1180846388010127358, 2018112656074178558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

theorem ok_root_9_9_3_b6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.r suffix1159 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.l T5_3.l.r ([0, 1771, 1771, 3044713157849780222, 1771, 1771, 1771, 2325152230105042942, 1771, 1783, 1783, 1765418061364026710, 1795, 1783, 1779, 991176534581489662, 1779, 2261254624231096318, 2576700395283816134, 2873488858367655934, 3269735664367230974, 1649613068990742526, 1874828578009710590, 1, 2622078497749721086, 1504210598320414390, 1846616583502429478, 17, 2693160812575464814, 590902540423036926, 599831223229235198, 1666866811311017982, 1936977699231944702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_9_9_3_b6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.l suffix1192 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.l ([2215777804261318046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_9_9_3_b6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.r suffix1193 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.l T4_9.r.r T5_3.l.r ([0, 3598453498022219774, 3859961618014203526, 2991355172240011262, 3360720993258942350, 17, 3472282966760623230, 17, 2486415607146057726, 2963815162696474422, 3333382959484857726, 3679448622859259854, 3171253682873847806, 17, 17, 2810394336223342590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_9_9_3_b6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.l suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.l ([168516755422523390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_9_9_3_b6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.r suffix1210 = some suffix1236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.l T5_3.l.r ([0, 736717645539012606, 1779, 1704472723828494334, 1965796009747730430, 178956614083284990, 224243341588738046, 1326987773037129726, 7126032455110022, 1779, 637040361917468670, 1779, 21, 21, 43452783477784574, 34700687563964414, 1, 1227101012566597630, 2037335485282930686, 655793997814804478, 6449541110050774, 6581791533174670, 1050800799839129598, 1190456634638012414, 21, 565299852521639934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1236
  | decide +kernel

theorem ok_root_9_9_3_b6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.l suffix1236 = some suffix1236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1236
  | decide +kernel

theorem ok_root_9_9_3_b6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.r suffix1236 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.l T3_9.r.r T4_9.r.r T5_3.l.r ([1496481350590832638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_9_9_3_b6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.l suffix1237 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.l ([211676469833120706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_9_9_3_b6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.r suffix1238 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.l T5_3.l.r ([0, 4749417708210266, 1783, 1549246061236292106, 1795, 6309224596859322, 1783, 5038188539510030, 1791, 5426450466080042, 5506276745257350, 17, 941261108402475846, 21, 21, 5636563731396722, 5703032414967250, 743102510990818194, 1157803335543159122, 2053649863661881994, 5566711043853446, 5619998619118378, 580972025965448982, 815159768818404790, 17, 21, 4758281808005498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_9_9_3_b6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.l suffix1265 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_9_9_3_b6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.r suffix1266 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.l T4_9.r.r T5_3.l.r ([0, 2801246850683717978, 1567259406347378182, 2008612701562952774, 2999448418998041758, 17, 17, 1234565467507521490, 17, 2107692336688688510, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_9_9_3_b6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.l suffix1277 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.l ([6194445123951622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_9_9_3_b6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.r suffix1278 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.l T5_3.l.r ([0, 21, 21, 6554466437536918, 6713053407640418, 21, 21, 21, 5807597787754238, 5860734796058222, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_9_9_3_b6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.l suffix1290 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_9_9_3_b6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.r suffix1290 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_1.l.r.v).add T3_9.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_1.l.r T3_9.r.r T4_9.r.r T5_3.l.r ([662994878388501654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_9_9_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_1.l T3_9.r T4_9.r T5_3.l suffix968 = some suffix1291 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.l T2_1.l T3_9.r T4_9.r T5_3.l suffix969 = some suffix1291
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1086)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1056)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1030)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix997)
            · exact ok_root_9_9_3_b6_b0
            · exact ok_root_9_9_3_b6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1031)
            · exact ok_root_9_9_3_b6_b2
            · exact ok_root_9_9_3_b6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1084)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1057)
            · exact ok_root_9_9_3_b6_b4
            · exact ok_root_9_9_3_b6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1085)
            · exact ok_root_9_9_3_b6_b6
            · exact ok_root_9_9_3_b6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1144)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1120)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1087)
            · exact ok_root_9_9_3_b6_b8
            · exact ok_root_9_9_3_b6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1121)
            · exact ok_root_9_9_3_b6_b10
            · exact ok_root_9_9_3_b6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1146)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1145)
            · exact ok_root_9_9_3_b6_b12
            · exact ok_root_9_9_3_b6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1147)
            · exact ok_root_9_9_3_b6_b14
            · exact ok_root_9_9_3_b6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1237)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1209)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1192)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1159)
            · exact ok_root_9_9_3_b6_b16
            · exact ok_root_9_9_3_b6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1193)
            · exact ok_root_9_9_3_b6_b18
            · exact ok_root_9_9_3_b6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1236)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1210)
            · exact ok_root_9_9_3_b6_b20
            · exact ok_root_9_9_3_b6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1236)
            · exact ok_root_9_9_3_b6_b22
            · exact ok_root_9_9_3_b6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1277)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1265)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1238)
            · exact ok_root_9_9_3_b6_b24
            · exact ok_root_9_9_3_b6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1266)
            · exact ok_root_9_9_3_b6_b26
            · exact ok_root_9_9_3_b6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1290)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1278)
            · exact ok_root_9_9_3_b6_b28
            · exact ok_root_9_9_3_b6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1290)
            · exact ok_root_9_9_3_b6_b30
            · exact ok_root_9_9_3_b6_b31

theorem ok_root_9_9_3_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.r.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.r.l suffix1292 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.r.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.r.l ([0, 1503, 3529276477985501774, 3483518815536797410, 9, 1503, 2849948776452215866, 3029191033162987586, 9, 1503, 2759055587235459078, 3118727495189263206, 3452178945984672182, 1714738215191049062, 2129162151812657550, 2479769711949116810, 2822149205743629318, 1503, 1503, 1779, 3681361304295655346, 1503, 1503, 1779, 1779, 1503, 1503, 1787, 1787, 1503, 1503, 1779, 1799] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_9_9_3_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.r.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.r.r suffix1325 = some suffix1346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.l.v).add T5_3.r.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.l T5_3.r.r ([0, 9, 9, 9, 9, 2984244553570430982, 9, 2543555276359815174, 9, 3826075249467032510, 9, 3164687329976329618, 9, 3137042288542064646, 3326281425105952774, 3681511452057907910, 9, 2489407334975582214, 2903619942315438086, 3137102945468142706, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1346
  | decide +kernel

theorem ok_root_9_9_3_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.r.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.r.l suffix1346 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.r.l.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.r.l ([0, 9, 9, 9, 9, 9, 3442626028185040370, 9, 9, 9, 3037776397910095666, 9, 5, 9, 3635929148828633594, 9, 9, 9, 9, 9, 3554618365579630554, 3599988759416895122, 3590638211886577906, 9, 3073304229943179554, 3208614820961359802, 3280293968250927554, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_9_9_3_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.r.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.r.r suffix1374 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.l.v).add T4_9.r.r.v).add T5_3.r.r.v) T1_7.l.l T2_1.l.l T3_9.r.l T4_9.r.r T5_3.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_9_9_3_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.r.l.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.l T5_3.r.l suffix1375 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_1.l.l.v).add T3_9.r.r.v).add T4_9.r.l.v).add T5_3.r.l.v) T1_7.l.l T2_1.l.l T3_9.r.r T4_9.r.l T5_3.r.l ([0, 1634371306289887314, 2075777344068384418, 2489356323204889002, 9, 1318996144712939890, 1152187766960813498, 1535038097643795498, 1939768125541054258, 2264089218902914530, 702126296087394178, 1480739072245758082, 1779, 1779, 2416956007897283702, 9, 891215752864160730, 1053793939518659346, 1732949077437005086, 9, 1779, 1791, 1624384278697605498, 2101880673227765634, 8677515413174666, 225149596114876370, 1016920966829177530, 1435800158863358258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_01
