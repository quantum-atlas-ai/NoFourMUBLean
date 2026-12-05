import MUB6Joint.FirstArithmetic.Parts.Slab07_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_7.v).add T2_9.v).add v.v) T1_7 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 7436002061884058, 7866696735161106, 557565163950975858, 7787154393791274, 0, 179324127385320354, 545995481681845282, 0, 21, 7743449397602706, 21, 8055615753374386, 21, 21, 21, 0, 7932367636204050, 8204925795216234, 8055246793083482, 8371811228961594, 21, 7462147268085322, 7400686176929514, 8908967018438798, 2999405433238142022, 996724882208204178, 7129181055885782, 5756774399372446, 2648125349304777958, 2478206445233903746, 2073894305017107158, 1840330976691208198, 546400022802395006, 0, 1838260292603661974, 2360150084731968950, 2558651516709993426, 2939243830249001758, 0, 3326473262220711778, 3583964159114630290] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix42 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([295517565566384178, 466566321756469586, 7234328915457082, 7216977046180978, 1487388541337073430, 1478007510166299818, 754497909036351494, 1106059785115435014, 910892604062758826, 0, 13, 2684356474796251338, 2100599372542095486, 2128332405006352390, 0, 0, 2631095586851450150, 2873305277461376486, 3224823293095726366, 2504124087155404582, 2684153449433402638, 0, 2856047001647192506, 2758176774901732802, 2794979473958047750, 2624035381197922310, 0, 3125515729727942246, 2936355002565619014, 3314657267573517638, 0, 0, 2759752882258690054, 3637115108766783754, 0, 2984417613328516610] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix78 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3224585361285909734, 3028093462859090498, 3179549450769001742, 2937959820351163098, 0, 3863808041751879686, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix85 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3526324385896721258, 3449763699028970154, 3314655426899741258, 9, 3547492440375603206, 2984863956247269382] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix91 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3260611411226229210, 3643417898773567994, 3386712771905386842] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix94 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3923875531404482290, 4111791036659873578] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3181476484798637802, 4609308476490535238, 0, 3690913091104563206, 0, 21, 21, 21, 0, 4608502766793999890, 4608432346392970810, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix109 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2290045234221845114, 9, 0, 0, 2296844322035472402, 2694599233238996178, 3970145751870844934, 0, 4608836786996044834, 4608863149480174610, 4609091495929259210, 4609153145898058970, 21, 21, 4609505758165943206, 0, 21, 4591085574989334314, 4608757346970633786, 4608862650483976250, 4608704553148843642, 4608686823062546546, 4428920804484679418, 4500916825804326722, 4203723230535936242, 21, 4609470318584006586, 4609215370168231298, 9, 4609417208314062290, 4609707109169678354, 4609417337079072298, 4609505013820360786, 0, 0, 21, 0, 4608352872460462106, 4608335107863595562, 4608800932491053378, 4230533721916525194, 21, 4609549703440467994, 4609558013175433834, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix154 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 1541402091096280254, 9, 0, 2422942400501632958, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix161 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 2307586285669437438, 0, 3871433222562711446, 0, 2064725693319319550, 1694823834884517886, 5, 1, 1668981058142187518, 1123676145605734398, 5, 1078816105526915070, 2353395114562465790, 1956700373697703934, 1911901871901888510, 2056589174020182014, 1524918184029777918, 1993468410610257918, 1524935827772125182, 0, 1, 1, 1, 0, 1308842060130045950, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix189 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 0, 0, 3398354350030985946, 4608344973887503862, 2829811550250867618, 0, 5, 4609303747523304854, 5, 3443654425967598498, 3680547907888487870, 4608917079607885710, 2712841448285281374, 1683, 5, 4375310784134127558, 5, 3335559941938224678, 13, 3416790346380614950, 4320694924305022974, 2586652457455066462, 1980392213418352314, 3308599453010632582, 2912709528573189446, 2452632397331013630, 0, 13, 4015416470226693190, 0, 13, 13, 3435749542536227282, 13, 4583265846550875542, 13, 1683, 13, 4161321825772854606, 13, 4304105186819886638, 13, 3818943069723164342, 13, 13, 13, 13, 1683, 13, 3548612210656833286, 13, 13, 2859782083261111686, 13, 13, 0, 5, 5, 0, 5, 5, 5, 1935, 5, 8873268472453058, 5, 5, 1742555376089307802, 1317376398280629210, 531316139708390670, 8696882781079706, 1985302188653551030, 5, 135105698236963354, 5, 288226561302601438, 8916406574943010, 0, 2265306393341905194, 0, 2175234666906748802, 13, 1292529741648815618, 1683, 1941047245162456874, 810644834730542746, 1274515033332123146, 5, 17, 2283321731031517978, 2355378685120366890, 1337566213799479498, 17, 13, 13, 1184442981300422330, 1998608681965202486, 13, 684543671586096978, 13, 13, 2130198867135974330, 13, 1211465072163416410, 13, 1751895974829549794, 765608820907706578, 17, 1877997824831982482, 1968069211706018402, 1220472606123330138, 17, 1161924329624030034, 13, 603478843497335274, 13, 1598774145675856926, 13, 1035824652134886122, 17, 5, 1625796219937901622, 13, 161975740408373246, 1202157641994914762, 1445651895784287194, 0, 13, 1661524803567692330, 0, 1007898457827974090, 0, 81062313428171618, 558443036084578938, 1071853526353906702, 549435656365845234, 1008803054261586818, 0, 2245793868864343262, 0, 1174086417024913406, 1218946517333790718, 0, 1, 0, 385315175246639102] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_9.v).add T3_11.v).add v.v) T1_7 T2_9 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix337 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([0, 4144754220957220478] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

noncomputable def run_root_11_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_11.v).add T4_2.v).add v.v) T1_7 T2_9 T3_11 T4_2 v

theorem ok_root_11_2_0 : run_root_11_2 T5_0 suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_11_2_1 : run_root_11_2 T5_1 suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_11_2_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.l T4_2.l T5_2.l suffix341 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.l T4_2.l T5_2.l ([0, 4220495046397554686, 2234664301153492574, 0, 3644000617736707934, 4140191372513247230, 2433222966624919006, 1743, 3743580356877545470, 2126437893298773926, 1743, 4032773664436297718, 2767078418896920094, 3119220462949818366, 2758607372124995582, 3797926107644194814, 2216843313300905806, 1927, 1927, 2893943278209015806, 0, 3500087261839888382, 1973183564363734806, 1699, 3351231232952897454, 1973042826708012718, 1973605251690360830, 2524112607251455990, 2406746484085370734, 1931, 1748310500600336382, 2363490721908146174, 1768536544585887398, 0, 1992993667561091070, 762992823940722686] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_11_2_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.l T4_2.l T5_2.r suffix377 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.l T4_2.l T5_2.r ([0, 3880141586279468678, 13, 0, 4195578656105254462, 3565799776532982522, 1683, 2634240749426444682, 3681764378385919462, 3529617270754864098, 1743, 2463244700437535410, 3826398647618522582, 3700917119322549326, 3183285354410217022, 3129918354238934030, 3510874364186340758, 3434910536048028734, 2804521706223881702, 2814174443358989326, 3997402070664785662, 13, 1683, 13, 3636657433547779886, 3290811918309108738, 1927, 2273697692405308106, 3835414200584834742, 13, 3093335867215220622, 13, 3416930935363775702, 2687454066104864510, 2715200297867218142, 2129899163686488762, 2974602651664985358, 0, 3397703848543096230, 3308545674713058274, 1699, 1963565121862801262, 3253307563447741806, 9, 2146073120617262518, 2273157904371661706, 3307983974594055518, 9, 2587979866160532902, 2633626314726599686, 2488593103160544622, 9, 3334521117227871934, 3254493202055543982, 1931, 2093580094902115390, 1866682457175994150, 2066000649454574726, 3227472343025020086, 2452836383729888918, 2525592326565907646, 2362395341822750270, 2444136575285202086, 1652562046660025306, 2265078804598312438, 2256299535089675342, 1859122189452864742, 1958543750278523906, 0, 1, 2192245871635582110, 13, 13, 1777817948252974862, 13, 2841186515136802814, 13, 13, 13, 13, 13, 0, 1534048136827396094, 1922179426808183810, 1524382024963661822, 1768881211419008422, 2372583824588393870, 2300073824465300822, 1382231256455462030, 1841968240639586142, 13, 1643599008258501910] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_11_2_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.l T4_2.r T5_2.l suffix469 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.l T4_2.r T5_2.l ([0, 178098325180915150, 0, 997384150178602046, 1743, 7366065496037826, 8275425697785994, 564713568310975790, 1743, 21, 7884222569769234, 5, 1642897619841719886, 5, 8970762950179818, 1371279864060976734, 1070773920677969918, 7410646312361174, 8346416137976810, 528912886181928350, 1935, 7286514137266730, 8134318892837154, 6073657806143150, 1743, 21, 7760768105523594, 1578603115605663190, 1291739573419819006, 5, 8723974305963070, 935458695751041022, 21, 8152511425948702, 8336740038904338, 6706408965098694, 0, 600487278314069262, 1743, 21, 7576565237746058, 744373767728426230, 6583640613662254, 21, 21, 1150339848385945294, 881161250439667710, 21, 7933179928464390, 1163613152597507710, 844701702351327230, 21, 7612319883799630, 131884218867179078, 1743, 21, 21, 6424770126032414, 21, 21, 745859292666621950, 21, 7761316996926510, 709399813297696766, 21, 21, 783624540860546758, 45034202765089838, 8742019733475078, 8398664038558602, 0, 8063125305068990, 8089986249042338, 7417299218566526, 21, 1098031429029781502, 8591560573688950, 8055367981771846, 21, 8248401210518186, 0, 6925215932198286, 21, 21, 21, 21, 21, 21, 297235077145632654, 8811436634836046, 8363144151592566, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_11_2_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.l T4_2.r T5_2.r suffix561 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.l T4_2.r T5_2.r ([0, 0, 1683, 1625795477128333258, 297234760468670266, 945752466516502146, 1743, 1743, 1743, 612486304343320322, 1743, 2076155731238922714, 882702943224621434, 1328558610399332410, 1743, 1796932803072764570, 396314509584345674, 1026817658460694730, 1683, 1481679919811307626, 126097596780726258, 837665783477471002, 1743, 1134902954352064802, 8608620118255762, 477378027860215698, 1634803234094206198, 1950054581033904730, 720572995996453394, 1229479139516721330, 1089868060847533726, 1643810037927856938, 189148574680804082, 900716589830654274, 1202457257907595682, 9004478269458826, 612486261200496826, 0, 1743, 1743, 8380548429301906, 279220163628197762, 1699, 666529498215717458, 8064180928645402, 8942887944443922, 1134438877358747158, 1535724286200327050, 8890961461431074, 720573132630935906, 1174391092643089870, 1490257727919369170, 8486658804640650, 432343031009159706, 1743, 756600791417403906, 8221961174444306, 108083090134538266, 7760345417370894, 333262657806990138, 21, 8740363224414370, 729211229832277910, 1337565529076706342, 8661945450367850, 558443262686972386, 818597659700088582, 1229136549685120174, 8266473258888122, 216169974143494826, 0, 1499694712745179122, 1760903250715227978, 882702036837218010, 1247493305956292218, 1355579687513364610, 5, 693551024068376378, 1134903452526515906, 1841968532924852650, 2022112200418777250, 1184443374584547410, 1481680606435751850, 1715867940516076122, 9, 1008803182126491858, 1364587170529105922, 1355579224139208826, 13, 774615413936093018, 1166428323752244970, 1175435376127047954, 5, 549435595566757818, 5, 1724874650681424410, 13, 1080860351319181498, 1400615615658555402, 1571752451918527186, 1832960938567088498, 873694957182974266, 1265507789828184162, 8450787988990378, 54040310789843290, 1229479873078742078, 1508702427214523130, 567450986195143394, 945752796431600138, 576458390337916166, 1044832090277383074, 8925845144111954, 441350015758641810, 0, 675535561136139026, 13, 18010840718919850, 13, 8871252486753374, 1044716372245084586, 8511588275964186, 378298561247393834, 1436644361061076342, 13, 594471850057058970, 13, 837665953677422390, 1490687298569522074, 18011419607985026, 792629923996666298, 13, 8976961127500098, 13, 8800566066158734, 13, 8493738417170834, 13, 13, 513406730422577922, 13, 13, 8924733511142338, 13, 999794896895085210, 8889785530034778, 504399591012739506, 0, 8177164020137118, 558442021442419370, 8133751220128122, 8968447773112498, 7628009233317142, 135015935583976418, 21, 8599419720300834, 494961995823837182, 1152917557992234158, 8512111406017442, 423334994818976354, 467325307018842110, 909538846255046062, 21, 27018489280625458, 8159241314679982, 612256458665958098, 21, 8889076844648754, 98854982727498766, 21, 21, 990787636609342710, 21, 315248328993368778, 567449477208096390, 21, 8889514117421930, 441348997898263378, 8380144476039746, 8960059273808426, 963767001432362182, 1310543691645373298, 414328246820047714, 819651744981396114, 279220325632617870, 855680541132573702, 8802382240861058, 333263349979122434] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_11_2_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.r T4_2.l T5_2.l suffix748 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.r T4_2.l T5_2.l ([0, 879885533049548534] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_11_2_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.r T4_2.l T5_2.r suffix750 = some suffix755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.r T4_2.l T5_2.r ([0, 1308931278198905998, 1579801765907577706, 9, 673914316171959990] ++ tail) = some tail from by
      intro tail
      rfl) suffix755
  | decide +kernel

theorem ok_root_11_2_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.r T4_2.r T5_2.l suffix755 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.l T3_11.r T4_2.r T5_2.l ([0, 7330333547072474, 21, 21, 8144147200445934, 21, 7162752899140622, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_11_2_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.r T4_2.r T5_2.r suffix764 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.l T3_11.r T4_2.r T5_2.r ([0, 0, 70521490401848790, 738103805001358098, 7778599736781218, 8652943040616618, 700322012784856446, 5, 21, 8380598833117506, 1318035947440426382, 1579855109400693722, 8161529520401422, 153120180060113658, 9, 7858429005974726, 224852670508051354, 7180378392624638, 251776162647243846, 21, 8424038673389858, 21, 5, 1016206656857796246, 1345676475762584726, 21, 8863997024529266, 21, 8556519963565078, 108083565152443202, 8108083748981186, 8617775823030674, 7761134961851314, 368633306401962762, 21, 8319120721394090, 413880692375088326, 801409518409706466, 8495180003355418, 8978475158121234, 9, 8222827277355794, 8662245037763354, 7975686634560490, 8854453641305066, 21, 8538362037111338, 21, 8222106213997098, 8653096581131662, 414328236633300150, 8389360838282042, 8872656013962058, 21, 8547629859277626] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_11_2_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.l T4_2.l T5_2.l suffix819 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.l T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_11_2_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.l T4_2.l T5_2.r suffix819 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.l T4_2.l T5_2.r ([1841802355874295022] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_11_2_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.l T4_2.r T5_2.l suffix820 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.l T4_2.r T5_2.l ([765609961912761654] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_11_2_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.l T4_2.r T5_2.r suffix821 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.l T4_2.r T5_2.r ([0, 1787926638677224726, 1868990822127234054, 1143911987123743738, 17, 1337382301207194926, 1490609666128972894, 567451543655828582, 873695794289535906, 1364588462440270990, 1508703032594238766, 1652817692398152734, 945753260127857686, 1175436359995673442, 981782253604253118, 1256501289792343190, 387307232378596478, 729580331554024386, 1184444194154638446] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_11_2_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.r T4_2.l T5_2.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_11_2_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.r T4_2.l T5_2.r suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.r T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_11_2_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.r T4_2.r T5_2.l suffix840 = some suffix841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.l T2_9.r T3_11.r T4_2.r T5_2.l ([8741787705486534] ++ tail) = some tail from by
      intro tail
      rfl) suffix841
  | decide +kernel

theorem ok_root_11_2_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.r T4_2.r T5_2.r suffix841 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.l T2_9.r T3_11.r T4_2.r T5_2.r ([99050664636329214] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_11_2_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.l T4_2.l T5_2.l suffix842 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.l T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_11_2_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.l T4_2.l T5_2.r suffix842 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.l T4_2.l T5_2.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_11_2_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.l T4_2.r T5_2.l suffix844 = some suffix846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.l T4_2.r T5_2.l ([0, 8036427503840606] ++ tail) = some tail from by
      intro tail
      rfl) suffix846
  | decide +kernel

theorem ok_root_11_2_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.l T4_2.r T5_2.r suffix846 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.l T4_2.r T5_2.r ([0, 135103640001858806, 13, 8836738447796970, 13, 8388102824381558, 324255064182258666, 21, 8924655950678698, 765608171403382046, 13, 315248754487798706, 13, 738586633219976262, 8722968463444906, 279219922648345426] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_11_2_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.r T4_2.l T5_2.l suffix862 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_11_2_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.r T4_2.l T5_2.r suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.r T4_2.l T5_2.r ([314281122336775838] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_11_2_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.r T4_2.r T5_2.l suffix863 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.l T3_11.r T4_2.r T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_11_2_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.r T4_2.r T5_2.r suffix864 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.l T3_11.r T4_2.r T5_2.r ([0, 7896187091942430, 8731020911705150, 21, 21, 261205497400712438, 21, 8819664896240498] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_11_2_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.l T4_2.l T5_2.l suffix872 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.l T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_11_2_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.l T4_2.l T5_2.r suffix872 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.l T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_11_2_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.l T4_2.r T5_2.l suffix872 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_11_2_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.l T4_2.r T5_2.r suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.l T4_2.r T5_2.r ([783623252493814798] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_11_2_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.r T4_2.l T5_2.l suffix873 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_11_2_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.r T4_2.l T5_2.r suffix873 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.r T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_11_2_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.r T4_2.r T5_2.l suffix873 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_7.r T2_9.r T3_11.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_11_2_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.r T4_2.r T5_2.r suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_7.r T2_9.r T3_11.r T4_2.r T5_2.r ([72055120546466918] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_11_2_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_9.v).add T3_11.v).add T4_2.v).add T5_2.v) T1_7 T2_9 T3_11 T4_2 T5_2 suffix340 = some suffix874 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_7 T2_9 T3_11 T4_2 T5_2 suffix341 = some suffix874
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix819)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix748)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix377)
            · exact ok_root_11_2_2_b0
            · exact ok_root_11_2_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix561)
            · exact ok_root_11_2_2_b2
            · exact ok_root_11_2_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix755)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
            · exact ok_root_11_2_2_b4
            · exact ok_root_11_2_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix764)
            · exact ok_root_11_2_2_b6
            · exact ok_root_11_2_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix840)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix820)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix819)
            · exact ok_root_11_2_2_b8
            · exact ok_root_11_2_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix821)
            · exact ok_root_11_2_2_b10
            · exact ok_root_11_2_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix840)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix840)
            · exact ok_root_11_2_2_b12
            · exact ok_root_11_2_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix841)
            · exact ok_root_11_2_2_b14
            · exact ok_root_11_2_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix872)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix862)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix844)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
            · exact ok_root_11_2_2_b16
            · exact ok_root_11_2_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix846)
            · exact ok_root_11_2_2_b18
            · exact ok_root_11_2_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix863)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix862)
            · exact ok_root_11_2_2_b20
            · exact ok_root_11_2_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix864)
            · exact ok_root_11_2_2_b22
            · exact ok_root_11_2_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix872)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix872)
            · exact ok_root_11_2_2_b24
            · exact ok_root_11_2_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix872)
            · exact ok_root_11_2_2_b26
            · exact ok_root_11_2_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
            · exact ok_root_11_2_2_b28
            · exact ok_root_11_2_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
            · exact ok_root_11_2_2_b30
            · exact ok_root_11_2_2_b31

theorem ok_root_11_2_3 : run_root_11_2 T5_3 suffix874 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_3 ([0, 1796615198991301546, 2517507833553499262, 1381854333916961794, 0, 5, 225177018905631026, 9, 477378743647545970, 117090387452181002, 909723753438649266, 378299320101726946, 1089867558756428910, 423326811518012694, 774614975538645922, 8995131150801990, 1053838650299067362, 477378563040701526] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_4 : run_root_11_2 T5_4 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_5 : run_root_11_2 T5_5 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_6 : run_root_11_2 T5_6 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_7 : run_root_11_2 T5_7 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_8 : run_root_11_2 T5_8 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_9 : run_root_11_2 T5_9 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_10 : run_root_11_2 T5_10 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2_11 : run_root_11_2 T5_11 suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix339 = some suffix892 := by
  have h12 : allH [] run_root_11_2 suffix892 = some suffix892 := rfl
  have h11 := prepend (f := run_root_11_2) ok_root_11_2_11 h12
  have h10 := prepend (f := run_root_11_2) ok_root_11_2_10 h11
  have h9 := prepend (f := run_root_11_2) ok_root_11_2_9 h10
  have h8 := prepend (f := run_root_11_2) ok_root_11_2_8 h9
  have h7 := prepend (f := run_root_11_2) ok_root_11_2_7 h8
  have h6 := prepend (f := run_root_11_2) ok_root_11_2_6 h7
  have h5 := prepend (f := run_root_11_2) ok_root_11_2_5 h6
  have h4 := prepend (f := run_root_11_2) ok_root_11_2_4 h5
  have h3 := prepend (f := run_root_11_2) ok_root_11_2_3 h4
  have h2 := prepend (f := run_root_11_2) ok_root_11_2_2 h3
  have h1 := prepend (f := run_root_11_2) ok_root_11_2_1 h2
  have h0 := prepend (f := run_root_11_2) ok_root_11_2_0 h1
  exact h0

theorem ok_root_11_3 : run_root_11 T4_3 suffix892 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([6178648563187070, 0, 7497384528189746, 0, 8670579156797594, 21, 8661671042779274, 63048043089160682, 21, 8934340984015282, 21, 21, 21, 8995768033561202, 17, 21, 8907729433799218, 21, 0, 21, 21, 21, 21, 21, 8556452438968770, 21, 21, 21, 21, 21, 21, 21, 21, 8846801085312046, 126098068018768966, 21, 8389352256711498, 21, 21, 8670183625755314, 21, 225177148227373994, 8538731303152394, 21, 0, 90068614147443370, 8336301047483002, 432342168328580158, 8626408493116418, 198154936451214098, 8494424588561090, 540428568017324994, 8837342989831114, 8371442687699666] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix946 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([8262378794620250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix337 = some suffix948 := by
  have h12 : allH [] run_root_11 suffix948 = some suffix948 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_7.v).add T2_9.v) T1_7 T2_9 L3 L4 L5 suffix0 = some suffix948 := by
  have h12 : allH [] run_root suffix948 = some suffix948 := rfl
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


end MUB6Joint.Seed0Native.Slab07_09
