import MUB6Joint.FirstArithmetic.Parts.Slab04_06.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_2_5_b22_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.r suffix1542 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_6.l.r T3_7.r.r T4_2.r.r T5_5.l.r ([0, 1143, 1143, 1139, 1143, 1767526513258299430, 1325689964630581982, 408714164535435670, 6644966693758810, 1143, 1143, 1139, 1143, 2984500495899926534, 2515722184515092542, 1147, 1143, 1143, 2224786049470259902, 1143, 1143, 2316120001790935046, 1775024581777522694, 1147, 437973899824112810, 1143, 1143, 1143, 1143, 1, 2785048674901286918, 1147, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_7_2_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.l T3_7.r T4_2.r T5_5.l suffix924 = some suffix1575 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.r T2_6.l T3_7.r T4_2.r T5_5.l suffix925 = some suffix1575
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1257)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1076)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1043)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix978)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix958)
            · exact ok_root_7_2_5_b22_b0
            · exact ok_root_7_2_5_b22_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1011)
            · exact ok_root_7_2_5_b22_b2
            · exact ok_root_7_2_5_b22_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1045)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1044)
            · exact ok_root_7_2_5_b22_b4
            · exact ok_root_7_2_5_b22_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1075)
            · exact ok_root_7_2_5_b22_b6
            · exact ok_root_7_2_5_b22_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1133)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1107)
            · exact ok_root_7_2_5_b22_b8
            · exact ok_root_7_2_5_b22_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1166)
            · exact ok_root_7_2_5_b22_b10
            · exact ok_root_7_2_5_b22_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1201)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1200)
            · exact ok_root_7_2_5_b22_b12
            · exact ok_root_7_2_5_b22_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1230)
            · exact ok_root_7_2_5_b22_b14
            · exact ok_root_7_2_5_b22_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1372)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1316)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1259)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1258)
            · exact ok_root_7_2_5_b22_b16
            · exact ok_root_7_2_5_b22_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1285)
            · exact ok_root_7_2_5_b22_b18
            · exact ok_root_7_2_5_b22_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1318)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1317)
            · exact ok_root_7_2_5_b22_b20
            · exact ok_root_7_2_5_b22_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1341)
            · exact ok_root_7_2_5_b22_b22
            · exact ok_root_7_2_5_b22_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1491)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1395)
            · exact ok_root_7_2_5_b22_b24
            · exact ok_root_7_2_5_b22_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1458)
            · exact ok_root_7_2_5_b22_b26
            · exact ok_root_7_2_5_b22_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1509)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1508)
            · exact ok_root_7_2_5_b22_b28
            · exact ok_root_7_2_5_b22_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1542)
            · exact ok_root_7_2_5_b22_b30
            · exact ok_root_7_2_5_b22_b31

theorem ok_root_7_2_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_2.r T5_5.r suffix1575 = some suffix1711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.l.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.l T3_7.r T4_2.r T5_5.r ([0, 2558150140322216362, 1666929694987000902, 537331331970447570, 3279508931990509706, 0, 1803229424552778706, 1317148141723589886, 916046566416981398, 5, 2398293826960628402, 13, 1858081370593565702, 1497547359083568286, 2173439404121528802, 5, 1308695319206173674, 1792898843441036250, 1387363770900765658, 933335253408292422, 266222473618399070, 1496395741642725930, 591620448299523342, 23718664175975870, 1135, 2198794555112249970, 1135, 1226443328711564710, 2379963284708325514, 1920209094925891858, 1143, 961320434890972214, 1658160289746918686, 2559834591406666874, 0, 5, 13, 42647813116402702, 13, 7023412799699490, 2056170304442906402, 1133301499321915978, 619513227897813762, 629382443966748938, 871019915724634386, 2576066931465021338, 1792440476525554162, 1369102171313736298, 1873515036733891334, 536402992490735178, 3386715241837094258, 2720182410860922626, 0, 2152728454902679906, 1837476541133236618, 1139418346158189782, 932252922087386214, 1729390768794552346, 1405131535477794978, 374062136463055934, 67562481262947406, 1135, 2522024053294401626, 1135, 1151, 1143, 2180190818849490626, 1143, 1143, 2404929325349914586, 1729389081074616866, 1522223764411288098, 2170742514261649034, 1891519466188523306, 1252007916020689226, 1058353372419352962, 1143, 2693159924466788066, 1143, 1151, 1143, 2513016424829125922, 1143, 1143, 0, 17, 788137802672507910, 22526433315728378, 2062656848529287362, 1040339673518902294, 842181264195382194, 1702562968003848074, 383166607457930082, 112713135472167794, 17, 914238321706994082, 17, 1675346331837041042, 17, 2125706917088658970, 1197965248320358594, 1013317740907604234, 2775105774548959254, 2171271580551168638, 0, 1306650821539694138, 13, 5550016623061562, 5382839165356642, 987568148919952514, 6257947056752698, 6002817359292618, 1143, 1856692507599488338, 1143, 492427276534626594, 1983760867046056574, 502595559724389930, 249839826890901346, 1810455029638374514, 1513217505712768410, 644242315554416586, 355792307651750002, 1188959002976899318, 950268128102622006, 77290487700571610, 5083471591007978, 1143, 2206772371890381382, 1143, 1143, 2370199081095774214, 1838154742009544790, 1143, 104462400344343502, 617758408000767410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1711
  | decide +kernel

theorem ok_root_7_2_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_2.l T5_5.l suffix1711 = some suffix1712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_2.l T5_5.l ([4608315775840671994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1712
  | decide +kernel

theorem ok_root_7_2_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_2.l T5_5.r suffix1712 = some suffix1713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_2.l T5_5.r ([3405859132444896090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1713
  | decide +kernel

theorem ok_root_7_2_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_2.r T5_5.l suffix1713 = some suffix1789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.l T4_2.r T5_5.l ([0, 4608328642925034734, 4609224479456058934, 4518598959396478974, 4609287417990633722, 4608839366369163842, 4610354489865222266, 0, 4520086400682433170, 4267550977978014546, 3646572259029556318, 3371580380791446798, 5, 3655387039186033146, 5, 2948470972241419162, 9, 9, 5, 3899059796229741418, 9, 9, 5, 5, 4609392352024512770, 4608944214943861194, 4609840068113734886, 4609295285527756582, 4609903057860950002, 4609525418331420858, 4096993459519363938, 1135, 4609797117594658850, 4610473377593027090, 4466085939903720146, 4610430530915305154, 4493108602819741498, 4611058875947899210, 4259426733688248818, 3988194274726939862, 4123768825844825002, 4607961849409424894, 4608192132687726410, 0, 4438200681926519250, 21, 4547087517531834418, 4609874347150526658, 21, 4149750403936429922, 0, 21, 4608138591458363426, 4608853871444421338, 4608102209092201526, 4609101823773353546, 1135, 1135, 1135, 21, 4609426209143892330, 4609541868183709122, 4610253170862270378, 4609972095023925314, 4607451835416180442, 4085934749043894522, 4310239519199009234, 4608406262997943562, 4607821717923956010, 4410405028438566834, 4607618003883939938, 4608704217269712930, 21, 21, 4609126876293596858, 4609901395324242354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1789
  | decide +kernel

theorem ok_root_7_2_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_2.r T5_5.r suffix1789 = some suffix1984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.l.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.l T4_2.r T5_5.r ([0, 4328547403320020502, 3841666393067703958, 3869663408279302142, 3288268477270913022, 4554097572214045698, 3859998138120260806, 0, 3951877229734009902, 3545999582041218334, 3028972935575510502, 2605212757712183006, 3371370309495036570, 3010713247172008778, 2650996194439863350, 2290418249684229342, 9, 9, 9, 9, 9, 9, 9, 9, 4608245552445975290, 4391018016617311342, 3906022007632199678, 3081243727248474110, 4608884166585661922, 3761596400803510914, 1135, 1151, 9, 9, 4123416999304162178, 3816697690886335606, 4258605106445092802, 9, 3898782976997776050, 1151, 0, 2928478848444317014, 2064244687710986238, 1, 2550897759653821394, 1839706761288752542, 1289828163236404854, 9, 9, 9, 9, 9, 9, 9, 3260614390790450114, 2603088725531134786, 2342073263344070654, 1765419092029091542, 2946022656460085946, 2333154875716872914, 1847355453932167094, 1252466887343357678, 9, 9, 3473738582296202758, 2873709424840970238, 9, 9, 3109677856998300990, 2352308366875442726, 9, 9, 9, 9, 9, 9, 9, 9, 4246901493302676402, 4246900677250338638, 3377706627882028614, 4607260476431124610, 3670441561438906730, 0, 4607321035827005642, 3796541565609396530, 4246900119596961174, 3215576629915184310, 1135, 3976686302155327474, 1135, 1151, 4608732541693232978, 4608112820778362826, 4608916400577677906, 4608076820135996346, 4609155235068413450, 4608566394943186514, 1151, 1151, 4129806933390710626, 17, 3733489337672882722, 3134511295969114658, 4382008916174820754, 3634411790566106762, 1151, 1151, 21, 4607426124936910450, 4608093206515038386, 4571158781248764290, 4608459734497924282, 4607796033193514186, 1151, 1151, 0, 17, 2585073111882066966, 17, 3134513232469993594, 2585074069710022850, 1151, 1810454779510393778, 4535132143846582362, 3571361970427545770, 4030728307001347254, 3008411621986610154, 4607577551695980194, 3670441947986118506, 1151, 2819261386581044210, 17, 2549044152057481610, 17, 17, 3625403688882215338, 17, 4237894371689985346, 3463275425272280642, 1151, 2918339475433158882, 3969335305259420854, 3518536173526568182, 4149577121119348666, 3743796144366094490, 0, 9, 4438659326724851858, 9, 9, 9, 4294922851684845482, 4060410567807125546, 9, 9, 9, 9, 21, 4608713811216070658, 4608917328240931994, 4609575965812618826, 4609136491672860314, 9, 0, 9, 9, 9, 9, 9, 9, 9, 3618047086851123578, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4598181980360480306, 4608006030561736850, 4255960472248908074, 4608372322644300946, 4607541538597729386, 4608450782805120770, 4517257829538592658, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1984
  | decide +kernel

theorem ok_root_7_2_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.r T4_2.l T5_5.l suffix1984 = some suffix1985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.r T4_2.l T5_5.l ([3816777747134799878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1985
  | decide +kernel

theorem ok_root_7_2_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.r T4_2.l T5_5.r suffix1985 = some suffix1986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.l.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.r T4_2.l T5_5.r ([3996298152183324774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1986
  | decide +kernel

theorem ok_root_7_2_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.r T4_2.r T5_5.l suffix1986 = some suffix2182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.l.v) T1_4.r T2_6.r T3_7.r T4_2.r T5_5.l ([0, 4402685300782929218, 4474409299807835666, 0, 5, 5, 5, 5, 5, 5, 5, 5, 4610672733272200730, 5, 5, 5, 4530180158321071210, 5, 5, 4610953958730339666, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 9, 5, 5, 4610519368294553226, 4339934517318915914, 1135, 1135, 4205622360310551850, 3835984598530004458, 3111264578068027538, 2759720310914685250, 4610875171564967330, 4340378045355193914, 4422427245151311930, 4016743094140680442, 4440108190990390394, 4160612640152450338, 3900115662684591914, 3602667393278547938, 4151201140329091078, 3988795086220873902, 3291215101645821122, 0, 5, 5, 5, 5, 3908851321389716342, 3512209519696417866, 2814370342330439522, 2453827641958995994, 3485785755635495414, 3093656280959906526, 2499496845168989690, 2112046977804932794, 4233268351335920438, 3944791985227314150, 5, 3247094382494521034, 2877799281988023770, 4250595877200394538, 3945152204410860714, 4609419136795517366, 4608839281406468606, 0, 21, 4609893497956779130, 4610740831116175010, 4610560966249101090, 4610566381951672966, 4610404100705968766, 4611497750222828666, 4611471915717416122, 4610943758795982322, 4610751399877755542, 4611542343908140090, 4609206733232472902, 4483456580970841466, 4609892819923272038, 4609629332143817014, 4502341792706069278, 4610208590566023862, 4610226113319797930, 21, 4610705912571921102, 0, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 4610201626783532082, 4609973323292238938, 4610821021196731978, 1135, 4610628640887595678, 4610466359599981206, 4611525249569059954, 1135, 4608811304099668790, 1135, 1135, 1135, 4609269138905923814, 1143, 1147, 1135, 21, 4609286610174550806, 4609988987957339338, 1135, 4609963935140381022, 4609691642652827950, 4610534800831611582, 1135, 1, 3528767045340446726, 0, 1, 4538905487924805638, 3972172012546003734, 3828057382597571382, 1, 1, 1, 3202057429589180998, 1, 4125294845735535406, 1, 1, 1, 4503041425589608454, 4304628547858907142, 1, 1, 1, 1, 4611295662953373790, 1, 0, 4403578185020809222, 4178077850539270150, 1147, 1143, 1, 3426192062705786886, 2904820455335359062, 1742892413511266566, 4611121625647472782, 4602009392690618446, 4026216134684373846, 3891108729668252550, 1, 1, 3503798870168691350, 3301137384951780030, 4114330980450738182, 1143, 1147, 1143, 1, 1, 1147, 1147, 1, 4312823855374049286, 4593184983881007110, 1155, 1, 1, 1, 3629257390578335750, 4609964613124235790, 4611022717789561930, 4610733145872835874, 4035011309578584070, 3971873631719456774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2182
  | decide +kernel

theorem ok_root_7_2_5_b31_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.l suffix2183 = some suffix2184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.l ([4077565256200025978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2184
  | decide +kernel

theorem ok_root_7_2_5_b31_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.r suffix2184 = some suffix2185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.r ([3334005124821559466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2185
  | decide +kernel

theorem ok_root_7_2_5_b31_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.l suffix2185 = some suffix2217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.l ([0, 3020388666095704482, 2686841085149321778, 2408030629112322874, 2074535798929103810, 2777458263589918938, 5, 1885622186476051210, 9, 9, 9, 9, 9, 9, 5, 9, 3907096913165424674, 3163457677557127386, 1135, 1151, 3362671592030172866, 2758670272931747738, 2354093253013281274, 1867353036284762810, 4096906945029281474, 9, 3638115716676336074, 3245977639114005194, 3899166728030590378, 9, 3228587531524118690, 2786900903196629354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2217
  | decide +kernel

theorem ok_root_7_2_5_b31_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.r suffix2217 = some suffix2234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.r ([0, 1677955398256041046, 13, 9, 9, 9, 2559526727261591882, 1551081050854169878, 1086752892868050158, 1317483208522152818, 9, 9, 2651006041889709002, 1974815239170309106, 9, 2246086713279519282, 1714107838315690634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2234
  | decide +kernel

theorem ok_root_7_2_5_b31_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.l suffix2234 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.l ([3335245374486893358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_7_2_5_b31_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.r suffix2235 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_7_2_5_b31_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.l suffix2235 = some suffix2249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.l ([0, 5, 2939685070929450378, 2039215344979024090, 1543507485652949402, 2597688576263664714, 1652381100980311954, 1219587090904430690, 3674365270719689842, 9, 2886578074697078666, 2444926579218847826, 2562547754647828074, 2121045887147857698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2249
  | decide +kernel

theorem ok_root_7_2_5_b31_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.r suffix2249 = some suffix2250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.r ([1786051083245484146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2250
  | decide +kernel

theorem ok_root_7_2_5_b31_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.l suffix2250 = some suffix2251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2251
  | decide +kernel

theorem ok_root_7_2_5_b31_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.r suffix2251 = some suffix2252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2252
  | decide +kernel

theorem ok_root_7_2_5_b31_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.l suffix2252 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.l ([3484337754128550410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_7_2_5_b31_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.r suffix2253 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_7_2_5_b31_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.l suffix2254 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_7_2_5_b31_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.r suffix2254 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_7_2_5_b31_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.l suffix2254 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.l ([3291470877606794930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_7_2_5_b31_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.r suffix2255 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.l T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_7_2_5_b31_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.l suffix2256 = some suffix2257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.l ([4607912242210415166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2257
  | decide +kernel

theorem ok_root_7_2_5_b31_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.r suffix2257 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.l T5_5.r.r ([3697640008793466002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_7_2_5_b31_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.l suffix2258 = some suffix2291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.l ([0, 1135, 3968040704610493914, 1135, 1151, 1143, 1159, 1135, 1151, 4609639544019272818, 4609103622127314042, 1135, 1151, 4583172645383045758, 4348519890304901806, 1135, 1151, 4607356615898714846, 3733491540672021626, 1135, 1151, 4454833002734518278, 3886614816977019086, 1135, 1151, 4608856005251244798, 4608218786698384062, 1135, 1151, 4609305086888935638, 4608698770592210990, 1135, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix2291
  | decide +kernel

theorem ok_root_7_2_5_b31_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.r suffix2291 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.l T4_2.r.r T5_5.r.r ([0, 3035487719101613834, 2368902000610871234, 1151, 1206973331569937330, 2604100929038443970, 1151, 942158318167968290, 4338083540833846458, 3396347434486515178, 1151, 1151, 3636353230165386206, 2955808309797209338, 1151, 1159, 3062455351089333682, 17, 1151, 1882512120447854826, 2981391240713257822, 2422944818493351130, 1151, 1405131200089565146, 4589175919716184646, 3535333633389835338, 1151, 1151, 4310657022915817478, 3562444059516670286, 1151, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_7_2_5_b31_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.l suffix2323 = some suffix2324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.l ([3352696205114318854] ++ tail) = some tail from by
      intro tail
      rfl) suffix2324
  | decide +kernel

theorem ok_root_7_2_5_b31_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.r suffix2324 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.l T5_5.r.r ([2991775534509875270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_7_2_5_b31_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.l suffix2325 = some suffix2358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.l ([0, 1143, 2830358431382578022, 1143, 1163, 3029528365315358822, 2479543853403177542, 1778288531295908822, 1291121317702014354, 4304438046785667270, 3880655917386465646, 1155, 1163, 1, 3417110611435724958, 2994893250039214806, 2445058769706374070, 3663118788928806918, 3288682904643387398, 1143, 1143, 3145741402070581254, 2803019693687414790, 1143, 1143, 4159385229567959046, 3933783486781521926, 1155, 1155, 1, 1, 1155, 1155] ++ tail) = some tail from by
      intro tail
      rfl) suffix2358
  | decide +kernel

theorem ok_root_7_2_5_b31_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.r suffix2358 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.l T3_7.r.r T4_2.r.r T5_5.r.r ([0, 1159, 13, 907752399783036602, 3191024632863449870, 1159, 1650731988385187674, 1876879539541443898, 2702643559603650838, 13, 1163, 815459394784806434, 2352114854538207278, 987832031186920270, 627135042973762778, 3608979454273699846, 3090489688476868798, 1159, 1159, 3154652367835136006, 1163, 1632312969958572806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_7_2_5_b31_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.l suffix2380 = some suffix2381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.l ([4258174192377717630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2381
  | decide +kernel

theorem ok_root_7_2_5_b31_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.r suffix2381 = some suffix2382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.l T5_5.r.r ([3753243616423478506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2382
  | decide +kernel

theorem ok_root_7_2_5_b31_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.l suffix2382 = some suffix2412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.l ([0, 9, 9, 4142187947713365682, 3889687662195140410, 9, 9, 3962409421385442730, 3691929921729807922, 9, 9, 9, 9, 9, 9, 4609629880503239470, 4609278380270813974, 4610025017368626378, 1151, 4609990898173428126, 4609674633835905366, 4610544484879917814, 4339941960147559278, 9, 4421252124921996554, 9, 21, 9, 4313443197342098438, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2412
  | decide +kernel

theorem ok_root_7_2_5_b31_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.r suffix2412 = some suffix2445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.l T4_2.r.r T5_5.r.r ([0, 9, 9, 1151, 1159, 9, 9, 1159, 1159, 9, 9, 9, 9, 9, 9, 9, 9, 4608768619150635742, 4607964347912000086, 1151, 1159, 4609208934743261382, 4518416332650287110, 1159, 1159, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2445
  | decide +kernel

theorem ok_root_7_2_5_b31_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.l suffix2445 = some suffix2446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.l ([3763306244382212102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2446
  | decide +kernel

theorem ok_root_7_2_5_b31_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.r suffix2446 = some suffix2447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.l T5_5.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2447
  | decide +kernel

theorem ok_root_7_2_5_b31_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.l suffix2447 = some suffix2470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.l ([0, 9, 9, 3755587264111182986, 3467137342116193554, 9, 3530724251329045334, 3228798714824008670, 9, 9, 4538285508574789638, 4402887626607575046, 4376810818409578838, 4061207481809134038, 1, 1, 4025864702811832326, 3755411733093711918, 9, 4178608239591793398, 9, 1, 3818364842572644950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2470
  | decide +kernel

theorem ok_root_7_2_5_b31_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.r suffix2470 = some suffix2494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_4.r.r T2_6.r.r T3_7.r.r T4_2.r.r T5_5.r.r ([0, 9, 3147162338693678458, 9, 2859345713921352754, 9, 9, 9, 9, 4186328207335202822, 3879573689027207174, 1159, 1159, 1, 9, 3390304113813315614, 2768214033128759574, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2494
  | decide +kernel

theorem ok_root_7_2_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_6.r.v).add T3_7.r.v).add T4_2.r.v).add T5_5.r.v) T1_4.r T2_6.r T3_7.r T4_2.r T5_5.r suffix2182 = some suffix2494 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.r T2_6.r T3_7.r T4_2.r T5_5.r suffix2183 = some suffix2494
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2256)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2250)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2234)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2185)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2184)
            · exact ok_root_7_2_5_b31_b0
            · exact ok_root_7_2_5_b31_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2217)
            · exact ok_root_7_2_5_b31_b2
            · exact ok_root_7_2_5_b31_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2235)
            · exact ok_root_7_2_5_b31_b4
            · exact ok_root_7_2_5_b31_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2249)
            · exact ok_root_7_2_5_b31_b6
            · exact ok_root_7_2_5_b31_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2254)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2251)
            · exact ok_root_7_2_5_b31_b8
            · exact ok_root_7_2_5_b31_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2253)
            · exact ok_root_7_2_5_b31_b10
            · exact ok_root_7_2_5_b31_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2254)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2254)
            · exact ok_root_7_2_5_b31_b12
            · exact ok_root_7_2_5_b31_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2255)
            · exact ok_root_7_2_5_b31_b14
            · exact ok_root_7_2_5_b31_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2380)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2323)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2258)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2257)
            · exact ok_root_7_2_5_b31_b16
            · exact ok_root_7_2_5_b31_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2291)
            · exact ok_root_7_2_5_b31_b18
            · exact ok_root_7_2_5_b31_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2324)
            · exact ok_root_7_2_5_b31_b20
            · exact ok_root_7_2_5_b31_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2358)
            · exact ok_root_7_2_5_b31_b22
            · exact ok_root_7_2_5_b31_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2445)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2382)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2381)
            · exact ok_root_7_2_5_b31_b24
            · exact ok_root_7_2_5_b31_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2412)
            · exact ok_root_7_2_5_b31_b26
            · exact ok_root_7_2_5_b31_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2446)
            · exact ok_root_7_2_5_b31_b28
            · exact ok_root_7_2_5_b31_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2470)
            · exact ok_root_7_2_5_b31_b30
            · exact ok_root_7_2_5_b31_b31

theorem ok_root_7_2_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_7.v).add T4_2.v).add T5_5.v) T1_4 T2_6 T3_7 T4_2 T5_5 suffix497 = some suffix2494 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_6 T3_7 T4_2 T5_5 suffix498 = some suffix2494
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix605)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix547)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix505)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix504)
            · exact ok_root_7_2_5_b0
            · exact ok_root_7_2_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix535)
            · exact ok_root_7_2_5_b2
            · exact ok_root_7_2_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
            · exact ok_root_7_2_5_b4
            · exact ok_root_7_2_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
            · exact ok_root_7_2_5_b6
            · exact ok_root_7_2_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix598)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix568)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
            · exact ok_root_7_2_5_b8
            · exact ok_root_7_2_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix580)
            · exact ok_root_7_2_5_b10
            · exact ok_root_7_2_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix598)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix598)
            · exact ok_root_7_2_5_b12
            · exact ok_root_7_2_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
            · exact ok_root_7_2_5_b14
            · exact ok_root_7_2_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1711)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix909)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix613)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix612)
            · exact ok_root_7_2_5_b16
            · exact ok_root_7_2_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix844)
            · exact ok_root_7_2_5_b18
            · exact ok_root_7_2_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix924)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix923)
            · exact ok_root_7_2_5_b20
            · exact ok_root_7_2_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1575)
            · exact ok_root_7_2_5_b22
            · exact ok_root_7_2_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1984)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1713)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1712)
            · exact ok_root_7_2_5_b24
            · exact ok_root_7_2_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1789)
            · exact ok_root_7_2_5_b26
            · exact ok_root_7_2_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1986)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1985)
            · exact ok_root_7_2_5_b28
            · exact ok_root_7_2_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2182)
            · exact ok_root_7_2_5_b30
            · exact ok_root_7_2_5_b31

theorem ok_root_7_2_6 : run_root_7_2 T5_6 suffix2494 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_6 ([0, 2288522570847768574, 0, 2577104815961583614, 2271295903338577918, 9, 9, 2442335283180645878, 9, 2314857880540638862, 130612924224847166, 2730068576998083702, 0, 2756395425607954430, 2351292022835998718, 9, 2919742793874459974, 2612843088240528934, 9, 2748940534446902414, 2297974066493443422, 2504009073455287478, 3207212127591656862, 3490939681505216826, 2964431456143502298, 2513166049876376806, 1882943491121839750, 0, 1712603706045041982, 2488163198408928098, 2873305200786728554, 1756412493073033890, 0, 13, 1369938709799462234, 3405802803949573514, 0, 9, 2838653145714698546, 2027402681527626098, 2371088025537464258, 9, 9, 9, 9, 9, 9, 9, 4111794762774180518, 3215578274594985034, 3377707757132592722, 2467980573318199106, 3869225395118289110, 2955170592521729090, 2107992486284551570, 9, 9, 9, 3635107749219063218, 9, 9, 9, 9, 1937251187916495410, 0, 9, 2451721810675745670, 13, 2119035980553151190, 9, 9, 9, 9, 1032497523714948066] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_2_7 : run_root_7_2 T5_7 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_2_8 : run_root_7_2 T5_8 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_2_9 : run_root_7_2 T5_9 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_2_10 : run_root_7_2 T5_10 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_2_11 : run_root_7_2 T5_11 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix353 = some suffix2568 := by
  have h12 : allH [] run_root_7_2 suffix2568 = some suffix2568 := rfl
  have h11 := prepend (f := run_root_7_2) ok_root_7_2_11 h12
  have h10 := prepend (f := run_root_7_2) ok_root_7_2_10 h11
  have h9 := prepend (f := run_root_7_2) ok_root_7_2_9 h10
  have h8 := prepend (f := run_root_7_2) ok_root_7_2_8 h9
  have h7 := prepend (f := run_root_7_2) ok_root_7_2_7 h8
  have h6 := prepend (f := run_root_7_2) ok_root_7_2_6 h7
  have h5 := prepend (f := run_root_7_2) ok_root_7_2_5 h6
  have h4 := prepend (f := run_root_7_2) ok_root_7_2_4 h5
  have h3 := prepend (f := run_root_7_2) ok_root_7_2_3 h4
  have h2 := prepend (f := run_root_7_2) ok_root_7_2_2 h3
  have h1 := prepend (f := run_root_7_2) ok_root_7_2_1 h2
  have h0 := prepend (f := run_root_7_2) ok_root_7_2_0 h1
  exact h0

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_6.v).add T3_7.v).add T4_3.v).add v.v) T1_4 T2_6 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix2568 = some suffix2568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2568
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_06
