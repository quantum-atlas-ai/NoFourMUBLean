import MUB6Joint.FirstArithmetic.Parts.Slab06_04.Part005

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_10_10 : run_root_11_10 T5_10 suffix5374 = some suffix5379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_10 T5_10 ([0, 1867703794570107130, 701540257165744802, 2282096308812520226, 1255852376837856742] ++ tail) = some tail from by
      intro tail
      rfl) suffix5379
  | decide +kernel

theorem ok_root_11_10_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.l T4_10.l T5_11.l suffix5380 = some suffix5381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.l T4_10.l T5_11.l ([8866710322036002] ++ tail) = some tail from by
      intro tail
      rfl) suffix5381
  | decide +kernel

theorem ok_root_11_10_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.l T4_10.l T5_11.r suffix5381 = some suffix5382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.l T4_10.l T5_11.r ([1696133033228683514] ++ tail) = some tail from by
      intro tail
      rfl) suffix5382
  | decide +kernel

theorem ok_root_11_10_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.l T4_10.r T5_11.l suffix5382 = some suffix5383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.l T4_10.r T5_11.l ([7561795512216670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5383
  | decide +kernel

theorem ok_root_11_10_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.l T4_10.r T5_11.r suffix5383 = some suffix5384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.l T4_10.r T5_11.r ([7186974539995154] ++ tail) = some tail from by
      intro tail
      rfl) suffix5384
  | decide +kernel

theorem ok_root_11_10_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.r T4_10.l T5_11.l suffix5384 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.r T4_10.l T5_11.l ([1715480039096101490] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_11_10_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.r T4_10.l T5_11.r suffix5385 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.r T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_11_10_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.r T4_10.r T5_11.l suffix5385 = some suffix5389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.l T3_11.r T4_10.r T5_11.l ([0, 557782255609785910, 7662494372879566, 1034917523213967118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5389
  | decide +kernel

theorem ok_root_11_10_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.r T4_10.r T5_11.r suffix5389 = some suffix5393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.l T3_11.r T4_10.r T5_11.r ([0, 1903008343747636238, 979488944942865734, 2065137929100704966] ++ tail) = some tail from by
      intro tail
      rfl) suffix5393
  | decide +kernel

theorem ok_root_11_10_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.l T4_10.l T5_11.l suffix5393 = some suffix5438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.l T4_10.l T5_11.l ([0, 9, 953525735912380778, 637709885043538850, 5, 2120127505976269826, 1408586926461557178, 1183334983750655350, 5, 2083242296706341634, 5, 1398282072350530638, 5, 2560957635872430970, 1894663596437150106, 0, 5, 962161622955073350, 881397412260748162, 457327769781878710, 5, 1615587673336979246, 1291457876916706114, 1124334906160463870, 5, 5, 5, 790233828768645118, 5, 5, 5, 1578864620540534726, 1, 9, 5, 1, 1, 1, 1, 5, 5, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5438
  | decide +kernel

theorem ok_root_11_10_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.l T4_10.l T5_11.r suffix5438 = some suffix5446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.l T4_10.l T5_11.r ([0, 9, 2163750930130873646, 9, 3136484469063683510, 2784447234225737670, 3027232595305369062, 2253576631825911766] ++ tail) = some tail from by
      intro tail
      rfl) suffix5446
  | decide +kernel

theorem ok_root_11_10_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.l T4_10.r T5_11.l suffix5446 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.l T4_10.r T5_11.l ([0, 6696193053887458, 485472543428319890, 7381506407145054, 6678453787167910, 853989589503711818, 231014630011854494, 5346593584418334, 1318176782305729122, 0, 340816181344607246, 33497192967511958, 1, 6080140099898974, 827486192311213002, 664431586188238846, 115768235718089878, 159465860255551486, 1, 357290490993426430, 1, 5442689836519334, 1219079672101346098, 1123376909209141246, 628888553836780530, 654325618159398910, 1, 1, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7524394830216278, 0, 21, 1, 7198171122531334, 5877692161273558, 21, 5592102463745438, 1, 1, 6969897955687542, 149241097759952894, 6486061191580618, 4747935290535638, 21, 1, 1, 1, 21, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11_10_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.l T4_10.r T5_11.r suffix5511 = some suffix5552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.l T4_10.r T5_11.r ([0, 9, 1226263336000892782, 2261647047074667934, 239241342389731326, 1603286156068118278, 1315057099262299942, 0, 9, 9, 482128014456172542, 9, 1568347817341636606, 2216443925025226270, 1180528445360132094, 1918573031022345982, 1279265088152645630, 9, 1076366052623617814, 17, 1982169110140153854, 2504067370708246214, 1621327346842726398, 2260811984989035998, 9, 9, 1, 9, 1, 9, 9, 9, 1, 1, 1, 1, 2693157222765117246, 1432150516647927782, 2224783724521963054, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5552
  | decide +kernel

theorem ok_root_11_10_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.r T4_10.l T5_11.l suffix5552 = some suffix5590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.r T4_10.l T5_11.l ([0, 1850220794991352482, 2282599340373966518, 3020855426495860150, 5, 3137769522715434166, 2246172807614437962, 0, 5, 2363461823887605422, 1724075844755790658, 2011974344750096382, 5, 13, 2264876805921971090, 2831611883806690798, 5, 5, 5, 2534145962922819582, 5, 5, 5, 3426078238257725054, 1318742618678500638, 1570357767356399614, 1787459473074298326, 13, 5, 5, 1, 1867428457429450750, 5, 2561114431498022678, 2768981334415121378, 3691891770541318094, 5, 2353949218131468286] ++ tail) = some tail from by
      intro tail
      rfl) suffix5590
  | decide +kernel

theorem ok_root_11_10_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.r T4_10.l T5_11.r suffix5590 = some suffix5608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.r T4_10.l T5_11.r ([0, 2749570724500008046, 13, 0, 13, 2560067696614141310, 13, 3010506824187981118, 2911014215921880566, 3027588836653690078, 13, 3316672433358220478, 13, 2379835750748302982, 13, 13, 3416024303674838334, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5608
  | decide +kernel

theorem ok_root_11_10_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.r T4_10.r T5_11.l suffix5608 = some suffix5860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.l T2_4.r T3_11.r T4_10.r T5_11.l ([0, 999375077537487834, 0, 251969765885615862, 1007425337268203446, 8283199843638854, 511721798511824894, 1116888969121226550, 1921656060811087406, 495313261848805374, 1534188163132813070, 855109626390125838, 1210017089177571326, 35445947437686326, 745698113345048574, 1490688249134333454, 2191880834403544694, 837666492085624630, 1795317776481693566, 1, 1, 1, 1, 1026509070687035390, 1795414533991059182, 1, 1434950641899327446, 8354838703152230, 0, 7760167220374822, 6940760517980150, 21, 8485105522790310, 979999161336885246, 7803880827645422, 439189300596219902, 7769324098706702, 213789941633921022, 21, 6193835565289166, 8731808234045438, 1290501425166200830, 7813046128258550, 1263, 1, 21, 21, 1, 21, 1, 1, 21, 1, 1877998433949310478, 2615522663021760374, 972546656435973718, 0, 1166111767011176446, 2038432990902464126, 557791909496565758, 1578828334357593934, 2713999322729430406, 1877425076621258750, 2470646613034778126, 1517647907553431550, 2398589019331989158, 828104965709877246, 1263, 2778031099562143142, 3092213730095816054, 2390431518236978582, 2884810652507553286, 1, 1201639255883501566, 1921172275100061470, 755479702476427262, 1524609217228537846, 17, 2578724208430173686, 1822889360591810558, 2362384300410904198, 0, 5, 1435802390014990682, 1255623654390110290, 1107022239854762370, 17, 1778313301193660762, 1498993904270186546, 1481111133472430474, 5, 5, 1453720533962070010, 1390617203690182922, 5, 5, 1706089221363603394, 1787206554789877994, 1, 1, 1445011366724246258, 1, 1, 1, 1, 1, 5, 5, 1, 1, 0, 1327724099383860178, 1597115842822164478, 1271, 1239, 1967709745145977934, 1255, 1271, 1271, 2034366585136750542, 1231, 1271, 1231, 2372735056562101058, 1255, 1271, 1271, 1, 1, 1, 1, 1364200315829624606, 2020532942615965550, 864133798860980222, 1695983635714240510, 1, 1, 1, 1, 1796238484743134662, 2344651412498452478, 1264822602023575462, 2064997536122171390, 368573122552536670, 0, 1239, 1239, 7118962895752246, 5512344464371686, 1263, 1239, 1263, 1239, 1239, 1239, 6794027052457142, 1239, 1271, 1239, 1263, 1239, 1, 1, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2490286179602144894, 0, 2895811224237653198, 3281707962780937550, 2652616942657682886, 3173348892492738062, 3655453954821000294, 9, 3664267639627033830, 3418229205844966406, 3916627548844289414, 3328069432102034678, 3907189340495277678, 3971758117784537930, 4213847531595443294, 9, 4006330431265672238, 2220191265533108222, 2642012098386726398, 1904570164730331134, 2479688997545545390, 2895220828874215262, 2993108150651604366, 2679637892690616270, 2984197708910087758, 2372944800456015870, 2857806647980830486, 3371489684204358958, 3390581834988007190, 3362271378381950390, 1841064446132678062, 0, 1267, 1267, 1263, 1263, 9, 3519871122377293070, 9, 3244826355954187502, 1267, 1267, 1267, 1267, 9, 3726764533158673386, 9, 3492252120432221130, 1516873860624371710, 2227223535438024574, 1061601563411181566, 1866583841711554558, 2633801046989975550, 2884828245296942614, 2246144308173025278, 2695439566234885814, 1985116563494490110, 2650254045355069438, 1516210317776891902, 1880135408183226366, 3038778126015598190, 3289941105133641294, 9, 3145482869145255678, 1, 1, 1462095692698742782, 1, 1, 1, 1, 1985460027909455870, 2551852487902400510, 1345553382535401470, 2047089127470067710] ++ tail) = some tail from by
      intro tail
      rfl) suffix5860
  | decide +kernel

theorem ok_root_11_10_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.r T4_10.r T5_11.r suffix5860 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.l T2_4.r T3_11.r T4_10.r T5_11.r ([0, 0, 13, 1515118233998208590, 13, 2145868471839133022, 2064610165002939870, 13, 1721949565263777446, 2234937710159986006, 2578249220388195566, 2397832556326161782, 2649620719137520798, 13, 1, 13, 13, 13, 0, 1032863638088900390, 1766572145124130222, 401880363527118846, 5, 1866381412143463918, 2271327146615479542, 1460714398111432350, 5, 1226021442734800814, 1982300724465016310, 716578372427186174, 1711794776451317190, 2127255938828525086, 2496172876323519758, 1730459784584347366, 2279652725861907806, 1, 1, 1, 1, 1, 1, 1, 13, 1, 1, 2360805402775141894, 2893659523207056662, 0, 2443070862320205094, 2199638987889016222, 5, 2713269247252421886, 2722065340580658470, 2874818292222606462, 2505558306856992166, 2748418435426729174, 3127609208929172630, 3019285323218443502, 3082010262899596390, 1, 2334905306610507190, 2118495029926747710, 2406417542923484510, 2614102094708669814, 2838842271493389622, 0, 2352506289535946302, 2658276075057077518, 2027697360551919422, 2495702285757758886, 2884274092572880142, 13, 1255, 2910495245864500422, 2748326077346254566, 2946071044503674222, 1231, 2828379319816715822, 3280256608045395286, 3270783216020356230, 1255, 3225320609101290758, 1938439006834781902, 1, 2126833727009111606, 13, 2253638203597450830, 13, 2172291935856103262, 2505136095657676286, 1, 2351587097790717614, 2686010156070227462, 13, 2532527128808681150, 2748339271150886302, 3117374955800575550, 0, 1594692226845982718, 2260996195792977462, 1243051314372411206, 2026739161838386534, 2496080517044821622, 2783976641812897094, 2162427468781190710, 2549587511861050598, 2116696805058715454, 2558049491156319614, 1837474199426006478, 2323862748644859062, 2999815189085290238, 3080818556074458422, 2567382342716882334, 2801516669673929878, 1, 1, 1, 1, 2010100776041651982, 2379052897858452958, 1, 1, 1, 1, 1, 1, 2315892551719452566, 2621847055369920054, 1, 2441307349143518870, 2828282708235206654, 0, 3244773168533802062, 3199473289260096702, 3208075868504505390, 3501425570128059430, 3618343238952176734, 13, 3617973802764704990, 3500484388649016390, 3834718330840693706, 3888497643251727398, 3698959431279123410, 2713216471352110430, 13, 2983186158205267350, 13, 3298640441874939094, 3316162259502308710, 0, 3100042253557169470, 3153716013493410958, 2865485808784112990, 2991327131117550726, 3483156084678057094, 3415250246957751318, 3379274277466406094, 3351944825497713734, 3572467215263235446, 3473080177859230894, 3189441842995264710, 3198246680960957478, 3915184989171211414, 3725690757747498022, 3626717487975889966, 3518362765037140954, 2577853395699473894, 2748664726248930590, 2379378352662904438, 2631289660893814158, 2974381268721237286, 2875064582269418894, 2964855100104441078, 2883781510785556014, 2982544043465596246, 2712226910393196246, 2892107012957494742, 3262365354037804358, 3253059087926623422, 3190008692644593086, 3207750412626959646, 3234530117686148838, 13, 1, 2154937242956897926, 2388658231437586430, 13, 1, 2405700713057705982, 2848386032597585582, 2541771907421986814, 2811635955884424902] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.l T4_10.l T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.l T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.l T4_10.l T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.l T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.l T4_10.r T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.l T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.l T4_10.r T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.l T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.r T4_10.l T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.r T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.r T4_10.l T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.r T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.r T4_10.r T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.l T3_11.r T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.r T4_10.r T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.l T3_11.r T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.l T4_10.l T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.l T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.l T4_10.l T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.l T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.l T4_10.r T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.l T4_10.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.l T4_10.r T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.l.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.l T4_10.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.r T4_10.l T5_11.l suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.r T4_10.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.r T4_10.l T5_11.r suffix6052 = some suffix6052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.l.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.r T4_10.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6052
  | decide +kernel

theorem ok_root_11_10_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.r T4_10.r T5_11.l suffix6052 = some suffix6053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.l.v) T1_6.r T2_4.r T3_11.r T4_10.r T5_11.l ([1416902071665324030] ++ tail) = some tail from by
      intro tail
      rfl) suffix6053
  | decide +kernel

theorem ok_root_11_10_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.r T4_10.r T5_11.r suffix6053 = some suffix6054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_11.r.v).add T4_10.r.v).add T5_11.r.v) T1_6.r T2_4.r T3_11.r T4_10.r T5_11.r ([2334799753502191558] ++ tail) = some tail from by
      intro tail
      rfl) suffix6054
  | decide +kernel

theorem ok_root_11_10_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_11.v).add T4_10.v).add T5_11.v) T1_6 T2_4 T3_11 T4_10 T5_11 suffix5379 = some suffix6054 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_4 T3_11 T4_10 T5_11 suffix5380 = some suffix6054
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5393)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5384)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5382)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5381)
            · exact ok_root_11_10_11_b0
            · exact ok_root_11_10_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5383)
            · exact ok_root_11_10_11_b2
            · exact ok_root_11_10_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5385)
            · exact ok_root_11_10_11_b4
            · exact ok_root_11_10_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5389)
            · exact ok_root_11_10_11_b6
            · exact ok_root_11_10_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5552)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5446)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5438)
            · exact ok_root_11_10_11_b8
            · exact ok_root_11_10_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5511)
            · exact ok_root_11_10_11_b10
            · exact ok_root_11_10_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5608)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5590)
            · exact ok_root_11_10_11_b12
            · exact ok_root_11_10_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5860)
            · exact ok_root_11_10_11_b14
            · exact ok_root_11_10_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b16
            · exact ok_root_11_10_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b18
            · exact ok_root_11_10_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b20
            · exact ok_root_11_10_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b22
            · exact ok_root_11_10_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b24
            · exact ok_root_11_10_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b26
            · exact ok_root_11_10_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6052)
            · exact ok_root_11_10_11_b28
            · exact ok_root_11_10_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6053)
            · exact ok_root_11_10_11_b30
            · exact ok_root_11_10_11_b31

theorem ok_root_11_10 : run_root_11 T4_10 suffix5371 = some suffix6054 := by
  have h12 : allH [] run_root_11_10 suffix6054 = some suffix6054 := rfl
  have h11 := prepend (f := run_root_11_10) ok_root_11_10_11 h12
  have h10 := prepend (f := run_root_11_10) ok_root_11_10_10 h11
  have h9 := prepend (f := run_root_11_10) ok_root_11_10_9 h10
  have h8 := prepend (f := run_root_11_10) ok_root_11_10_8 h9
  have h7 := prepend (f := run_root_11_10) ok_root_11_10_7 h8
  have h6 := prepend (f := run_root_11_10) ok_root_11_10_6 h7
  have h5 := prepend (f := run_root_11_10) ok_root_11_10_5 h6
  have h4 := prepend (f := run_root_11_10) ok_root_11_10_4 h5
  have h3 := prepend (f := run_root_11_10) ok_root_11_10_3 h4
  have h2 := prepend (f := run_root_11_10) ok_root_11_10_2 h3
  have h1 := prepend (f := run_root_11_10) ok_root_11_10_1 h2
  have h0 := prepend (f := run_root_11_10) ok_root_11_10_0 h1
  exact h0

theorem ok_root_11_11 : run_root_11 T4_11 suffix6054 = some suffix6272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([0, 2603464311128203262, 0, 7805583854030174, 0, 0, 673931471026650158, 0, 591890145150499818, 1524451625844866018, 5, 6076801816361906, 4857568974359650, 0, 6599115751816510, 89243390284107054, 0, 7873793416974158, 934470626033065982, 21, 1219609569386405886, 2092124341968608926, 368090908420751358, 5, 7874110665871302, 1397945837987823454, 7091731513052486, 1032811839492193742, 1858756262535142886, 2515190208043941406, 971265819880939190, 2064514101857484038, 21, 196699359292051454, 1, 21, 1336232577797681150, 2028889229491830566, 718923027424026622, 1578239107455254382, 871290183369095970, 7295437146737918, 0, 21, 5248856819400222, 21, 6820272106134578, 1263, 21, 392347068703702478, 6257379504712658, 400827009677540966, 418841580052970726, 6126346617408874, 1263, 5870333545008122, 1103511464091581702, 21, 21, 1, 21, 21, 1, 1, 1, 21, 1, 347698949877923182, 1200950990013525174, 0, 367925135156252670, 1263, 6705158049512870, 1595410296841698486, 9, 2938212325791890678, 1839968542279605294, 2487562539173411846, 1641687863775751446, 1263, 384146204289654334, 2117489495862410234, 9, 3253192058893884370, 9, 2865574915816291154, 493708476429070334, 1442849910335078398, 21, 1, 1750370383526256638, 2397885331345940326, 1114949694799855614, 2010285947924512374, 952688884723593214, 1892726259398320126, 276542285350674430, 1523136867837411038, 9, 2811864936551022278, 1767540979758997214, 2415311156286586286, 304233561743612974, 1379669347085057038, 574579157782962174, 1, 520994737380601854, 1407173742030274558, 933970824191278654, 0, 1068541814270590318, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 2199049993145285950, 5, 5, 5, 2784852041019686110, 5, 5, 5, 1, 1, 5, 5, 5, 2415723808720420318, 5, 5, 5, 5, 5, 5, 0, 1058369073617829350, 1810496397577813182, 932251061308071134, 1856042480793812262, 5, 5, 5, 1639316185264405702, 17, 1477186856469388294, 2243035651198942382, 2558243468656770070, 1981748026011548674, 5, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 5, 2296841261887143590, 1324460498426527054, 0, 2532048393811786894, 5, 5, 5, 3054830816082263078, 5, 5, 5, 2838011959633247246, 2954947083099962298, 2531635557369379714, 5, 3288780768364460962, 3288565152793754490, 2991389562254654250, 5, 2099807824589618894, 5, 5, 5, 2703646321360748030, 5, 5, 5, 2432784226425241142, 2666804247131061590, 2153438308154211686, 5, 2964600279204363646, 3036433538825059566, 2676225128513141974, 5, 2765910170125991478, 1946625457357061198, 5, 1542148935395573486, 1, 1, 2027983790055243774, 2495878352275988478, 1604514184010137110, 5, 726885248217905850, 1041583016540896382, 6827469688283126, 1253488255060123646] ++ tail) = some tail from by
      intro tail
      rfl) suffix6272
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix5366 = some suffix6272 := by
  have h12 : allH [] run_root_11 suffix6272 = some suffix6272 := rfl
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

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_4.v) T1_6 T2_4 L3 L4 L5 suffix0 = some suffix6272 := by
  have h12 : allH [] run_root suffix6272 = some suffix6272 := rfl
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


end MUB6Joint.Seed0Native.Slab06_04
