import MUB6Joint.FirstArithmetic.Parts.Slab09_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_0.v).add v.v) T1_9 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2309861234592222058, 2256117166355373302, 17, 1381800249183375254, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 1605688216801202174, 0, 1759511693015699054, 8309259765116782, 7144362176830442] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix12 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 956949565883502590, 0, 0, 7699219526086062, 0, 0, 0, 2281269465505099094, 0, 1659702339594571014, 709442886940056474, 1803641459781426278, 961617914584914858, 6160504392809726, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_3.v).add v.v) T1_9 T2_0 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix28 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([2882311067749879666, 0, 2352640938518821514, 1947642290058566258, 2226707394979330178, 9, 1578505613497604498, 9, 1983618722836764426, 5, 1315657116085647858, 375332451435674058, 1086558312385738778, 0, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 691507387944663058, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1141348836065671218, 501978238231246802, 5, 5, 0, 5, 5, 565714092757612274, 5, 5, 5, 5, 5, 843557364748515658, 582744247929665338, 51794232309970538, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix97 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([2549044245155207858, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix99 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix99 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0, 1920920111643372582, 40532349893871806, 0, 0, 189072015886042754] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix106 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 9, 0, 0, 9, 9, 9, 9, 9, 9, 1, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 9, 799699743469214814, 1650448918455032926, 1209289531580636230, 0, 9, 9, 9, 1, 9, 0, 9, 9, 9, 9, 5, 5, 9, 9, 9, 9, 5, 1, 1911428775085808758, 1533346162683649126, 5, 5, 9, 9, 9, 1587442091820522566, 0, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1335469958430415514, 9, 1641459380106173122, 2001475015009695866, 9, 2325725125799221490, 0, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1893405657793035034, 2433257053758069674, 5, 2199254986225621258, 2414939413378202050, 9, 9, 9, 1911481568824097570, 9, 2172286087710071130, 9, 1659728745054181978, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 356795247184837838, 348442837613804226, 842867210387979226, 501362983499201226, 978735739124578794, 1495598945533950458, 1140601541812550026, 168378017565899346, 942742143984728242, 0, 1200370259173832890, 1164420635472951530, 0, 9, 9, 2056519822681143746, 9, 9, 9, 2299687934539126970, 9, 9, 9, 853786919463140010, 1191327943989353162, 21, 1362553163205941394, 898893267301415242, 1596449875191175370, 1150848349713201498, 925853249464417050, 1326533162279868722, 610689399687879090, 0, 1930568669775419666, 2029603717903792418, 1642487870154807610, 790753627575679434, 0, 2416605482731084266, 2191566067052444162, 5, 5, 2614702439713208482, 2407677405364123874, 5, 5, 9, 1948486191002540522, 5, 5, 9, 2191645532537346210, 2587663258352957554, 2263579783704746114, 1470313403036515106, 1033710315230984962, 5, 5, 1794265030779189554, 1407271830376413562, 5, 5, 1191336705722596106, 21, 1407262991073508146, 5, 1515367498302388514, 943638838113204578, 1704149057884125490, 1218032711185201442, 0, 2110615502710249802, 5, 1687462061849401610, 1705344209885591762, 1006688692074445266, 5, 21, 5, 718581865069410442, 108002824534243070, 0, 9, 9, 1651301374974597594, 9, 1894592907012511874, 9, 1903459188390696962, 9, 9, 1372254652514195354, 1033684339075668738, 21, 9, 277370328223578490, 1308114014668060922, 727342928329963714, 9, 21, 0, 962677517376608506, 1079467359464323130, 21, 285744106464868666, 826061669296765194, 843953051394898114, 538191813098338226, 636945652672100250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix28 = some suffix333 := by
  have h12 : allH [] run_root_3 suffix333 = some suffix333 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_4.v).add v.v) T1_9 T2_0 T3_4 v L5

noncomputable def run_root_4_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_4.v).add T4_0.v).add v.v) T1_9 T2_0 T3_4 T4_0 v

theorem ok_root_4_0_0 : run_root_4_0 T5_0 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_0_1 : run_root_4_0 T5_1 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_0_2 : run_root_4_0 T5_2 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_0_3 : run_root_4_0 T5_3 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_0_4 : run_root_4_0 T5_4 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_0_5 : run_root_4_0 T5_5 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_0_6 : run_root_4_0 T5_6 suffix333 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_6 ([0, 2343440766895912074, 2208570169716896718, 2226144875554796470] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_4_0_7 : run_root_4_0 T5_7 suffix337 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_7 ([0, 0, 5, 5, 5, 5, 2685669827007205382, 5, 5, 1937012884487795022, 0, 5, 5, 5, 5, 5, 5, 2208419770192097638, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4174844200785806342, 0, 5, 2469303549099855878, 2779241475773297714, 5, 2351484436726427654, 5, 1828733032018235398, 1171207160365150934, 1783556169767150214, 0, 2668279949512668110, 2127988466040959958, 5, 5, 2730873343916568582, 2352711515514826758, 5, 2371236154465841934, 1677778363491545846, 5, 5, 1, 2055685226846777350, 1, 1992177306838937606, 1829660905491658018, 1253455008469349666, 5, 5, 1541065806597582958, 5, 1469654603535479986, 789804398418064538, 5, 5, 1140557898665897990, 1243696264483172430, 0, 1425540973399635066, 475369061606225306, 5, 5, 0, 5, 5, 5, 5, 1, 2883678334153748486, 5, 5, 1, 1902579598680387806, 5, 5, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 1694161669027360774, 5, 5, 0, 5, 5, 5, 5, 2181054738991149398, 1140889767102117130, 5, 5, 754345879489475738, 6897514443274370, 5, 5, 1613980088221167622, 6326379276481462, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 464573242174681614, 5772818028533426, 5, 5, 5, 5, 790648187793699726, 7039205129270578, 5, 5, 1299159577580400646, 6670345691656422, 1343693990859141126, 195240696322453598, 5, 5, 5, 5, 744060416912519534, 5729198190253054, 5, 5, 6345000707093810, 5, 21, 122841089072689294, 6160343993922634, 5, 5694031299916614, 1613962984290251246, 627867854795960614, 3643759541526979126, 0, 2190414804159647750, 0, 2730371358179815430, 1811218748275683398, 5, 5, 1, 2558948828664467462, 1, 2675487878896259078, 1, 1262382907883991046, 1, 1685109343180730574, 1, 1, 1, 1, 1927644874941206534, 1058731166702916590, 5, 5, 1, 1756587245482111422, 1, 5, 1549861918119841798, 689937864186495958, 1801649578495602806, 1148926304552465350, 1, 1441828260796785062, 1, 1738731099337527782, 2135949302100594694, 1550256844783808582, 1, 2036861589502189574, 2027436421529067526, 1, 1114213055655198726, 1, 1226371806071541766, 1, 1, 1, 1, 1550099283430354950, 825010788894847526, 1585696939175137286, 1189661294805914318, 1522919296339665334, 1675909488871932486, 1280248438095728646, 492136035882262998, 1342933649266593798, 834176223334658582, 1271122466334802238, 1424024732296741230, 1965024008398606342, 1433537491682676742, 1333970513705301666, 681524390243857914, 1058477054518882422, 1113896454235092146, 438822488881755146, 1086325294324774034, 213202858168808262, 996855616401747974, 996305977180909574] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_4_0_8 : run_root_4_0 T5_8 suffix593 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_8 ([0, 0, 285504574955976170, 5, 0, 5, 2188755685157586474, 1657708688781683090, 0, 5, 5, 5, 5, 1433029547376244370, 365842917681470082, 5, 2017794365996397398, 1104082203122874386, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1351121605227845098, 716535900866189594, 5, 5, 753580388930717722, 5, 2828266213299954914, 1518478471955347730, 1919085417570370778, 9, 17, 752811735813834338, 464959265244194970, 1342458115024954906, 977956507039721626, 902153696479427842, 0, 6581431504811338, 5, 6740284955051362, 6353025353684082, 6133397553391298, 5, 6071919576102354, 6608077549130654, 0, 0, 699202898918749634, 6044036866693594, 5, 9, 1559070091905266446, 735293543465961362, 1909963422430696262, 9, 267403474141824394, 6502197922105666, 897330796844930330, 9, 1172302119326712542, 402467585576404794, 1577128582548878054, 9, 356573807025182618, 5728133297539634, 5, 5, 1031867907202442658, 428728235395238066, 1396377632675902802, 9, 23734543327029098, 21, 554767460900853434, 9, 735070557353403754, 158886521202739314, 1131026272431719682, 9, 402590524720383802, 1131681143275258890, 9, 0, 2252325934292951230, 1351992538695263666, 9, 9, 1, 1883127461741691938, 1, 9, 1901617459159629966, 1059729686468224346, 1, 9, 1, 1613422138530505662, 1, 9, 1576575133062677494, 941901450590988114, 1855534040622306278, 9, 2062717924336468622, 1378504633078777386, 2260814284159001358, 9, 1315824116584088510, 699103281445594890, 1621725435596022662, 9, 1, 1158259612082595282, 1, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 9, 9, 9, 9, 9, 9, 1604247220803625878, 9, 420711206490710934, 87550095123441330, 735628653994246990, 9, 1140997107728032510, 717764020993246810, 1307330994850185902, 9, 447029082453550490, 186075107295537106, 861188475249689946, 9, 1086272129091216690, 744200609852237754, 1333802768080995578, 9, 159124402261673258, 501151451409220794, 9, 861457357381641386, 519341900627240746, 1068398450890384434, 9, 0, 9, 9, 9, 9, 9, 9, 1666996714260657658, 654607471799043722, 680393794019763930, 6837195779904746, 177226641442870022, 132427744543008426, 780506466622342038] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_4_0_9 : run_root_4_0 T5_9 suffix787 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_4_0_10 : run_root_4_0 T5_10 suffix788 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_4_0_11 : run_root_4_0 T5_11 suffix788 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_4_0 : run_root_4 T4_0 suffix333 = some suffix788 := by
  have h12 : allH [] run_root_4_0 suffix788 = some suffix788 := rfl
  have h11 := prepend (f := run_root_4_0) ok_root_4_0_11 h12
  have h10 := prepend (f := run_root_4_0) ok_root_4_0_10 h11
  have h9 := prepend (f := run_root_4_0) ok_root_4_0_9 h10
  have h8 := prepend (f := run_root_4_0) ok_root_4_0_8 h9
  have h7 := prepend (f := run_root_4_0) ok_root_4_0_7 h8
  have h6 := prepend (f := run_root_4_0) ok_root_4_0_6 h7
  have h5 := prepend (f := run_root_4_0) ok_root_4_0_5 h6
  have h4 := prepend (f := run_root_4_0) ok_root_4_0_4 h5
  have h3 := prepend (f := run_root_4_0) ok_root_4_0_3 h4
  have h2 := prepend (f := run_root_4_0) ok_root_4_0_2 h3
  have h1 := prepend (f := run_root_4_0) ok_root_4_0_1 h2
  have h0 := prepend (f := run_root_4_0) ok_root_4_0_0 h1
  exact h0

theorem ok_root_4_1 : run_root_4 T4_1 suffix788 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix790 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 157348906456163938, 0, 0, 8342983260706926] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_4.v).add T4_11.v).add v.v) T1_9 T2_0 T3_4 T4_11 v

theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_4_11_2 : run_root_4_11 T5_2 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_4_11_3 : run_root_4_11 T5_3 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix795 = some suffix800 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_6 ([0, 0, 2271849167942841578, 2235873130427970674, 1649275255115478826] ++ tail) = some tail from by
      intro tail
      rfl) suffix800
  | decide +kernel

theorem ok_root_4_11_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_9.l T2_0.l T3_4.l T4_11.l T5_7.l suffix801 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.l.v) T1_9.l T2_0.l T3_4.l T4_11.l T5_7.l ([0, 9, 9, 9, 2542856097936832266, 9, 2885094777302922246, 9, 9, 9, 1407668341496993538, 2019498368744551738, 1596485102731261658, 2100598321075712846, 970801941938435786] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_4_11_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_9.l T2_0.l T3_4.l T4_11.l T5_7.r suffix816 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.l.v).add T5_7.r.v) T1_9.l T2_0.l T3_4.l T4_11.l T5_7.r ([0, 2218781574000064530, 1876630993003526378, 2290786254041069554, 1894627593168746714, 9, 2173833538656548874, 0, 9, 9, 9, 3146645615475406586, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2695978004231354186, 9, 9, 9, 3209124882687972474, 9, 9, 9, 2227982398970345306, 9, 9, 2831219042548978638, 0, 9, 2273294484331706898, 2795461335275870338, 2345232974631877186, 9, 2552421127543683274, 3128604811507095234, 2660353251965614274, 9, 1715270686599777002, 2453509138818246834, 1796203151950453498, 9, 9, 2251, 2156394708714150178, 2020860255410608538, 1363488323614989266, 2128673623986911642, 5, 9, 1714589109650332226, 2569762882635749202, 1768297624147843690, 9, 1372522409364888146, 21, 9, 476781691016039386, 1876684259187824474, 413361405060201458, 1939743243905628090, 1124895013352364290, 2291059568579810570, 0, 1949607856070633770, 864688645970791510, 9, 2399941920154715778, 1238487981994707458, 1769913756333295330, 8794701476367322, 414049437344794562, 8038298876365706, 925976429126973594, 1150865933577746522, 646647227195849106, 1452739522142828186, 808909261454096634, 1578435554452698626, 934622843025487986, 250445590679255162, 628484716722386186, 7110581504415850] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_4_11_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_9.l T2_0.l T3_4.l T4_11.r T5_7.l suffix910 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.l.v) T1_9.l T2_0.l T3_4.l T4_11.r T5_7.l ([0, 2875788347676595706, 0, 5, 5, 5, 5, 9, 9, 5, 5, 9, 9, 5, 5, 9, 9, 9, 3592194132509513002, 5, 5, 5, 5, 9, 5, 5, 5, 9, 9, 5, 5, 9, 9, 9, 5, 3046581991399871914, 2794617554633487946, 3280822576024121446, 3028902093692859006, 3010315838298255846, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2443855615705495610, 9, 9, 9, 3010931546639954934, 9, 9, 9, 9, 9, 9, 9, 2866675706974991626, 0, 5, 5, 5, 5, 9, 5, 5, 5, 9, 2894523201179867010, 5, 5, 9, 3452802867293303718, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5, 9, 2704352727114183446, 5, 5, 1, 2876052788972875934, 3046371590636621830, 2776366487298895934, 2181187940602869146, 1776233066474239706, 2324814756948473346, 5, 2181135224866337534, 2243547783384527542, 1875260138571429202, 1326128533998663266, 2036949650426033538, 1532854055058011674, 1794054789189857702, 1883576786151797102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_4_11_7_b3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l suffix1034 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 2777499773453850866, 2453341497655015978, 5, 5, 3083656819113121562, 2723482914665027738, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2569912459166611298, 1939601638834313666, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_4_11_7_b3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r ([1849547247113468106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_4_11_7_b3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l suffix1068 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_4_11_7_b3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_4_11_7_b3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l suffix1070 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l ([0, 3655235731199694058, 3317571003025585826, 5, 5, 4177451312842797550, 3772232555898344482, 5, 5, 3511367160145671298, 3110669629374420578, 3835265392855364446, 3362536527476274594, 4114674017849749742, 3637424046556500830, 4258226041626914822, 3880081555799929406, 5, 5, 5, 5, 3816345736069509470, 3289608885253436474, 5, 5, 3182059519207158630, 2416667029613270682, 5, 5, 3663479036756799494, 3100722262047715942, 3653776628984532998, 3054990954462180102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_4_11_7_b3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r suffix1103 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r ([0, 5, 5, 5, 5, 3353511753215211082, 2822209665780152498, 5, 5, 2588418828999800954, 1859077062233078570, 2732146512443209770, 5, 1963, 1963, 1963, 1963, 5, 5, 5, 5, 5, 5, 5, 5, 1498125747414366730, 475957702078496102, 5, 5, 2092126536495789706, 2251, 880297820874077274, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_4_11_7_b3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l suffix1136 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_4_11_7_b3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r suffix1161 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_4_11_7_b3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l suffix1186 = some suffix1217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l ([0, 9, 2120356866493975178, 2651451717496027394, 2201245347084630674, 9, 2390537943231924426, 3029648825136772762, 2525416821318170746, 9, 2363489940008732970, 1769243178376919794, 9, 1967639838176200994, 2732759107721119370, 2066489919243557034, 1741817501499611722, 21, 5, 5, 2092953635115898770, 1210516045391231586, 2263571056348362442, 1372042593075984866, 9, 1300543971574143658, 21, 9, 143929027020188538, 1588612375919335146, 62344680124889850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1217
  | decide +kernel

theorem ok_root_4_11_7_b3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r suffix1217 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r ([1061672760092129346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_4_11_7_b3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l suffix1218 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2921571230173255050, 2156244633967835138, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1848888228002657826, 871800167970371922, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_4_11_7_b3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r suffix1251 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r ([1173805028389943146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_4_11_7_b3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l suffix1252 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l ([0, 9, 2804807931435828786, 3637450512145060526, 2069982660343624390, 1, 3426199676652511854, 1, 3853526769256386566, 9, 2391031538052736538, 3372200513128841742, 315251377627713926, 1, 3093629076043235678, 1, 1682550354428993634, 2714196121629250254, 1633648475272222346, 2920481666243752390, 1929944311076484522, 3226999888947339270, 2497874592072642566, 3253326187932741638, 2721883848014032950, 9, 333169525214365378, 2326676173711937542, 197164042958140390, 1732614818010890894, 2866404150792052742, 1965878194572517382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_4_11_7_b3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r suffix1284 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r ([0, 2075497127088203962, 891516094034107486, 1963, 990093140029340694, 1963, 1963, 1963, 1963, 1346574416093538602, 21, 40530654297830674, 8819535757945982, 1914028789589673242, 540430487334259122, 1963, 1963, 8266360429247330, 21, 763731369057581514, 7214241018363070, 314213549616092554, 2255, 2255, 1963, 8161521471351482, 7576117689895410, 21, 26150781788464890, 7629410305444498, 2255, 1963] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_4_11_7_b3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l suffix1316 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l ([0, 3726871276501856750, 1799343899915842650, 5, 5, 1, 3681509979950411934, 5, 5, 3655280442103107590, 895167959960383974, 3451747260109418710, 5, 1, 1484413581116932102, 1, 3280294021783384070, 5, 5, 5, 5, 3261704140681261062, 2757247888047206814, 5, 5, 2514683012298305654, 1407052058313356410, 5, 5, 2910788815779106822, 2244097827313111046, 2937225160303259654, 2414481985171877958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_4_11_7_b3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r suffix1349 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.l T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r ([0, 1512089803229754166, 5, 5, 5, 1963, 1963, 5, 5, 1254804724004139014, 170165433096207266, 5, 5, 1963, 1963, 1402882333978722310, 1963, 5, 5, 5, 5, 5948811562160194, 1963, 5, 5, 51705507034953954, 6845132359007074, 5, 5, 632398214724579874, 1963, 1450887088789517286, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_4_11_7_b3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.l ([1317138274245933098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_4_11_7_b3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.l T5_7.r.r ([781438325218081106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_4_11_7_b3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l suffix1384 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_4_11_7_b3_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r suffix1385 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.l T4_11.r.r T5_7.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_4_11_7_b3_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l suffix1386 = some suffix1418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 1883620731678356366, 888654539270387626, 5, 5, 2630796530339729414, 1612982825533829926, 2756245962899845158, 5, 5, 5, 5, 5, 5, 5, 5, 662037433637303610, 5, 5, 5, 1567261053269652182, 644022992379205042, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1418
  | decide +kernel

theorem ok_root_4_11_7_b3_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r suffix1418 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.l T5_7.r.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 311714675387529242, 6080533615655802, 5, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 21, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_4_11_7_b3_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l suffix1447 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.l ([1766420931615388906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_4_11_7_b3_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r suffix1448 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.l T3_4.l.r T4_11.r.r T5_7.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_4_11_7_b3_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l suffix1449 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.l ([673343799384078258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_4_11_7_b3_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r suffix1450 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.l T5_7.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_4_11_7_b3_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l suffix1451 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.l ([916106913605744410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_4_11_7_b3_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.l T4_11.r.r T5_7.r.r ([105652203204638786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_4_11_7_b3_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l suffix1453 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.l ([1015169316313625626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_4_11_7_b3_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r suffix1454 = some suffix1455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.l T5_7.r.r ([6565031143397122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1455
  | decide +kernel

theorem ok_root_4_11_7_b3_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l suffix1455 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.l.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.l ([0, 5, 5, 5, 5, 2431951640332988550, 5, 5, 5, 932297597819810126, 5153487377339938, 5, 5, 2026944865986834438, 887217613094425014, 2188757235087593678, 5, 5, 5, 5, 5, 5, 5, 5, 535936567423833322, 5, 5, 5, 1342080995212157654, 590023717857002762, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_4_11_7_b3_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r suffix1487 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_7.r.r.v) T1_9.l.r T2_0.l.r T3_4.l.r T4_11.r.r T5_7.r.r ([186031417409402282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_4_11_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.l.v).add T4_11.r.v).add T5_7.r.v) T1_9.l T2_0.l T3_4.l T4_11.r T5_7.r suffix1033 = some suffix1488 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_0.l T3_4.l T4_11.r T5_7.r suffix1034 = some suffix1488
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1382)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1186)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1070)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1068)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1067)
            · exact ok_root_4_11_7_b3_b0
            · exact ok_root_4_11_7_b3_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1069)
            · exact ok_root_4_11_7_b3_b2
            · exact ok_root_4_11_7_b3_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1136)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1103)
            · exact ok_root_4_11_7_b3_b4
            · exact ok_root_4_11_7_b3_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1161)
            · exact ok_root_4_11_7_b3_b6
            · exact ok_root_4_11_7_b3_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1218)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1217)
            · exact ok_root_4_11_7_b3_b8
            · exact ok_root_4_11_7_b3_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1251)
            · exact ok_root_4_11_7_b3_b10
            · exact ok_root_4_11_7_b3_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1316)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1284)
            · exact ok_root_4_11_7_b3_b12
            · exact ok_root_4_11_7_b3_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1349)
            · exact ok_root_4_11_7_b3_b14
            · exact ok_root_4_11_7_b3_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1449)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1386)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1384)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1383)
            · exact ok_root_4_11_7_b3_b16
            · exact ok_root_4_11_7_b3_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1385)
            · exact ok_root_4_11_7_b3_b18
            · exact ok_root_4_11_7_b3_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1418)
            · exact ok_root_4_11_7_b3_b20
            · exact ok_root_4_11_7_b3_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1448)
            · exact ok_root_4_11_7_b3_b22
            · exact ok_root_4_11_7_b3_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1453)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1450)
            · exact ok_root_4_11_7_b3_b24
            · exact ok_root_4_11_7_b3_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1452)
            · exact ok_root_4_11_7_b3_b26
            · exact ok_root_4_11_7_b3_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1455)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1454)
            · exact ok_root_4_11_7_b3_b28
            · exact ok_root_4_11_7_b3_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1487)
            · exact ok_root_4_11_7_b3_b30
            · exact ok_root_4_11_7_b3_b31

theorem ok_root_4_11_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.l.v) T1_9.l T2_0.l T3_4.r T4_11.l T5_7.l suffix1488 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.l.v) T1_9.l T2_0.l T3_4.r T4_11.l T5_7.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_4_11_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.r.v) T1_9.l T2_0.l T3_4.r T4_11.l T5_7.r suffix1490 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_4.r.v).add T4_11.l.v).add T5_7.r.v) T1_9.l T2_0.l T3_4.r T4_11.l T5_7.r ([0, 9, 2480016946824877826, 3011213227774874374, 0, 9, 9, 3529275945409426618, 1967, 9, 9, 3970461909541843598, 1967, 9, 9, 1967, 1967, 9, 9, 3925778392643682582, 1967, 9, 2146715149509425234, 3145898643353908338, 2281339018257889274, 9, 9, 3825564496252858670, 2251, 9, 1007978414346922266, 2614923514564924222, 2251, 9, 9, 3353030566964457478, 1967, 9, 3510858129371484166, 0, 9, 9, 4411630290078134382, 3979302043158729422, 9, 9, 9, 4438423292502970606, 9, 9, 4123611553136844806, 1967, 9, 1, 4150466330092904454, 9, 9, 4077502485105299462, 3636000067439030830, 9, 4212021517770092550, 9, 3573390178308014086, 2929261700574953718, 3442329010882215974, 2876545760864202782, 0, 9, 9, 3039374516584284934, 1823930309760870050, 9, 3638010674948284422, 2688481624145248806, 2400418485932708622, 1107885118624102258, 1850522047143572618, 9, 1705654792549721006, 8004209779255554, 9, 1191787039068448162, 7951580213590346, 0, 9, 1, 3381262108738322438, 3628366163468525574, 2498486239884710614, 2038015168488022958, 1335584436489254834, 2109482486789567222, 1316989487795926714, 1838607326064407722, 6671790691956202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_00
