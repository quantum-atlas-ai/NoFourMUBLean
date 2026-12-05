import MUB6Joint.FirstArithmetic.Parts.Slab03_11.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix753 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix754 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix754 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([0, 21, 8222811628786662, 21, 8432775802079258] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_2_4_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_11.l suffix760 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_11.l ([0, 21, 7717555500378386, 21, 21, 21, 7321748913874978, 21, 21, 21, 21, 7621452318295346] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_2_4_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_11.r suffix772 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_4.l T5_11.r ([0, 7832290937539090, 21, 6689160301022114, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 21, 13, 21, 21, 21, 7665234576636666, 13, 13, 13, 13, 13, 13, 13, 13, 250402775317646042, 21, 7444632323328562, 7524205014018938, 13, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_2_4_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_11.l suffix807 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_11.l ([0, 8487213413713322, 8698645581072106, 8276082049262294, 0, 585467888485827342, 738546355132392714, 2004101297918730926, 747007974352003078, 810084980273955414, 2345952485797003270, 21, 8822238032742298, 17, 17, 21, 8215076340794930, 1418360239260049414, 1328561303041319310, 13, 13, 17, 21, 314724206624199646, 1598716069421268998, 1508678371392487430, 17, 8513245344073946, 17, 17, 8099477557069426, 0, 21, 21, 17, 17, 21, 21, 234186173732250182, 315251181311435962, 21, 21, 17, 17, 21, 21, 21, 8495765623498706, 21, 17, 21, 21, 693553877266563198, 711568447213638310, 21, 17, 21, 21, 17, 8883562909029746, 882703484853043550, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 846095962808557574, 8707469401629534, 1778718299783495686] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_4_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_11.r suffix889 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.l T4_4.r T5_11.r ([0, 99079033213044866, 0, 13, 13, 2058144553274459242, 13, 1044219383927637194, 13, 2382403958415663342, 2445419177072403334, 72057556541544698, 387309504406395402, 17, 17, 8408882025154514, 179730565762275674, 1427640623251653638, 1571755871079192098, 13, 13, 13, 13, 13, 13, 13, 13, 13, 539851411081983410, 13, 1625799402659148294, 1724878637049951250, 1088947516261812386, 1814949804164416142, 2318930809657615826, 8865436528896562, 17, 0, 8470025179290202, 8725326314511202, 17, 17, 7915605543012818, 8144526997494506, 486388121325299434, 738589768791283882, 21, 8346708229012450, 17, 17, 21, 7840667028839322, 8671931935922530, 8953672789039850, 8734380726106346, 13, 17, 17, 8232814965717018, 8444170037451074, 801640559650673834, 963770197414598258, 21, 17, 17, 21, 21, 18014130476758818, 450148459245213850, 8874782360132450, 0, 17, 17, 17, 17, 2103179747035399174, 2148215854659167714, 17, 17, 17, 17, 17, 17, 17, 1589769320920938458, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1968071569000372202, 1246775815066014302, 13, 2390979712463937542, 126100693600908466, 1390837685517555530, 2022115234219176366, 2508345792704549962] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_2_4_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_11.l suffix996 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_11.l ([0, 21, 21, 6609369054217914, 4898908131455990, 21, 21, 21, 6926879606899302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_2_4_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_11.r suffix1005 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_4.l T5_11.r ([0, 5949919733189146, 59540752050072498, 0, 21, 6442647045982898, 6592575789967082, 691, 21, 5083617149585978, 157634602627712114, 691, 21, 21, 6750055178152330, 6899811845786250, 21, 21, 5628352272877770, 5712176897518090, 13, 13, 13, 13, 21, 13, 942496968995553854, 13, 21, 13, 21, 7243461095487690, 21, 21, 6064459300292194, 6126358158747570, 0, 13, 13, 664619592203606450, 13, 5259890903223146, 230901838487977030, 691, 663, 6820535364357134, 7075836600237254, 7155164528941978, 7551306147667142, 5975999298145282, 6231309128125638, 5941175640337226, 6328546919013534, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 6196408697649866, 13, 258556755540883682, 592157379026803154, 17, 17, 0, 17, 17, 1756411091198489898, 1792440102722258498, 17, 17, 21, 17, 698082685547931570, 689058143030356186, 17, 17, 1792625341104701934, 1837476997264245502, 17, 21, 914898106437608850, 833675322772596362, 17, 0, 17, 17, 1810454797349267266, 975, 17, 17, 17, 17, 17, 17, 589979281789282850, 328771044432849898, 17, 17, 17, 17, 17, 13, 1900527795530572834, 2045170791541319114, 17, 17, 17, 17, 17, 5066480807607138, 707478257218774946, 788842417968978138, 17, 17, 17, 17, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 7119456431049742, 7401128749341910, 21, 21, 6336420014140410, 6609291927661766, 21, 21, 21, 6732123781352654, 7348601760529146, 7612724875926474, 21, 6600822734289570, 6847362253568898, 21, 21, 6917249944935410, 5575575488416050, 4731807847074666, 718126227412878506, 13, 1396212640725166186, 1387768391868973766, 2072069244162680146, 7031874125096842, 259075724944922834, 86874303493694922, 798007947082667914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_2_4_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_4.r T5_11.l suffix1179 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.l T3_2.r T4_4.r T5_11.l ([0, 620066089370529798, 0, 1551862774507503622, 1353766551713021958, 1, 2127100612632023046, 7277726862647750, 7260434925388798, 1, 1867800697138298886, 816631908996190334, 564140453930512822, 2425041308280197126, 1, 1, 314051306435428590, 1, 1096436628548870150, 2255013078496911366, 1784932594286227462, 7787019408098322, 0, 21, 21, 629473098955759622, 8407934285775038, 21, 21, 1470356863449403398, 1114414412538957830, 21, 21, 21, 683, 21, 21, 321824566662767930, 21, 21, 1, 891061247398920198, 21, 1578892937371123718, 21, 21, 8241105373004734, 21, 583614883621061310, 1, 0, 1, 2480689764092026886, 1, 2839899672392196102, 1778189228852297734, 1463579584248545286, 1, 3129453730830172166, 2245476740584648710, 2137451913639292934, 3317667711004090374, 1, 1, 1751459104722108422, 1, 2164747332579540998, 447785125547315702, 2506597987378855942, 1660213302050865158, 287297259792056326, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_2_4_11_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l suffix1252 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l ([0, 691, 691, 2840499364406018054, 3057169803469807622, 1384288835700490246, 691, 3172621622790922246, 691, 683, 691, 683, 687, 691, 691, 699, 691, 13, 13, 1, 13, 2298818657714692102, 2352844905108774918, 3155038881370202118, 584196914825597846, 836424881792472474, 2012281777796915206, 2021562076388594014, 772063870848720934, 1051410192342860606, 2470517942335250438, 2524693590141575174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_2_4_11_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r suffix1284 = some suffix1317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r ([0, 691, 1949038288065755178, 3048268165492966166, 2949109516795569602, 691, 663, 691, 663, 691, 818837092317813506, 691, 2139042461015103482, 691, 663, 691, 663, 13, 13, 13, 13, 13, 13, 3389428861322616838, 13, 13, 13, 2120676452126282702, 13, 1290329670420247922, 1506801519176292122, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix1317
  | decide +kernel

theorem ok_root_2_4_11_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l suffix1317 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l ([0, 1, 3728196462763483142, 3853245596121571334, 3147196557903036422, 3418046312885428230, 1, 3971759754470154246, 3389330476784967686, 699, 4024812943717294086, 1, 1, 3093444402376605702, 1, 3290586283866169350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_2_4_11_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r suffix1333 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r ([0, 3683266126585635358, 3462492897626678402, 4222813752978259974, 4259133009466319302, 4367201241880084486, 4394429693380821350, 3282876802667127614, 3120562407933756858, 3836678265294963278, 3575311174412706962, 695, 695, 4430502136293842950, 4331607825217339942, 13, 13, 3745494062272921606, 4070105482266058758, 3274116650601468030, 3229080628222137102, 3818866791616364550, 3837066053663281582, 3520560526320427014, 3890414839617351686, 3862947935815516166, 4196632448434896902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_2_4_11_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l suffix1360 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l ([0, 2792238902272381070, 2828267956619932214, 1, 3716435478618255366, 17, 3967677906258874382, 1666338789858382750, 691, 3000204353869451270, 699, 2359892694000800914, 2368900056254346658, 3341677112070008998, 3323662910818349630, 1, 2883077000818688006, 1, 3224584732854296742, 1811263957276008726, 1774998125306544614, 1, 2955868600254341126, 2449965485696688846, 3315219331690594310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_2_4_11_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r suffix1385 = some suffix1418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r ([0, 691, 663, 699, 663, 17, 3134512516083524946, 4039735688947986734, 4255908702578766302, 691, 663, 691, 663, 2386914634967680642, 675, 3359691905124545382, 699, 3090023308274360326, 3144444924214518294, 3609005130837532678, 3933361524459692038, 3269620935042867654, 3386714812873695870, 3824267109822259206, 4112383462938697734, 1747818867815072462, 691, 691, 691, 2485994514433836014, 2540038031908250818, 3526572181220360198, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1418
  | decide +kernel

theorem ok_root_2_4_11_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l suffix1418 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l ([0, 1, 1, 3861249423303643142, 1, 4058470697196351494, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_2_4_11_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r suffix1425 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r ([0, 4311776957695983622, 4609217074545016982, 4609753318207234190, 4409919039878795270, 4608147946418131118, 695, 695, 4456445801256624134, 4609805837167952150, 4427519687453642758, 4607769414148108574, 4509582716432576518, 4608785173384900870, 1, 4123119033193078790, 4203312661693693958, 3690632457312370694, 4006078318491959302, 1, 4213648035904749574, 3851873278245822470, 4140068718873280518, 4248832090770440198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_2_4_11_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l suffix1449 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l ([0, 683, 683, 683, 683, 683, 691, 683, 699, 21, 7242262607326042, 683, 683, 21, 6459101699361578, 683, 683, 7594927073441554, 7753522771089506, 657208884956074326, 909322502587798602, 6618381307815298, 6715455872898850, 1344794271829032966, 987, 21, 7506648143444482, 8311740052338106, 8514359047231378, 21, 6793959050414466, 286439288887116826, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_2_4_11_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r suffix1482 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r ([0, 691, 8118447779257606, 987, 1044834774914489090, 691, 671, 691, 671, 7471149769202742, 7779214611160358, 703, 350980936499731702, 6661617757834262, 6969695467912462, 703, 671, 134061209149249946, 683491300904802866, 1183998004433000074, 1517132177421113362, 6953310825560234, 430581886146845146, 691, 691, 7709172829567722, 215050745991404418, 584790169522018562, 999042006833437130, 6961307945982594, 7234235702377346, 703, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_2_4_11_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l suffix1515 = some suffix1547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l ([0, 683, 687, 3539334588094791686, 3756000174030168254, 991, 687, 3673470171297349638, 3989012518833618950, 683, 683, 3274114413533225070, 687, 683, 683, 3529565574410362886, 687, 2453959386642817030, 2472475651593654430, 1, 3390945357953564678, 2759170049714348038, 987, 3502598092939452422, 1589769764892037358, 1634805932477461398, 17, 17, 2074886781280067590, 683, 3137779800448385030, 991] ++ tail) = some tail from by
      intro tail
      rfl) suffix1547
  | decide +kernel

theorem ok_root_2_4_11_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r suffix1547 = some suffix1580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r ([0, 687, 2571554270642747298, 3611885157408686934, 3381981742798079402, 687, 695, 4512023991340597254, 4196860227101762366, 687, 1859985315365108202, 687, 3021913486173194066, 687, 671, 687, 695, 2490490126984385342, 2535526114328155490, 3445252654841647462, 3364187921384665998, 987, 695, 3755164992930316294, 4170147502547161094, 1733885218323969498, 1904801964097542050, 17, 17, 703, 983, 987, 987] ++ tail) = some tail from by
      intro tail
      rfl) suffix1580
  | decide +kernel

theorem ok_root_2_4_11_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l suffix1580 = some suffix1606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l ([0, 806652406454527794, 599302397699508378, 1991160200068411966, 699, 1630309391527048858, 1639316779567155098, 2594079299451155222, 2576065123994449042, 21, 32332432198200042, 1158389929981564514, 699, 932418643838192026, 1864812690400458226, 1792535331475773202, 978427587642729722, 852225973718689298, 2064094001734541318, 699, 1630618053713020306, 2612455351469711766, 240030840109295810, 1253604140842648594, 703, 1811175060042867962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1606
  | decide +kernel

theorem ok_root_2_4_11_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r suffix1606 = some suffix1639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r ([0, 691, 675, 691, 691, 1603288171383883914, 1522223601320143274, 2585072529164064202, 675, 5487005150432262, 5817098837667102, 699, 671, 779217289238637234, 554019947611933718, 1711373970045888602, 675, 672047276697610058, 465045039924852954, 691, 691, 1585441594828539506, 1504298010360342386, 2666252591400657486, 975, 23902377762531842, 6152153857661738, 703, 983, 905837666767923410, 761749159028459994, 1739003374493345274, 983] ++ tail) = some tail from by
      intro tail
      rfl) suffix1639
  | decide +kernel

theorem ok_root_2_4_11_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l suffix1639 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l ([0, 3316216571058606086, 699, 1, 4105032591456964614, 3626027835522330630, 3931797612578934790, 4230227109168517126, 2703374375993569358, 699, 3726650453093855238, 703, 3062831081032962494, 3152551264219189958, 4274923696268619782, 1, 699, 1, 3432950209031421958, 2524093872161030150, 703, 1, 991, 2910497039126020102, 2982260135963664486, 3636139510953869318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_2_4_11_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r suffix1665 = some suffix1698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r ([0, 695, 679, 4555542130188111878, 4609902199196754390, 4111792218409038110, 679, 4608415119774847006, 4608617609832894910, 699, 671, 703, 679, 3170539480297321586, 679, 4608058075486425278, 679, 699, 695, 3853227789991895046, 4204790301721346054, 3653437698060378118, 699, 3969476638058012678, 4266749569366605830, 703, 983, 991, 983, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix1698
  | decide +kernel

theorem ok_root_2_4_11_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l suffix1698 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l ([1822246784363503622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_2_4_11_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r suffix1699 = some suffix1700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r ([2353407880470393534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1700
  | decide +kernel

theorem ok_root_2_4_11_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l suffix1700 = some suffix1701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l ([2732289592930271238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1701
  | decide +kernel

theorem ok_root_2_4_11_b7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r suffix1701 = some suffix1702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r ([3182782042103431174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1702
  | decide +kernel

theorem ok_root_2_4_11_b7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l suffix1702 = some suffix1703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l ([2514683439464988678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1703
  | decide +kernel

theorem ok_root_2_4_11_b7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r suffix1703 = some suffix1704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r ([3126465710768988198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1704
  | decide +kernel

theorem ok_root_2_4_11_b7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l suffix1704 = some suffix1704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1704
  | decide +kernel

theorem ok_root_2_4_11_b7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r suffix1704 = some suffix1705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r ([3451915615627517958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1705
  | decide +kernel

theorem ok_root_2_4_11_b7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l suffix1705 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l ([359381972327895286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_2_4_11_b7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r suffix1706 = some suffix1707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r ([1534262647451555082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1707
  | decide +kernel

theorem ok_root_2_4_11_b7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l suffix1707 = some suffix1708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l ([2480540849890582534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1708
  | decide +kernel

theorem ok_root_2_4_11_b7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r suffix1708 = some suffix1709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r ([3084366818572242998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1709
  | decide +kernel

theorem ok_root_2_4_11_b7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l suffix1709 = some suffix1710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l ([1650247381399617670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1710
  | decide +kernel

theorem ok_root_2_4_11_b7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r suffix1710 = some suffix1735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r ([0, 1041980686871319770, 1208851461639894610, 2199845672814374918, 2263115986507018918, 1757168247181378682, 1748135054784034114, 2721088143969787958, 2820088703510040750, 357653059289503706, 375852441855334634, 1191144566053762066, 1353476522379318762, 1005419047620065258, 1856691379688039414, 1811664561758885066, 13, 2407477405343264774, 13, 2018892413053277014, 2748870809569230854, 2865912138802073606, 1614887748605317838, 1777052321457378514, 2028365624849412830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1735
  | decide +kernel

theorem ok_root_2_4_11_b7_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l suffix1735 = some suffix1736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l ([2902862897117609990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1736
  | decide +kernel

theorem ok_root_2_4_11_b7_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r suffix1736 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r ([0, 3119045209356468230, 3308425581540519942, 1, 3718472383641903110, 3334373150285447174, 3519003482043908102, 3807743579982135302, 2542734309245652998, 2551944110311215582, 3335604594185338886, 3547564429758083078, 2919883767341907974, 3072971490083041286, 3474415386351173638, 3681634011946885126, 1, 3155452848201117702, 1, 3325788743202275334, 2579009611441139718, 2579053677490737630, 1, 3290877144049545222, 2848389479428808710, 2947495506253123590, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_2_4_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_3.l T2_11.l T3_2.r T4_4.r T5_11.r suffix1251 = some suffix1763 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_11.l T3_2.r T4_4.r T5_11.r suffix1252 = some suffix1763
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1698)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1449)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1360)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1317)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1284)
            · exact ok_root_2_4_11_b7_b0
            · exact ok_root_2_4_11_b7_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1333)
            · exact ok_root_2_4_11_b7_b2
            · exact ok_root_2_4_11_b7_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1418)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1385)
            · exact ok_root_2_4_11_b7_b4
            · exact ok_root_2_4_11_b7_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
            · exact ok_root_2_4_11_b7_b6
            · exact ok_root_2_4_11_b7_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1580)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1515)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1482)
            · exact ok_root_2_4_11_b7_b8
            · exact ok_root_2_4_11_b7_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1547)
            · exact ok_root_2_4_11_b7_b10
            · exact ok_root_2_4_11_b7_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1639)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1606)
            · exact ok_root_2_4_11_b7_b12
            · exact ok_root_2_4_11_b7_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1665)
            · exact ok_root_2_4_11_b7_b14
            · exact ok_root_2_4_11_b7_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1705)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1702)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1700)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1699)
            · exact ok_root_2_4_11_b7_b16
            · exact ok_root_2_4_11_b7_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1701)
            · exact ok_root_2_4_11_b7_b18
            · exact ok_root_2_4_11_b7_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1704)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1703)
            · exact ok_root_2_4_11_b7_b20
            · exact ok_root_2_4_11_b7_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1704)
            · exact ok_root_2_4_11_b7_b22
            · exact ok_root_2_4_11_b7_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1709)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1707)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1706)
            · exact ok_root_2_4_11_b7_b24
            · exact ok_root_2_4_11_b7_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1708)
            · exact ok_root_2_4_11_b7_b26
            · exact ok_root_2_4_11_b7_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1735)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1710)
            · exact ok_root_2_4_11_b7_b28
            · exact ok_root_2_4_11_b7_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1736)
            · exact ok_root_2_4_11_b7_b30
            · exact ok_root_2_4_11_b7_b31

theorem ok_root_2_4_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_11.l suffix1763 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_11.l ([178756650524871162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_2_4_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_11.r suffix1764 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_4.l T5_11.r ([786316259284229538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_2_4_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_11.l suffix1765 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_11.l ([0, 17, 8556736602008106, 17, 21, 0, 21, 21, 17, 17, 21, 21, 21, 21, 17, 17, 21, 21, 21, 17, 21, 17, 21, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 8415209695218362, 17, 1125896495222311058, 21, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

theorem ok_root_2_4_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_11.r suffix1813 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.l T4_4.r T5_11.r ([0, 8944004969208690, 17, 0, 21, 5, 17, 17, 21, 21, 8231745443781306, 8451870813608930, 17, 5, 21, 21, 8187730677193862, 17, 5, 21, 5, 8487455212976402, 179668315713575442, 21, 5, 8864934914260142, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1850977172094245338, 17, 8670433764056078, 1481681075918625274, 2022113245631953730, 8900631393826810, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_2_4_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_11.l suffix1874 = some suffix1876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_11.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1876
  | decide +kernel

theorem ok_root_2_4_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_11.r suffix1876 = some suffix1880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_3.l T2_11.r T3_2.r T4_4.l T5_11.r ([0, 21, 7127741591194514, 6195330519190450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1880
  | decide +kernel

theorem ok_root_2_4_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_4.r T5_11.l suffix1880 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_3.l T2_11.r T3_2.r T4_4.r T5_11.l ([0, 21, 0, 21, 21, 21, 21, 21, 21, 21, 9, 21, 21, 21, 21, 837665913932963958, 0, 414319019524079622, 333263489854391198, 17, 2796732059511824422, 1479864216292954550, 1218664311307645758, 3083664471557754886, 368526404656325938, 8476182187829138, 17, 17, 916738366780303082, 2588171214898782894, 729581743246250286, 17, 1309230323877077198, 2777491418554368006, 134903939216225394, 17, 953190608918938778, 2408437678595743750, 7029706015360658, 2047704582685761798, 7957504094792210, 1134788367034902242, 1930672058092807538, 21, 1832417624170184710, 1652545571154277030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_2_4_11_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.l T5_11.r.l suffix1927 = some suffix1955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.l T5_11.r.l ([0, 21, 21, 683, 683, 21, 21, 6634276764355042, 683, 21, 21, 21, 7532018557525070, 21, 21, 6766320978275374, 21, 21, 7875796635719786, 8021150957623730, 9, 21, 7101363256551314, 7207173793585410, 21, 7770157519092434, 9, 7092515304757882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1955
  | decide +kernel

theorem ok_root_2_4_11_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.l T5_11.r.r suffix1955 = some suffix1979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.l T5_11.r.r ([0, 7347764158495878, 7594217778568502, 8003081392970942, 8399154300632574, 6722967133588606, 6969429331025190, 703, 671, 7760922874068286, 8082194732064310, 21, 6986454963219750, 7294541267435030, 21, 206294003686054570, 647611479339571970, 21, 7172242186648582, 7418541724998242, 277845736803015490, 34972259651165114, 7268660284988282, 7523974372154470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1979
  | decide +kernel

theorem ok_root_2_4_11_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.r T5_11.r.l suffix1979 = some suffix2012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.r T5_11.r.l ([0, 683, 683, 707, 707, 683, 683, 3291265168778952710, 703, 725075665838274442, 707, 2220271126928000402, 707, 574570459885127914, 703, 2525323130036626530, 707, 738589225473381366, 900648610285229674, 17, 17, 1043711820685345310, 683, 2822804646309609478, 707, 107953053356791514, 603014837416499394, 17, 17, 692105250711135770, 332107938137503722, 2309859958785794054, 2202257704771465718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2012
  | decide +kernel

theorem ok_root_2_4_11_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.r T5_11.r.r suffix2012 = some suffix2045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.l T4_4.r.r T5_11.r.r ([0, 703, 1220473962694335502, 707, 2580560482625419546, 703, 671, 703, 711, 306207591199939982, 855444641279909230, 2247292887543433766, 2220272255194594010, 703, 711, 707, 711, 1229138643583506490, 1481199433352747338, 17, 17, 703, 983, 995, 711, 963135715703527890, 5, 17, 17, 557389340209060274, 980710189629971082, 707, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix2045
  | decide +kernel

theorem ok_root_2_4_11_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.l T5_11.r.l suffix2045 = some suffix2052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.l T5_11.r.l ([0, 21, 681258963641780458, 438011996183890538, 1225468737800251706, 213025442962254794, 564659028280043546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2052
  | decide +kernel

theorem ok_root_2_4_11_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.l T5_11.r.r suffix2052 = some suffix2075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.l T5_11.r.r ([0, 5904638995655814, 6159905855057214, 86793038417849430, 6115582069296630, 338277856228772870, 95154042663087422, 1067763740623653498, 833585527891725334, 5992024735763758, 6317737547984422, 707801174335966146, 455678923248799022, 21, 6415576860556266, 330560135003965826, 6556499476527938, 257706468778060650, 1131351504534259818, 969274969384495506, 51442287884901154, 6652848276806710, 555194346288532258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2075
  | decide +kernel

theorem ok_root_2_4_11_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.r T5_11.r.l suffix2075 = some suffix2101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.r T5_11.r.l ([0, 1820888734173975850, 703, 3483358397829050542, 703, 2324548562449847586, 2279301520073012834, 3590464024849805678, 3680368891495461542, 1361635904211191802, 1158965210785524138, 2758234877524587666, 1894471737344066770, 1748175822615742634, 13, 1785476904911020742, 703, 3065000223410855942, 991, 2189872720352060450, 3460287556165025798, 9, 1159494209021462306, 2623629370314678534, 2587697484937273918, 2829774559138816758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2101
  | decide +kernel

theorem ok_root_2_4_11_b15_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.r T5_11.r.r suffix2101 = some suffix2134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_11.r.l T3_2.r.r T4_4.r.r T5_11.r.r ([0, 703, 671, 703, 703, 2216084033881946066, 703, 3797409705005495306, 679, 703, 703, 703, 703, 1612997533769673242, 1414865581393726458, 2955447681137375034, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 601541140809833146, 703, 703, 1559505189270857674, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix2134
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_11
