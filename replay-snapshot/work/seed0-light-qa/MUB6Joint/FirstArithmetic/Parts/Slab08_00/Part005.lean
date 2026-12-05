import MUB6Joint.FirstArithmetic.Parts.Slab08_00.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_6_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_0.l T3_8.r T4_6.r T5_8.r suffix4826 = some suffix4827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_0.l T3_8.r T4_6.r T5_8.r ([1796272152097569178] ++ tail) = some tail from by
      intro tail
      rfl) suffix4827
  | decide +kernel

theorem ok_root_8_6_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.l T4_6.l T5_8.l suffix4827 = some suffix4850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.l T4_6.l T5_8.l ([0, 1, 3466610833532039174, 2832224659736059910, 2508061088838742022, 3980500706517417990, 3556656240013345542, 3485782338232025318, 3012288032891700174, 1, 2399386747149959174, 3102405711223373830, 2985425572984913926, 3245848203352858630, 3128384395912368134, 4115094681831677958, 4168846721913401630, 3980624653787717638, 3827122905476960646, 2776963841566408710, 1, 3327058244427481094, 3317878886106677254] ++ tail) = some tail from by
      intro tail
      rfl) suffix4850
  | decide +kernel

theorem ok_root_8_6_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.l T4_6.l T5_8.r suffix4850 = some suffix4860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_0.r T3_8.l T4_6.l T5_8.r ([0, 2128909605382042706, 2624270379676116618, 2048043472223506438, 2687747385771737790, 2713340047158932286, 3101168154793244066, 2614332259778768902, 3407632901485080582, 2875486797040940290] ++ tail) = some tail from by
      intro tail
      rfl) suffix4860
  | decide +kernel

theorem ok_root_8_6_8_b26_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.l suffix4861 = some suffix4894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.l ([0, 17, 1688847027542541262, 17, 8785666177624394, 17, 17, 17, 17, 1, 1914001300142063622, 17, 126099614877640146, 17, 17, 17, 17, 2543837567563653126, 1985452288071487494, 260848014026401442, 8082832608848066, 17, 2571552210046092246, 17, 378300676882958826, 1, 2300093261477683206, 738150531295167150, 8426542613103666, 17, 2688409157465128966, 17, 657524361688425938] ++ tail) = some tail from by
      intro tail
      rfl) suffix4894
  | decide +kernel

theorem ok_root_8_6_8_b26_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.r suffix4894 = some suffix4927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.r ([0, 1125896142424278474, 873113394397583474, 8301391762565762, 21, 1914025613348530058, 1796289745239116042, 261205885217442674, 8783849977138390, 1427638250413023550, 792629694111015702, 8548121090860970, 21, 2040127150943224874, 1733881526185067962, 17, 8995459349400098, 1543276180025635970, 1335547042117711778, 7567604565727818, 21, 2157131868199630346, 1930883162124425402, 8635444835945418, 8080707367771374, 1259805113690525702, 1106277407007961198, 7805628108547778, 7374022801909914, 1522002722318491654, 2019, 747595516542571366, 2019] ++ tail) = some tail from by
      intro tail
      rfl) suffix4927
  | decide +kernel

theorem ok_root_8_6_8_b26_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.l suffix4927 = some suffix4928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.l ([8926729915869090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4928
  | decide +kernel

theorem ok_root_8_6_8_b26_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.r suffix4928 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.r ([8143423041620210] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_8_6_8_b26_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.l suffix4929 = some suffix4946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4946
  | decide +kernel

theorem ok_root_8_6_8_b26_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.r suffix4946 = some suffix4976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.r ([0, 17, 2237598528205588826, 17, 765607922831969470, 17, 17, 17, 2274102314809313090, 17, 17, 17, 17, 17, 2643327114251995122, 2408453838708738354, 882702349701958650, 423334333226044966, 17, 2660725786635585906, 17, 1364586329188453678, 2019, 2019, 2019, 2019, 17, 2787187216493602706, 17, 1436644516552059554] ++ tail) = some tail from by
      intro tail
      rfl) suffix4976
  | decide +kernel

theorem ok_root_8_6_8_b26_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.l suffix4976 = some suffix4977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4977
  | decide +kernel

theorem ok_root_8_6_8_b26_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.r suffix4977 = some suffix4978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.r ([8890626773027354] ++ tail) = some tail from by
      intro tail
      rfl) suffix4978
  | decide +kernel

theorem ok_root_8_6_8_b26_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.l suffix4978 = some suffix4979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.l ([1517544396396863494] ++ tail) = some tail from by
      intro tail
      rfl) suffix4979
  | decide +kernel

theorem ok_root_8_6_8_b26_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.r suffix4979 = some suffix5011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.r ([0, 1922515918820745222, 1436328877044301830, 8997220805518334, 21, 2247293365736513830, 1968069523413508694, 17, 360285550933190402, 1, 1985276034262933510, 594474188040614134, 21, 2463114836864503814, 2256142278828412934, 17, 783624337269503010, 2236770051101384710, 1912361001117261830, 8232900933616142, 7673610368222458, 1836692451329835014, 2019, 869193411677458570, 8749946638414230, 1, 935868665441959942, 107224003925114886, 1, 2516379621018599430, 1062778274839277574, 396315637150879934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5011
  | decide +kernel

theorem ok_root_8_6_8_b26_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.l suffix5011 = some suffix5012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.l ([8997541930280122] ++ tail) = some tail from by
      intro tail
      rfl) suffix5012
  | decide +kernel

theorem ok_root_8_6_8_b26_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.r suffix5012 = some suffix5040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.r ([0, 21, 21, 21, 17, 21, 17, 21, 21, 21, 17, 21, 21, 21, 21, 21, 21, 8214603701455018, 21, 21, 21, 21, 21, 21, 8575630640674306, 8179368401938282, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5040
  | decide +kernel

theorem ok_root_8_6_8_b26_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.l suffix5040 = some suffix5041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.l ([2103178992492634606] ++ tail) = some tail from by
      intro tail
      rfl) suffix5041
  | decide +kernel

theorem ok_root_8_6_8_b26_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.r suffix5041 = some suffix5071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.r ([0, 17, 2391407467177288834, 17, 17, 17, 17, 17, 17, 2571552062542877182, 17, 17, 17, 17, 2940847424632103062, 1634802841634099430, 2019, 2019, 17, 3048932617418310762, 17, 1598774649168128002, 2940311558935179270, 2877374963991453702, 1625797759263617694, 1274516576251138982, 17, 3193048493200093590, 17, 1832962319937254762] ++ tail) = some tail from by
      intro tail
      rfl) suffix5071
  | decide +kernel

theorem ok_root_8_6_8_b26_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.l suffix5071 = some suffix5072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5072
  | decide +kernel

theorem ok_root_8_6_8_b26_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.r suffix5072 = some suffix5098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.r ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 8521681112320602, 17, 21, 17, 17, 17, 17, 17, 8865107267123202, 17, 21, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5098
  | decide +kernel

theorem ok_root_8_6_8_b26_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.l suffix5098 = some suffix5099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.l ([1995013992928923654] ++ tail) = some tail from by
      intro tail
      rfl) suffix5099
  | decide +kernel

theorem ok_root_8_6_8_b26_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.r suffix5099 = some suffix5120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.l.r ([0, 5, 69484268820101658, 2641644143226385850, 2307919846299400234, 439789988099980082, 61047162301054262, 2379548803171241990, 2036826034006913710, 294840636898915810, 6187490238707722, 2019, 2019, 2019, 2019, 5, 1289809675775883770, 3252771990829789310, 2829164649654514662, 1087043161923786290, 870412296248096866] ++ tail) = some tail from by
      intro tail
      rfl) suffix5120
  | decide +kernel

theorem ok_root_8_6_8_b26_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.l suffix5120 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.l ([189027364744546026] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

theorem ok_root_8_6_8_b26_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.r suffix5121 = some suffix5137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.l.r ([0, 21, 21, 7400869086391462, 21, 6935329674783194, 21, 21, 7489156979002002, 7189690657106770, 21, 21, 6398337544084878, 60785396911446650, 6416291035536242, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5137
  | decide +kernel

theorem ok_root_8_6_8_b26_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.l suffix5137 = some suffix5165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.l ([0, 3719970672293085942, 3638843365743686770, 9, 1454141743064148482, 17, 17, 17, 17, 3548438699393630214, 3575530073272426502, 17, 1391610997036123658, 17, 17, 17, 17, 3538072107151144218, 9, 9, 9, 9, 1, 3844414266814636038, 1867766184798758258, 4359218383894175750, 4611375243769217102, 2292013953261291218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5165
  | decide +kernel

theorem ok_root_8_6_8_b26_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.r suffix5165 = some suffix5198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.l.r ([0, 3228381648327792410, 2741161658598963482, 972168020710394918, 287531924283219814, 3237494401297533042, 2912632696224754034, 1625795991110569102, 1319427152259427998, 2019, 2019, 2019, 2019, 2019, 2019, 2019, 2019, 3443038413882652354, 3037291767515838642, 1641916441935780522, 1272260117282036918, 3935077404862019610, 3344432901960128898, 9, 1750573045735898486, 2019, 2019, 2019, 2019, 3332634372455800906, 2023, 2023, 2023] ++ tail) = some tail from by
      intro tail
      rfl) suffix5198
  | decide +kernel

theorem ok_root_8_6_8_b26_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.l suffix5198 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.l ([1238365317712111650] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_8_6_8_b26_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.r suffix5199 = some suffix5225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.l.r ([0, 8108477531082206, 7760594214850118, 21, 9, 35621471219372030, 8205630336748434, 7831332858457158, 7814294592818222, 21, 17, 8705891073240510, 17, 8064412092927302, 9, 169195821407174254, 9, 9, 25556666030992290, 7119497189092486, 9, 21, 476659095469034566, 8073215757422126, 9, 7708556390616462] ++ tail) = some tail from by
      intro tail
      rfl) suffix5225
  | decide +kernel

theorem ok_root_8_6_8_b26_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.l suffix5225 = some suffix5226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.l ([2084224141889978374] ++ tail) = some tail from by
      intro tail
      rfl) suffix5226
  | decide +kernel

theorem ok_root_8_6_8_b26_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.r suffix5226 = some suffix5252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.l.r ([0, 1, 2316489359830888454, 871556476863873654, 177553533689787302, 2019, 2019, 2019, 2019, 1, 1, 853454118329909326, 1, 2749696451891232774, 1552487954299543558, 962349303460651014, 1, 1162825902878798938, 1, 3045531444835667974, 1560185006833132174, 1023614536486761390, 1, 1, 1, 1586977907201957958] ++ tail) = some tail from by
      intro tail
      rfl) suffix5252
  | decide +kernel

theorem ok_root_8_6_8_b26_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.l suffix5252 = some suffix5253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.l ([18014369730454166] ++ tail) = some tail from by
      intro tail
      rfl) suffix5253
  | decide +kernel

theorem ok_root_8_6_8_b26_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.r suffix5253 = some suffix5276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.l.r ([0, 7093994842826642, 21, 21, 7674253438601250, 7330759327336770, 21, 21, 358559535832409354, 21, 21, 170046068234896666, 7577462801999522, 21, 21, 21, 475222116579936162, 6504682003196146, 21, 618739171118876162, 844658024174912786, 457040593041057306, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5276
  | decide +kernel

theorem ok_root_8_6_8_b26_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.l suffix5276 = some suffix5277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.l ([2625359449247580166] ++ tail) = some tail from by
      intro tail
      rfl) suffix5277
  | decide +kernel

theorem ok_root_8_6_8_b26_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.r suffix5277 = some suffix5310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.l.r ([0, 2019, 2019, 2019, 2019, 2019, 2019, 2019, 2019, 1, 3083551552810156038, 1796565852008361990, 2019, 3467100619067568134, 3548199952835510278, 2220272806670111310, 2019, 2019, 2019, 2019, 2019, 2023, 2023, 2023, 2019, 1, 2035, 2209714389321998342, 2019, 3592423392060940294, 2023, 2579998552320118790, 2019] ++ tail) = some tail from by
      intro tail
      rfl) suffix5310
  | decide +kernel

theorem ok_root_8_6_8_b26_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.l suffix5310 = some suffix5311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.l ([1089870264798930138] ++ tail) = some tail from by
      intro tail
      rfl) suffix5311
  | decide +kernel

theorem ok_root_8_6_8_b26_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.r suffix5311 = some suffix5344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.l.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.l.r ([0, 8443559281199338, 2019, 7924460885306074, 21, 17, 2019, 17, 8170214702803970, 8883940220523874, 2019, 8118233040464194, 7849651664890346, 801639649260402362, 2019, 17, 8363991152888458, 205806583054248018, 2019, 7533489589103306, 7260501681875794, 8971770436020634, 2019, 8109401577302930, 7787992246594574, 746273723620377882, 2019, 7700933632477410, 7392726938962346, 594369595004736826, 2019, 8320869102463370, 7951046833359442] ++ tail) = some tail from by
      intro tail
      rfl) suffix5344
  | decide +kernel

theorem ok_root_8_6_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_0.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_0.r T3_8.l T4_6.r T5_8.l suffix4860 = some suffix5344 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_0.r T3_8.l T4_6.r T5_8.l suffix4861 = some suffix5344
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5098)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4978)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4929)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4927)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4894)
            · exact ok_root_8_6_8_b26_b0
            · exact ok_root_8_6_8_b26_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4928)
            · exact ok_root_8_6_8_b26_b2
            · exact ok_root_8_6_8_b26_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4976)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4946)
            · exact ok_root_8_6_8_b26_b4
            · exact ok_root_8_6_8_b26_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4977)
            · exact ok_root_8_6_8_b26_b6
            · exact ok_root_8_6_8_b26_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5040)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5011)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4979)
            · exact ok_root_8_6_8_b26_b8
            · exact ok_root_8_6_8_b26_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5012)
            · exact ok_root_8_6_8_b26_b10
            · exact ok_root_8_6_8_b26_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5071)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5041)
            · exact ok_root_8_6_8_b26_b12
            · exact ok_root_8_6_8_b26_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5072)
            · exact ok_root_8_6_8_b26_b14
            · exact ok_root_8_6_8_b26_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5225)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5137)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5120)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5099)
            · exact ok_root_8_6_8_b26_b16
            · exact ok_root_8_6_8_b26_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5121)
            · exact ok_root_8_6_8_b26_b18
            · exact ok_root_8_6_8_b26_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5165)
            · exact ok_root_8_6_8_b26_b20
            · exact ok_root_8_6_8_b26_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5199)
            · exact ok_root_8_6_8_b26_b22
            · exact ok_root_8_6_8_b26_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5276)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5252)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5226)
            · exact ok_root_8_6_8_b26_b24
            · exact ok_root_8_6_8_b26_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5253)
            · exact ok_root_8_6_8_b26_b26
            · exact ok_root_8_6_8_b26_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5310)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5277)
            · exact ok_root_8_6_8_b26_b28
            · exact ok_root_8_6_8_b26_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5311)
            · exact ok_root_8_6_8_b26_b30
            · exact ok_root_8_6_8_b26_b31

theorem ok_root_8_6_8_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.l suffix5345 = some suffix5365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.l ([0, 21, 21, 1759772765166619122, 21, 656835060278761066, 21, 1670092199362349010, 21, 21, 21, 1840283404289227274, 21, 1015589022271010114, 21, 21, 1786548072796526306, 1741037087449315530, 7812453306755874, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5365
  | decide +kernel

theorem ok_root_8_6_8_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.r suffix5365 = some suffix5366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.r ([7582634766563754] ++ tail) = some tail from by
      intro tail
      rfl) suffix5366
  | decide +kernel

theorem ok_root_8_6_8_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.l suffix5366 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_8_6_8_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.r suffix5367 = some suffix5368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5368
  | decide +kernel

theorem ok_root_8_6_8_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.l suffix5368 = some suffix5383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.l ([0, 747250098972667230, 2165461769850415226, 576456627559640018, 17, 2281935234933639666, 530804637464153734, 1463014576124947694, 2336242313764177922, 2227760098529839378, 36024517313096934, 431514340293291302, 2606559446341568658, 1274338381267897322, 1408813051534322690] ++ tail) = some tail from by
      intro tail
      rfl) suffix5383
  | decide +kernel

theorem ok_root_8_6_8_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.r suffix5383 = some suffix5384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.r ([1237179286774843914] ++ tail) = some tail from by
      intro tail
      rfl) suffix5384
  | decide +kernel

theorem ok_root_8_6_8_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.l suffix5384 = some suffix5385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.l ([8221651852798706] ++ tail) = some tail from by
      intro tail
      rfl) suffix5385
  | decide +kernel

theorem ok_root_8_6_8_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.r suffix5385 = some suffix5386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5386
  | decide +kernel

theorem ok_root_8_6_8_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.l suffix5386 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.l ([0, 1035279094782329382, 21, 21, 1643791882244555742, 21, 21, 9, 21, 9, 351278318018913650, 9, 1344660488120872966, 21, 21, 1913172514619105534, 1741344951682114826, 7768401136301274, 21, 1993293801868959750, 21, 21, 2318194308439384070, 9, 8618414198711078, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_8_6_8_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.r suffix5412 = some suffix5413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.r ([7513155553998602] ++ tail) = some tail from by
      intro tail
      rfl) suffix5413
  | decide +kernel

theorem ok_root_8_6_8_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.l suffix5413 = some suffix5414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5414
  | decide +kernel

theorem ok_root_8_6_8_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.r suffix5414 = some suffix5415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5415
  | decide +kernel

theorem ok_root_8_6_8_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.l suffix5415 = some suffix5441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.l ([0, 2228995950399415826, 783622812166555962, 21, 2553105589678188346, 17, 2418429039800627982, 1080860907645261490, 774615553390233602, 17, 2498842492151973010, 2309088775212639962, 396313347250374866, 8782992514394882, 2778048076464113258, 2606458291733063610, 1355579578043935082, 1274162460120287906, 2760289384221909158, 9, 864688417782371578, 333262824670611146, 3111921380192293566, 2813980116992337226, 1607781776150533778, 1355579449978972162] ++ tail) = some tail from by
      intro tail
      rfl) suffix5441
  | decide +kernel

theorem ok_root_8_6_8_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.r suffix5441 = some suffix5442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.r ([602554370288756834] ++ tail) = some tail from by
      intro tail
      rfl) suffix5442
  | decide +kernel

theorem ok_root_8_6_8_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.l suffix5442 = some suffix5467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.l ([0, 21, 21, 21, 17, 21, 21, 21, 17, 21, 21, 21, 21, 8986834861591630, 21, 21, 21, 8468853643520298, 21, 21, 21, 315249614520105426, 8933981673286442, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5467
  | decide +kernel

theorem ok_root_8_6_8_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.r suffix5467 = some suffix5468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.r ([7742385805290066] ++ tail) = some tail from by
      intro tail
      rfl) suffix5468
  | decide +kernel

theorem ok_root_8_6_8_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.l suffix5468 = some suffix5476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.l ([0, 186751518458772966, 21, 2019, 1992042835699824738, 2019, 21, 861171275177916930] ++ tail) = some tail from by
      intro tail
      rfl) suffix5476
  | decide +kernel

theorem ok_root_8_6_8_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.r suffix5476 = some suffix5477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.l T5_8.r.r ([519753369909197186] ++ tail) = some tail from by
      intro tail
      rfl) suffix5477
  | decide +kernel

theorem ok_root_8_6_8_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.l suffix5477 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.l ([0, 21, 21, 21, 21, 21, 21, 5, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_6_8_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.r suffix5486 = some suffix5487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.l T4_6.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5487
  | decide +kernel

theorem ok_root_8_6_8_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.l suffix5487 = some suffix5515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.l ([0, 2497536270607391258, 367932020669456382, 619631982623424422, 2714096080914180610, 1462697916189568494, 1561306517459660150, 2019, 2443255581288634610, 2019, 16334351088090822, 1948792008016639910, 2677900158656178474, 2023, 1399388037509287062, 1199832546767011222, 3001781098837776962, 2803402813251795634, 1480057030461882326, 1587668407606329054, 2023, 2766380418860054706, 2023, 1032777063133609070, 2023, 2974469230725126434, 2023, 1416531622164733422] ++ tail) = some tail from by
      intro tail
      rfl) suffix5515
  | decide +kernel

theorem ok_root_8_6_8_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.r suffix5515 = some suffix5516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.l T5_8.r.r ([1452665973373475410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5516
  | decide +kernel

theorem ok_root_8_6_8_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.l suffix5516 = some suffix5537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.l ([0, 21, 143276407561891838, 7523057571269870, 21, 21, 21, 8300772934864486, 7974836767379206, 21, 21, 6766747096473430, 349743215851847678, 6775956042841414, 21, 21, 21, 7602032587263726, 7223251259588518, 7453152150793694, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5537
  | decide +kernel

theorem ok_root_8_6_8_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.r suffix5537 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.l.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.l T3_8.l.r T4_6.r.r T5_8.r.r ([7311075870596142] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_8_6_8_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.l suffix5538 = some suffix5563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.l ([0, 1964482593835347974, 6029075696481826, 21, 1245150046597411298, 2145051106785358742, 2019, 6423366864410906, 1, 141410388505674038, 21, 2641328234010419206, 2478740632683659270, 7260615939129438, 6661540949156946, 671247431203026362, 2882732874396594534, 2576390775868748938, 671757071972038162, 725641109174220906, 1171665977162879630, 2946500468998643718, 2900659269860495366, 1059339869512569102, 536112668772135726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5563
  | decide +kernel

theorem ok_root_8_6_8_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.r suffix5563 = some suffix5564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.l T5_8.r.r ([6115118081234458] ++ tail) = some tail from by
      intro tail
      rfl) suffix5564
  | decide +kernel

theorem ok_root_8_6_8_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.l suffix5564 = some suffix5588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6213912969099802, 21, 21, 21, 21, 21, 6319930478348138, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5588
  | decide +kernel

theorem ok_root_8_6_8_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.r suffix5588 = some suffix5589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.l.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.l T4_6.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5589
  | decide +kernel

theorem ok_root_8_6_8_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.l suffix5589 = some suffix5622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.l ([0, 2019, 2650526718031312306, 2019, 2027, 2023, 2867200877090154282, 2019, 2027, 3074385388670787590, 3002027813137514726, 2019, 2027, 3701382852547796998, 3218780715980047302, 2019, 2027, 2023, 3135407523012539562, 2019, 2027, 2023, 2023, 2019, 2023, 2035, 3459843336095223814, 2019, 2027, 2023, 3996812736098713886, 2019, 2027] ++ tail) = some tail from by
      intro tail
      rfl) suffix5622
  | decide +kernel

theorem ok_root_8_6_8_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.r suffix5622 = some suffix5643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.l T5_8.r.r ([0, 2443053271778154442, 34005703135444134, 13, 1417173738313059162, 9, 70298985317722146, 2912087340306638354, 1354497178342631674, 1480039415742401066, 2820023281325700922, 942278366524865314, 3001244538496989194, 1461171795325950982, 1587026294396673110, 3333055562567905830, 761800620607797026, 923815256562596250, 3406515729127613666, 2027, 1586920742072998474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5643
  | decide +kernel

theorem ok_root_8_6_8_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.l suffix5643 = some suffix5676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.l ([0, 2019, 21, 21, 21, 2019, 2027, 21, 21, 2019, 21, 21, 21, 2019, 2027, 8090998862703394, 21, 2019, 2027, 21, 21, 2019, 2027, 7514982872943750, 21, 2019, 2027, 21, 21, 2019, 2027, 7647212433353474, 7374202996812706] ++ tail) = some tail from by
      intro tail
      rfl) suffix5676
  | decide +kernel

theorem ok_root_8_6_8_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.r suffix5676 = some suffix5700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_0.r.r.v).add T3_8.l.r.v).add T4_6.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_0.r.r T3_8.l.r T4_6.r.r T5_8.r.r ([0, 21, 21, 21, 21, 21, 21, 7957580804443122, 21, 21, 21, 21, 21, 6924116245413454, 21, 21, 21, 21, 21, 21, 2027, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5700
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_00
