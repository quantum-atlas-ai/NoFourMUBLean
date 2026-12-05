import MUB6Joint.FirstArithmetic.Parts.Slab06_01.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_3_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_4.l suffix1980 = some suffix1980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1980
  | decide +kernel

theorem ok_root_4_3_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_4.r suffix1980 = some suffix1981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1981
  | decide +kernel

theorem ok_root_4_3_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_4.l suffix1981 = some suffix1982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_4.l ([3274123821360630230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1982
  | decide +kernel

theorem ok_root_4_3_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_4.r suffix1982 = some suffix2020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_4.r ([0, 17, 3715474553153411290, 3719979746384013434, 0, 4282928046163970562, 4391014076477724850, 3949662369921779418, 4048741183826367610, 3715475692262237658, 3769518655955264530, 4111791165943581410, 4147872438881847730, 3706467826985863250, 3751503453960246874, 3553345968304957186, 3580367334242108802, 17, 3940655058399016466, 3481288923172623302, 3517343936655913334, 17, 3404727867478929830, 17, 3778525377441707794, 3278626785460385050, 3296640995000374038, 17, 3233590944275247870, 2882415941766685246, 3314654229468363162, 2594079633752828114, 2476985571465426394, 9, 17, 2702166780393984430, 17, 2314857023666959222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2020
  | decide +kernel

theorem ok_root_4_3_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.l T4_3.r T5_4.l suffix2020 = some suffix2028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.l T4_3.r T5_4.l ([0, 2296844012982589370, 1217427652429387082, 1603289159459809674, 474157465987905362, 17, 13, 698647280104072086] ++ tail) = some tail from by
      intro tail
      rfl) suffix2028
  | decide +kernel

theorem ok_root_4_3_4_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.l suffix2029 = some suffix2061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.l ([0, 3197562826420909866, 1479, 2036664343479514210, 1475, 3134697175361119786, 3116735484690760826, 2396793623217665114, 2288812836817085054, 2918480103544445106, 1479, 1865571151557482050, 1479, 17, 2927645666833851882, 2261711786452374962, 2144723775027209258, 2810253859226821542, 2783232317214023942, 1847100369555947622, 1479, 17, 2882311419224031590, 2234242434053488870, 2144530917759385606, 17, 2549044874773734102, 1621814637770940902, 1479, 17, 17, 1973165425263001742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2061
  | decide +kernel

theorem ok_root_4_3_4_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.r suffix2061 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.r ([0, 1455, 1455, 1455, 1455, 3071796159541502598, 2990898371757785166, 2162852827689271358, 2064182374562127878, 1455, 1455, 1455, 1455, 2864691934585119818, 2765762156105802366, 2000736138890576478, 1838782465576280158, 1479, 2469096961022152710, 1479, 1467, 2783513607716839430, 2630909957560676358, 2090896456669544454, 2046159303943708678, 2441002472722386950, 2288627460721029126, 1479, 1608865851345760262, 2666138448274710702, 2531496480258273286, 1901503440277250054, 1865839440231718918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

theorem ok_root_4_3_4_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.l suffix2094 = some suffix2125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.l ([0, 1132334248708788990, 961478937552486686, 13, 619733131092926934, 1712867179940860686, 1514867289220129030, 13, 988562108177318150, 952128424850879642, 556058214526992942, 421337253563462690, 277433171460637382, 1613787713260762258, 1424777378069078758, 1015354758674355158, 763329281791021598, 13, 1217902520498987014, 13, 13, 1604824880407207942, 13, 996865619839885766, 871002324517224518, 13, 13, 1451298036618133854, 1334424339849633798, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2125
  | decide +kernel

theorem ok_root_4_3_4_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.r suffix2125 = some suffix2158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.r ([0, 1475, 66432384720404486, 493843447533101182, 557007959325163526, 1443073414437511174, 1470332197065097222, 916706729530056710, 1006910362473193478, 7991013794070658, 547569520074973190, 133537885475979622, 7630575378759702, 1199773430230589694, 1132465571521126406, 556374873775382662, 592570572871639046, 1290197290873167878, 1344407371424620550, 889790580885258246, 970960695148109830, 1623102903665704966, 1632312206671077382, 1236206966739828742, 1, 943332296393097222, 1033606315310473222, 484449194328088582, 619680061887012870, 1370769495133855750, 1398028346589798406, 943420352143450118, 1015636052240932870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2158
  | decide +kernel

theorem ok_root_4_3_4_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.l suffix2158 = some suffix2159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.l ([2333461693329138262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2159
  | decide +kernel

theorem ok_root_4_3_4_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.r suffix2159 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.r ([2099784441288564782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_4_3_4_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.l suffix2160 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.l ([1649825460992311566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_4_3_4_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.r suffix2161 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.r ([1551124131622150150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_4_3_4_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.l suffix2162 = some suffix2188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.l ([0, 2684363076917086634, 2594326139893327898, 1703441285799360370, 1519, 17, 9, 9, 9, 17, 2360165184340494586, 1550292295441500218, 1307207875316680394, 9, 9, 17, 2332871860840694850, 1477751856886014886, 1180593643885928726, 17, 17, 1838083567022858774, 17, 17, 1049997707187815118, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2188
  | decide +kernel

theorem ok_root_4_3_4_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.r suffix2188 = some suffix2221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.r ([0, 1519, 1515, 1519, 1515, 9, 9, 1865614732591596510, 1694631844020142646, 2198132182980339554, 2000131931482666354, 1023639428467328258, 681576928660660974, 9, 9, 9, 9, 2188756664192455126, 2026987588346130438, 1131502424929882118, 1208507485815885830, 2495001464924766750, 2378013376207097910, 1676059602273738806, 1640448378744438790, 1963576459577832278, 1756560324359614758, 698849006497992782, 798433655284813830, 17, 9, 1540942594021278118, 1369964137830883334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2221
  | decide +kernel

theorem ok_root_4_3_4_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.l suffix2221 = some suffix2247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.l ([0, 862012116830991866, 492919437915210778, 142052418359153946, 7155518331200462, 9, 1325662752786744378, 943252943653180666, 700208226205889430, 753855099332048618, 411757578361775458, 21, 9, 9, 681472908762677878, 528605607861854446, 13, 268038943937585582, 1352218587117920950, 1149671099124826350, 654908707735036142, 528271133340525454, 150136113722491262, 21, 1050556491022369326, 429631909398258078] ++ tail) = some tail from by
      intro tail
      rfl) suffix2247
  | decide +kernel

theorem ok_root_4_3_4_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.r suffix2247 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.r ([0, 42823564127855030, 7067256628813934, 7322506324681430, 7471910780690942, 1114151977284534958, 871142375489986790, 421178709384659446, 106146783823585310, 6653651663471494, 6899770100875886, 21, 21, 9, 9, 358031308470174526, 60987350189801918, 510863724667092998, 655224876548694022, 151130071361749134, 187325839273820166, 1068861297780891654, 1132192900875640838, 583044567396335622, 691315418365042694, 6293561304383510, 213757858669441030, 21, 21, 807502968892219526, 807775475667181574, 249672702277779542, 312933996808257542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_4_3_4_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.l suffix2280 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.l ([1946090239191663730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_4_3_4_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.r suffix2281 = some suffix2282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.r ([1748397850949485174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2282
  | decide +kernel

theorem ok_root_4_3_4_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.l suffix2282 = some suffix2283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.l ([1253402814250083166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2283
  | decide +kernel

theorem ok_root_4_3_4_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.r suffix2283 = some suffix2284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.l T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.r ([1132122103271711126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2284
  | decide +kernel

theorem ok_root_4_3_4_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.l suffix2284 = some suffix2285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.l ([1945581040025546758] ++ tail) = some tail from by
      intro tail
      rfl) suffix2285
  | decide +kernel

theorem ok_root_4_3_4_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.r suffix2285 = some suffix2316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.l T5_4.r.r ([0, 2423727172682829830, 2352060794121383942, 1866024406450647046, 1866270499310743558, 17, 2477928513486991366, 2072926046833762310, 2046159363775688710, 2261307332501352454, 2189724499576639494, 1649702151119958022, 1658990618966634502, 17, 2369622228925231110, 1919640983552565254, 1901903481354121222, 17, 2298026531940454406, 1902009222820139014, 1902228970384347142, 17, 2063927652035702790, 1, 17, 5, 1721750948813402118, 1730995470613368838, 17, 17, 1919926710081654790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2316
  | decide +kernel

theorem ok_root_4_3_4_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.l suffix2316 = some suffix2317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.l ([1289326692953464838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2317
  | decide +kernel

theorem ok_root_4_3_4_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.r suffix2317 = some suffix2318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.l T4_3.r.r T5_4.r.r ([1424917925486043142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2318
  | decide +kernel

theorem ok_root_4_3_4_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.l suffix2318 = some suffix2319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2319
  | decide +kernel

theorem ok_root_4_3_4_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.r suffix2319 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.l T5_4.r.r ([2117631923838697478] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_4_3_4_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.l suffix2320 = some suffix2321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.l ([1775556814107516934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2321
  | decide +kernel

theorem ok_root_4_3_4_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.r suffix2321 = some suffix2322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.l T3_4.l.r T4_3.r.r T5_4.r.r ([1748992243595321350] ++ tail) = some tail from by
      intro tail
      rfl) suffix2322
  | decide +kernel

theorem ok_root_4_3_4_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.l suffix2322 = some suffix2323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.l ([1459174327532728886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2323
  | decide +kernel

theorem ok_root_4_3_4_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.r suffix2323 = some suffix2324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.l T5_4.r.r ([1351668220900888582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2324
  | decide +kernel

theorem ok_root_4_3_4_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.l suffix2324 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.l ([428765554156757030] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_4_3_4_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.r suffix2325 = some suffix2326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.l T4_3.r.r T5_4.r.r ([771658614328913926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2326
  | decide +kernel

theorem ok_root_4_3_4_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.l suffix2326 = some suffix2326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2326
  | decide +kernel

theorem ok_root_4_3_4_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.r suffix2326 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.l.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.l T5_4.r.r ([1765946567412576262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_4_3_4_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.l suffix2327 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.l.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.l ([1243749600341901318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_4_3_4_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.r suffix2328 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.r.r.v).add T5_4.r.r.v) T1_6.r.r T2_1.l.r T3_4.l.r T4_3.r.r T5_4.r.r ([1316400483638444038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_3_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.l T4_3.r T5_4.r suffix2028 = some suffix2329 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.r T2_1.l T3_4.l T4_3.r T5_4.r suffix2029 = some suffix2329
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2284)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2162)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2158)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2094)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2061)
            · exact ok_root_4_3_4_b19_b0
            · exact ok_root_4_3_4_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2125)
            · exact ok_root_4_3_4_b19_b2
            · exact ok_root_4_3_4_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2160)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2159)
            · exact ok_root_4_3_4_b19_b4
            · exact ok_root_4_3_4_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2161)
            · exact ok_root_4_3_4_b19_b6
            · exact ok_root_4_3_4_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2280)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2221)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2188)
            · exact ok_root_4_3_4_b19_b8
            · exact ok_root_4_3_4_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2247)
            · exact ok_root_4_3_4_b19_b10
            · exact ok_root_4_3_4_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2282)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2281)
            · exact ok_root_4_3_4_b19_b12
            · exact ok_root_4_3_4_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2283)
            · exact ok_root_4_3_4_b19_b14
            · exact ok_root_4_3_4_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2322)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2318)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2316)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2285)
            · exact ok_root_4_3_4_b19_b16
            · exact ok_root_4_3_4_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2317)
            · exact ok_root_4_3_4_b19_b18
            · exact ok_root_4_3_4_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2319)
            · exact ok_root_4_3_4_b19_b20
            · exact ok_root_4_3_4_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2321)
            · exact ok_root_4_3_4_b19_b22
            · exact ok_root_4_3_4_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2326)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2324)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2323)
            · exact ok_root_4_3_4_b19_b24
            · exact ok_root_4_3_4_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2325)
            · exact ok_root_4_3_4_b19_b26
            · exact ok_root_4_3_4_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2327)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2326)
            · exact ok_root_4_3_4_b19_b28
            · exact ok_root_4_3_4_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2328)
            · exact ok_root_4_3_4_b19_b30
            · exact ok_root_4_3_4_b19_b31

theorem ok_root_4_3_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.r T4_3.l T5_4.l suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.r T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_3_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.r T4_3.l T5_4.r suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.r T4_3.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_3_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.r T4_3.r T5_4.l suffix2329 = some suffix2329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.l T3_4.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2329
  | decide +kernel

theorem ok_root_4_3_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.r T4_3.r T5_4.r suffix2329 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.l T3_4.r T4_3.r T5_4.r ([3639131454959399934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_4_3_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.l T4_3.l T5_4.l suffix2330 = some suffix2330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.l T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2330
  | decide +kernel

theorem ok_root_4_3_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.l T4_3.l T5_4.r suffix2330 = some suffix2331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.l T4_3.l T5_4.r ([1972582893984397210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2331
  | decide +kernel

theorem ok_root_4_3_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.l T4_3.r T5_4.l suffix2331 = some suffix2332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.l T4_3.r T5_4.l ([788137707999128402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2332
  | decide +kernel

theorem ok_root_4_3_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.l T4_3.r T5_4.r suffix2332 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.l T4_3.r T5_4.r ([0, 896751233957078826, 807171607871022250, 6081519061878226, 6362826526925758, 9, 9, 9, 21, 9, 17, 707292809123557550, 5400431655178830, 5809252387377262, 17, 807251876514824286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_4_3_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.r T4_3.l T5_4.l suffix2348 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.r T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_4_3_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.r T4_3.l T5_4.r suffix2348 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.r T4_3.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_4_3_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.r T4_3.r T5_4.l suffix2348 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_1.r T3_4.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_4_3_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.r T4_3.r T5_4.r suffix2348 = some suffix2349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_1.r T3_4.r T4_3.r T5_4.r ([1352028341542658886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2349
  | decide +kernel

theorem ok_root_4_3_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_1.v).add T3_4.v).add T4_3.v).add T5_4.v) T1_6 T2_1 T3_4 T4_3 T5_4 suffix1685 = some suffix2349 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_1 T3_4 T4_3 T5_4 suffix1686 = some suffix2349
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1981)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1971)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1970)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1724)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1687)
            · exact ok_root_4_3_4_b0
            · exact ok_root_4_3_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1731)
            · exact ok_root_4_3_4_b2
            · exact ok_root_4_3_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1970)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1970)
            · exact ok_root_4_3_4_b4
            · exact ok_root_4_3_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1970)
            · exact ok_root_4_3_4_b6
            · exact ok_root_4_3_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1972)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1971)
            · exact ok_root_4_3_4_b8
            · exact ok_root_4_3_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1973)
            · exact ok_root_4_3_4_b10
            · exact ok_root_4_3_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
            · exact ok_root_4_3_4_b12
            · exact ok_root_4_3_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1980)
            · exact ok_root_4_3_4_b14
            · exact ok_root_4_3_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2330)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2020)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1982)
            · exact ok_root_4_3_4_b16
            · exact ok_root_4_3_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2028)
            · exact ok_root_4_3_4_b18
            · exact ok_root_4_3_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
            · exact ok_root_4_3_4_b20
            · exact ok_root_4_3_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2329)
            · exact ok_root_4_3_4_b22
            · exact ok_root_4_3_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2348)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2331)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2330)
            · exact ok_root_4_3_4_b24
            · exact ok_root_4_3_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2332)
            · exact ok_root_4_3_4_b26
            · exact ok_root_4_3_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2348)
            · exact ok_root_4_3_4_b28
            · exact ok_root_4_3_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2348)
            · exact ok_root_4_3_4_b30
            · exact ok_root_4_3_4_b31

theorem ok_root_4_3_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.l T4_3.l T5_5.l suffix2350 = some suffix2357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.l T4_3.l T5_5.l ([0, 13, 3019197365105829474, 13, 9, 13, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2357
  | decide +kernel

theorem ok_root_4_3_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.l T4_3.l T5_5.r suffix2357 = some suffix2357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2357
  | decide +kernel

theorem ok_root_4_3_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.l T4_3.r T5_5.l suffix2357 = some suffix2485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.l T4_3.r T5_5.l ([0, 2020893945123538722, 980797249947596018, 9, 1507142528544945226, 13, 593043470706525834, 9, 9, 0, 13, 13, 1579739836763473314, 1282783500111479534, 9, 13, 2245213150621263250, 2056264121792971742, 13, 1408281911923640306, 13, 9, 13, 9, 9, 3037053829782868390, 2650175338780037126, 1463, 1453055231363387398, 3045666154038436646, 2874775487004852566, 2028636641582661814, 1902773191615963142, 2096847847292679506, 13, 1515, 899138625603710982, 9, 9, 1875426078573306614, 1686485880197718342, 1624164538933821478, 0, 17968850377896694, 17, 17, 1282112364225541086, 1070662972396093982, 386490646535910054, 17, 62529539800790450, 8556540983772158, 8372698758436210, 9, 9, 386252881441346714, 134262365591917350, 593357101198409734, 755464383754788870, 8276778868998174, 17, 1191645255877566470, 1236786551520993286, 602149234654429190, 1, 7950697033097422, 107091199192006662, 8047754158555726, 8117976727486846, 952875177930752358, 799946201467281414, 88800561965908070, 196948250461044742, 845333474450939910, 2037678673022067246, 1920848742163226846, 1407676858406363446, 1308764646343122958, 0, 13, 9, 13, 9, 9, 9, 9, 9, 2334325102015547146, 13, 871668367250170930, 583719285687296494, 9, 9, 9, 9, 13, 9, 9, 9, 9, 9, 1182398453568643878, 0, 53170273486960482, 21, 9, 9, 9, 9, 7682094115218222, 7805067392901654, 21, 21, 9, 9, 79608335520014950, 7682571032576358, 21, 21, 9, 9, 21, 21, 367670370429674038, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2485
  | decide +kernel

theorem ok_root_4_3_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.l T4_3.r T5_5.r suffix2485 = some suffix2486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.l T4_3.r T5_5.r ([1309247057070440678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2486
  | decide +kernel

theorem ok_root_4_3_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.r T4_3.l T5_5.l suffix2486 = some suffix2486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2486
  | decide +kernel

theorem ok_root_4_3_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.r T4_3.l T5_5.r suffix2486 = some suffix2486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2486
  | decide +kernel

theorem ok_root_4_3_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.r T4_3.r T5_5.l suffix2486 = some suffix2491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.l T3_4.r T4_3.r T5_5.l ([0, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2491
  | decide +kernel

theorem ok_root_4_3_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.r T4_3.r T5_5.r suffix2491 = some suffix2492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.l T3_4.r T4_3.r T5_5.r ([1651011383067574454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2492
  | decide +kernel

theorem ok_root_4_3_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.l T4_3.l T5_5.l suffix2492 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.l T4_3.l T5_5.l ([1928974455215753234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_4_3_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.l T4_3.l T5_5.r suffix2493 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_4_3_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.l T4_3.r T5_5.l suffix2493 = some suffix2499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.l T4_3.r T5_5.l ([0, 889163461264148018, 124062651488781602, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2499
  | decide +kernel

theorem ok_root_4_3_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.l T4_3.r T5_5.r suffix2499 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.l T4_3.r T5_5.r ([493348234566714530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_4_3_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.r T4_3.l T5_5.l suffix2500 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_4_3_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.r T4_3.l T5_5.r suffix2500 = some suffix2500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2500
  | decide +kernel

theorem ok_root_4_3_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_5.l suffix2500 = some suffix2501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_5.l.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_5.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2501
  | decide +kernel

theorem ok_root_4_3_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_5.r suffix2501 = some suffix2502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_5.r.v) T1_6.l T2_1.r T3_4.r T4_3.r T5_5.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2502
  | decide +kernel

theorem ok_root_4_3_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.l.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_5.l suffix2502 = some suffix2517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.l.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_5.l ([0, 3607836307700455130, 2838126513310658870, 2613636900480610502, 2693818627810095214, 13, 2306393761258664766, 2217020954733703806, 9, 2558790154818941094, 5, 2522594584793944070, 2225321343677624822, 5, 2287879535980236806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2517
  | decide +kernel

theorem ok_root_4_3_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.r.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_5.r suffix2517 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_5.r.v) T1_6.r T2_1.l T3_4.l T4_3.l T5_5.r ([2478502420200550934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_01
