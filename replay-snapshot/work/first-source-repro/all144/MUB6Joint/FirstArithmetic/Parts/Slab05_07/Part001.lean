import MUB6Joint.FirstArithmetic.Parts.Slab05_07.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_7_3_7 : run_root_7_3 T5_7 suffix732 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_7 ([0, 1423752276760739246, 861923366141950474, 259082779164146010, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1235124340685535170, 0, 5, 5, 0, 1811910251457280010, 1069325988069898962, 519491250731088394, 1497098228221343498, 709407591259699730, 2370831430688093890, 1883932756275098906, 1749729982310840778, 1069282076852746442, 2155001833641006658, 1605096809175184514, 1515815635190012258, 709354935312971914, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2325874522042922546, 1947079830763730138, 1713771485316725098, 1172926372172003474, 18022969900288198, 943779378242779346, 421212451879516050, 5, 0, 5, 5, 5, 5, 5, 5, 5, 1171919988177500642, 0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_7_3_8 : run_root_7_3 T5_8 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_7_3_9 : run_root_7_3 T5_9 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_7_3_10 : run_root_7_3 T5_10 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_7_3_11 : run_root_7_3 T5_11 suffix795 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix150 = some suffix795 := by
  have h12 : allH [] run_root_7_3 suffix795 = some suffix795 := rfl
  have h11 := prepend (f := run_root_7_3) ok_root_7_3_11 h12
  have h10 := prepend (f := run_root_7_3) ok_root_7_3_10 h11
  have h9 := prepend (f := run_root_7_3) ok_root_7_3_9 h10
  have h8 := prepend (f := run_root_7_3) ok_root_7_3_8 h9
  have h7 := prepend (f := run_root_7_3) ok_root_7_3_7 h8
  have h6 := prepend (f := run_root_7_3) ok_root_7_3_6 h7
  have h5 := prepend (f := run_root_7_3) ok_root_7_3_5 h6
  have h4 := prepend (f := run_root_7_3) ok_root_7_3_4 h5
  have h3 := prepend (f := run_root_7_3) ok_root_7_3_3 h4
  have h2 := prepend (f := run_root_7_3) ok_root_7_3_2 h3
  have h1 := prepend (f := run_root_7_3) ok_root_7_3_1 h2
  have h0 := prepend (f := run_root_7_3) ok_root_7_3_0 h1
  exact h0

theorem ok_root_7_4 : run_root_7 T4_4 suffix795 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([1669595219402701146, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix65 = some suffix798 := by
  have h12 : allH [] run_root_7 suffix798 = some suffix798 := rfl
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

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add v.v) T1_5 T2_7 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix798 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix798 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 1, 0, 1, 1, 1, 1, 1, 2507020361103568998, 1, 0, 0, 2579026388493267118, 2137146164665905646, 9, 2632620477352243374, 2325953808175198622, 1, 1, 1, 9, 0, 9, 5, 2488109919937491582, 1, 9, 3015454615524495950, 2200309882773566142, 1884512946109805770, 1, 1911772236285473238, 2407809561508320690, 2290276656171922850, 2398512692588442558, 0, 0, 2884251198976684174, 2604632258966745094, 2199642135609733734, 2163754187454673598] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_3.v).add v.v) T1_5 T2_7 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix839 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix839 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix839 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix839 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix839 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix840 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([0, 3120991026234053430, 0, 2526516101605380478, 2075655465613652758, 1643809797884712490, 1026737998978348818, 1670578202457665702, 657522548765816074, 9, 2543685805419786734, 2237058997486088958, 1877416110429517162, 1534808948387870242, 1, 1, 1562358131646788534, 1219742113441248418, 2669699075418354686, 2102499857750029994, 1841423381686121778, 0, 225175726427314762, 891031035121195210, 539891439794911130, 1409025775931224582, 611826257688000306, 0, 5, 1831628529398183354, 1, 1579603250091390098, 1309558151900559274, 1768917509794165502, 1142986787413555010] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_8_3_6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.l T4_3.l T5_6.l suffix876 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.l T4_3.l T5_6.l ([0, 0, 9, 9, 1949863432394606138, 1161663678616536762, 1652819697586267458, 846675926952920482, 9, 9, 9, 9, 3308873075868192774, 2867072158570172422, 2264806941760697150, 1498755750439154606, 1, 2534078641373376518, 1868921715685962182, 927494146048913798, 9, 9, 9, 9, 1, 9, 9, 9, 1151288232101541346, 602784676217616434, 205927499178178818, 1237705319283421838, 791352312076432418, 197680964569134698, 7923270879647650, 9, 9, 1715076957805901978, 1318435181832165690, 827903659831416842, 0, 5, 5, 2560913730665706262, 5, 1, 5, 2291102785514500478, 5, 1, 5, 3300159171290198726, 5, 1, 1, 3075305083408077182, 2678689618496319926, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1569717939739817210, 0, 1543548021382313650, 5, 431567116181592746, 7776371086244658, 1116168276750103898, 557286997647947306, 8589940711225770, 7922163717143034, 2408903004649420370, 1940133274667972346, 1481301652592597490, 792215854006663954, 2085163213082572010, 1544335893366568378, 1107881553523448098, 342269848748628522, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1516934720414283738, 5, 844998481369102242, 1642452687029006966, 1299801218389898150, 881612021148153258, 538982628590614170, 2417159344744297706, 2128551148943046050, 1813935826854213490, 1498336914036488210, 2210183118604727126, 1903608851249230906, 1552876865683715626, 1219289873916098298] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_8_3_6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.l T4_3.l T5_6.r suffix996 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.l T4_3.l T5_6.r ([0, 700444768101988018, 7268090823686498, 1570008716487251722, 997647261804525306, 692175726891235762, 187385850298890690, 1227048861885789634, 502364673711011906, 943656465862751394, 21, 1794898100855240194, 1425207391086966322, 1133193912974833794, 736525637371558082, 1551967741349459162, 1164306579126744394, 863189196334954394, 457548854267475978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_8_3_6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.l T4_3.r T5_6.l suffix1015 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.l T4_3.r T5_6.l ([0, 8379323559721626, 21, 404608459489672034, 512403889417353538, 187797876095580586, 197284234920982586, 21, 1210681552845928826, 890601125072337386, 918044677804914810, 602485351667202314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_8_3_6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.l T4_3.r T5_6.r suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.l T4_3.r T5_6.r ([502654824139979034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_8_3_6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.r T4_3.l T5_6.l suffix1028 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.r T4_3.l T5_6.l ([1007559402539972058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_8_3_6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.r T4_3.l T5_6.r suffix1029 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.r T4_3.l T5_6.r ([583667252880996522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_8_3_6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.r T4_3.r T5_6.l suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_8.r T4_3.r T5_6.l ([314057278510594226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_8_3_6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.r T4_3.r T5_6.r suffix1031 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_8.r T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_8_3_6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.l T4_3.l T5_6.l suffix1031 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.l T4_3.l T5_6.l ([0, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_3_6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.l T4_3.l T5_6.r suffix1039 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.l T4_3.l T5_6.r ([0, 9, 1840092804273526578, 9, 1164833922827901354, 9, 9, 9, 1965982290114770538, 1813413292064651522, 1335794529227241746, 9, 1750073511126234506, 1552415731578984514, 1088298980229511266, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_8_3_6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.l T4_3.r T5_6.l suffix1061 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.l T4_3.r T5_6.l ([1543381534461917450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_8_3_6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.l T4_3.r T5_6.r suffix1062 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.l T4_3.r T5_6.r ([1308825544854337898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_8_3_6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.r T4_3.l T5_6.l suffix1063 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_8_3_6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.r T4_3.l T5_6.r suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.r T4_3.l T5_6.r ([1705063421943830930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_8_3_6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.r T4_3.r T5_6.l suffix1064 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_8.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_8_3_6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.r T4_3.r T5_6.r suffix1064 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_8.r T4_3.r T5_6.r ([1052208241208982018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_8_3_6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.l T4_3.l T5_6.l suffix1065 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.l T4_3.l T5_6.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1984760115747616434, 5, 5, 5, 1768728350357976490, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_8_3_6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.l T4_3.l T5_6.r suffix1092 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.l T4_3.l T5_6.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_8_3_6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.l T4_3.r T5_6.l suffix1110 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.l T4_3.r T5_6.l ([890344940691425614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_8_3_6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.l T4_3.r T5_6.r suffix1111 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.l T4_3.r T5_6.r ([583781009850366122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_8_3_6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.r T4_3.l T5_6.l suffix1112 = some suffix1113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.r T4_3.l T5_6.l ([1336119539103954266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1113
  | decide +kernel

theorem ok_root_8_3_6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.r T4_3.l T5_6.r suffix1113 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.r T4_3.l T5_6.r ([889788650580080602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_8_3_6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.r T4_3.r T5_6.l suffix1114 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_8.r T4_3.r T5_6.l ([719275382779410490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_8_3_6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.r T4_3.r T5_6.r suffix1115 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_8.r T4_3.r T5_6.r ([340586621432756562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_8_3_6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.l T4_3.l T5_6.l suffix1116 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.l T4_3.l T5_6.l ([1966667337415260098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_8_3_6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.l T4_3.l T5_6.r suffix1117 = some suffix1147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.l T4_3.l T5_6.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 9, 5, 9, 9, 9, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1147
  | decide +kernel

theorem ok_root_8_3_6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.l T4_3.r T5_6.l suffix1147 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.l T4_3.r T5_6.l ([1534505920548042834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_8_3_6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.l T4_3.r T5_6.r suffix1148 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.l T4_3.r T5_6.r ([1263930071488395562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_8_3_6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.r T4_3.l T5_6.l suffix1149 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.r T4_3.l T5_6.l ([1930700070299105042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_8_3_6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.r T4_3.l T5_6.r suffix1150 = some suffix1151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.r T4_3.l T5_6.r ([1615070388075559154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1151
  | decide +kernel

theorem ok_root_8_3_6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.r T4_3.r T5_6.l suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_8.r T4_3.r T5_6.l ([1435391574480517250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_8_3_6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.r T4_3.r T5_6.r suffix1152 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_8.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_8.r T4_3.r T5_6.r ([1124318388659681698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_8_3_6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_3.v).add T5_6.v) T1_5 T2_7 T3_8 T4_3 T5_6 suffix875 = some suffix1153 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_7 T3_8 T4_3 T5_6 suffix876 = some suffix1153
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1065)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1031)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1028)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1015)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix996)
            · exact ok_root_8_3_6_b0
            · exact ok_root_8_3_6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_8_3_6_b2
            · exact ok_root_8_3_6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1030)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1029)
            · exact ok_root_8_3_6_b4
            · exact ok_root_8_3_6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1031)
            · exact ok_root_8_3_6_b6
            · exact ok_root_8_3_6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
            · exact ok_root_8_3_6_b8
            · exact ok_root_8_3_6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1062)
            · exact ok_root_8_3_6_b10
            · exact ok_root_8_3_6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1064)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
            · exact ok_root_8_3_6_b12
            · exact ok_root_8_3_6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1064)
            · exact ok_root_8_3_6_b14
            · exact ok_root_8_3_6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1116)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1110)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1092)
            · exact ok_root_8_3_6_b16
            · exact ok_root_8_3_6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1111)
            · exact ok_root_8_3_6_b18
            · exact ok_root_8_3_6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1114)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1113)
            · exact ok_root_8_3_6_b20
            · exact ok_root_8_3_6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1115)
            · exact ok_root_8_3_6_b22
            · exact ok_root_8_3_6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1149)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1147)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1117)
            · exact ok_root_8_3_6_b24
            · exact ok_root_8_3_6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1148)
            · exact ok_root_8_3_6_b26
            · exact ok_root_8_3_6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1151)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1150)
            · exact ok_root_8_3_6_b28
            · exact ok_root_8_3_6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1152)
            · exact ok_root_8_3_6_b30
            · exact ok_root_8_3_6_b31

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix1153 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 637086166440474978, 0, 1173226242049046082, 349445213992778122, 1957142646048347626, 1263210523093103650, 1263860492690708770, 286368620085246090, 1578259572722759138, 871581003993315546, 592604212240578658, 2119016931229955474, 1695247816252716138, 1470823533482293474, 889525188444551226, 9, 1218841976934185098, 583553212850632738, 862319010715268714, 880755200183236778, 871721998617672066, 745031811410688410, 232140148815427914, 375912469488466434, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1749352429830272138, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 907020901126502458, 871783176509323602, 376150015606782138, 1096769841097865634, 456845587472447986, 664652649248848410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix1208 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix1208 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix1208 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix1208 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix839 = some suffix1208 := by
  have h12 : allH [] run_root_8_3 suffix1208 = some suffix1208 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

theorem ok_root_8_4 : run_root_8 T4_4 suffix1208 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 0, 728291472297687290, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1212 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix798 = some suffix1212 := by
  have h12 : allH [] run_root_8 suffix1212 = some suffix1212 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix1212 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3985693494321022186, 4544157861015404550, 4607463377266245694, 3464977813765898246, 1, 0, 0, 0, 0, 1372157577680386074, 0, 7618964452055762, 4087958186475133094, 0, 0, 3492676582483432358, 21, 3834738549798737074, 21, 0, 4123843748675197286, 4537265700451914938, 0, 21, 5, 4257812559517717994, 3672459128443246826, 0, 5, 0, 21, 4608751252174616330, 21, 4607831347481418426, 4264915634302897074, 0, 3671302689176727550, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_7.v).add T3_10.v).add v.v) T1_5 T2_7 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix1251 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([4111794013287826682, 4607375003256684918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix1253 = some suffix1259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 4481089427670958894, 4607515629696033142, 0, 4607436619393958078, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1259
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix1259 = some suffix1260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1260
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix1260 = some suffix1260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1260
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix1260 = some suffix1260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1260
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix1260 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([8495594792900562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix1261 = some suffix1263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([1237643878073374874, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1263
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix1263 = some suffix1263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1263
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix1263 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_10.v).add T4_9.v).add v.v) T1_5 T2_7 T3_10 T4_9 v

theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_10_9_2 : run_root_10_9 T5_2 suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_10_9_3 : run_root_10_9 T5_3 suffix1265 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix1265 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_4 ([0, 4366805489414057990, 21, 4609760669603779422, 4609013477671723830, 4609856643841942038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_10_9_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_10.l T4_9.l T5_5.l suffix1272 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_5.l.v) T1_5.l T2_7.l T3_10.l T4_9.l T5_5.l ([0, 21, 3691459187335763058, 17, 4295134528017936390, 4070574825154810382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_07
