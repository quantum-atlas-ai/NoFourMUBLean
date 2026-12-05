import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_6.v).add v.v) T1_10 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3335003492306217618, 4555461400247457898, 4042385293474478178, 3011459392668177810, 3763260183589951450, 4141992766194325562, 3546315321814028566, 2946843912144109574, 7708516829127722, 836503747680661510, 1768388350555123718, 21, 7656121860081298, 26309113545774314, 1160613300250089058, 21, 8056489554884642, 98278333694875898] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix18 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3200993491031167142, 0, 2965895776877387782, 4379229700997242886, 2884092403820732422, 3234146751260966918, 2182682712163303430, 0, 2506423602784370694, 2740285675623260166, 0, 1201492464994529286, 8469524828369766, 1, 1498966482227077126, 1097935524412252166, 0, 675082039239041030, 1291855465882591238, 1, 1, 1651540724464308230, 8839961654595998, 1133983412315493174, 1, 1814016635285610502, 2129000834889252870, 1452995492946501638, 8030728966091574, 1016278596086273014, 1, 1552513694332452870, 1975474320840548358, 0, 2434938265750568966, 2380402935237009414, 0, 99076910727701022, 0, 8636791009207418, 279222608058417950, 1017556928569737222, 1526296783639076870, 17, 8416803253343906, 8892522436785658, 8715762563659818, 594473410526445926, 1062848407113089150, 8925992900666842, 0, 17, 17, 17, 17, 1255879298303549446, 7884802356701034, 8065843616294650, 8601701311267438, 494938560162054366, 8214152831231834, 8628114244462154, 0, 1958413876779237382, 17, 1053120584906446466, 1634568756422840326, 1035826568016950434, 13, 1588508426640040502, 297193591675651314, 0, 17, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix93 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 1, 0, 1, 1, 1, 1, 0, 4237222500608528390, 0, 1886433340364808198, 0, 1, 1, 1832725485762174982, 2057465105261731846, 0, 17, 1, 2076155656278335822, 2319297680462856198, 1, 1, 1, 1, 1, 1715868445698515078, 2093687776303554566, 1, 1, 1202458062844412374, 0, 17, 17, 17, 17, 2409421873846181998, 17, 17, 17, 1247494539114390358, 17, 1950055020622708966, 2211079557554782214, 17, 17, 2660586420307410950, 1, 2426900045877567494, 2507868687313608710, 1706000328939683846, 0, 1, 1, 1211396154515918854, 1805036547958841350, 1, 1, 1, 648175148397744286, 1669238966784799366, 297235679273550486, 0, 477379560383423690, 594473966113993566, 17, 17, 1544731959458410678, 1940635979907182598, 17, 1116890492373930798, 8733717312165394, 818634343016699362, 1642968627319370086, 1, 1, 2030531287507066886, 2309552780750839814, 0, 2174849832704245766, 0, 2480364772598726662, 1, 0, 17, 17, 2607343243798904838, 17, 1481682363680637374, 17, 2507842762153123846, 17, 2445092628398145542, 1, 2651817290410311686, 2416976290740641798, 1661581367234232326, 2417667538468233222, 2597528593737850886, 0, 0, 17, 2121191866583597430, 360286278961047130, 1643811494262100558, 0, 0, 17, 1986085478769255350, 2418430072838365358, 2850609146416652294, 17, 1098876995295061250, 1931752985531417674, 2292330501235667118, 2886278324260069622, 9, 3134503039022536514, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix212 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3110703979515445254, 0, 2912849301340741638, 0, 0, 0, 0, 3066270845424508934, 3547290996753057194, 4305437258060322002] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix222 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3898694629522629698] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix223 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 4609190161877427070] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix225 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 1941051117682606790, 2345978778521445418, 3039929684139753782, 2589120059718264482, 1598777082691879214, 2013107972852974022, 2409029277805256710, 2643295545415573510, 2058143467402921162, 2445452691055240562, 3130000496183485206, 0, 2597652080972064218, 2499003657210291150, 2777760246040192394, 3039744132922015750, 2805291716551460538, 3391032999827588170, 0, 0, 3389357518694539270, 4211981160313905158, 4157691279962144774, 4255908530586633506, 3769519307829577250, 4607787227746879730, 3981010553703093650, 3093431990911281242, 2336545778603829818, 3111622311783569778, 17, 1346573313465452830, 1292531068716464154, 0, 17, 0, 1161928055420454058, 1904423279698388474, 756603527004660746, 1382603548062127258, 17, 0, 9, 2147590541153338914] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add v.v) T1_10 T2_6 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_0.v).add v.v) T1_10 T2_6 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix271 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix271 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([0, 1499698277992838362, 1071855892855767910] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_7_0_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_8.l suffix275 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_8.l ([0, 2499497187815891486, 2274317550245569238, 2139208977326621126, 2796735003991859310, 1715870896047800998, 2724466664833487254, 2301338409250882326, 5, 1986086650351273010, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_7_0_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_8.r suffix286 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_8.r ([0, 2616511432692195998, 2706328046484366230, 3301085548446277958, 3282780509500203646, 2463468639728599822, 2652249967231190050, 3354627564777100022, 3629294365077664550, 2715537710497014758, 9, 2652619626509280402, 2796373745241359722, 5, 3890617406648759426, 2274316828448907798, 2445339071638528702, 2913828499537576110, 3030798738204115310, 702341636185020758, 0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 823, 875, 875, 823, 823, 875, 823, 875, 875, 875, 875, 875, 875, 875, 875, 2913582664500728246, 0, 875, 3602641584620232934, 4196967777460465670, 4187969296905556022, 875, 875, 875, 4376236594827547182, 875, 875, 875, 4196941260248527046, 875, 875, 875, 875, 875, 875, 875, 3908869067751153670, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 2418431848978834278, 2562388483916334098, 3102979554979021358, 3165844956805292798, 1238488824523381874, 0, 875, 9, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 2427438386750514086, 875, 875, 875, 875, 875, 875, 3310119333857964822, 3521603523202978766] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_7_0_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_8.l suffix407 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_8.l ([2607135211351184458] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_7_0_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_8.r suffix408 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_8.r ([3668546931338110150] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_7_0_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_8.l suffix409 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_8.l ([918303132511901802] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_7_0_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_8.r suffix410 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_8.r ([0, 2111264632135562794, 1560418102364941654, 3155118586968676034, 3460958732668639106, 2152975131905891846, 3144109633606523746, 2444645113243113410, 2912922734000347338, 5, 3443049457854191738, 124851741832608794, 0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 823, 823, 823, 823, 823, 823, 875, 823, 875, 875, 875, 875, 875, 875, 875, 875, 2722922942894708290, 0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 823, 875, 875, 875, 823, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 5277328871931614, 168616509244731390, 2432892968265325394, 2693265954879577310, 1166309154818709674, 0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 2929999834804918266, 0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 1077524688701234942, 979619545705455614, 5, 2900941277140884654] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_7_0_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_8.l suffix545 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_7_0_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_8.r suffix545 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_8.r ([0, 5, 3492237485239441242, 3234243155880581874, 5, 3483326647904507978, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_7_0_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_8.l suffix552 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_8.l ([1941050757549660122] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_7_0_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_8.r suffix553 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_8.r ([0, 2571554064485303458, 2679446709467039034, 3292130576102675358, 3300926368368501850, 2382402974884529674, 2607547505232594554, 5, 3773831155640440226] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_7_0_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_8.l suffix562 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_7_0_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_8.r suffix562 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_8.r ([3092889926442686450] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_7_0_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_8.l suffix563 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_8.l ([1823068320362928554] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_7_0_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_8.r suffix564 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_8.r ([0, 1994530651151276570, 2381919078374710266, 5, 3290084957942192538, 3036471203385580638] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_0_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_8.l suffix570 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_0_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_8.r suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_7_0_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.l suffix571 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.l ([0, 1724877481164972430, 2364389087812460558, 243193171365676634, 2040130352971202726, 17, 2580561680922124694, 819653266178209986, 2418432446816965278, 1283524297103520134, 1931972712786812934, 270214381335409390, 1265510590372503702, 17, 17, 607983508699395982, 927739537995154774] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_7_0_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.l suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.l ([1868992522985595366] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_7_0_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.r suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.r ([2058143561054716486] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_7_0_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.l ([2463468159120818262] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_7_0_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.r suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.r ([2625597616588849334] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_7_0_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.l suffix593 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_7_0_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.r suffix626 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.r ([0, 823, 823, 875, 823, 823, 823, 823, 823, 875, 875, 875, 875, 875, 823, 875, 823, 823, 823, 823, 823, 823, 823, 823, 823, 875, 875, 875, 875, 875, 823, 875, 823] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_7_0_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.l suffix659 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 99, 875, 99, 875, 875, 875, 99, 875, 875, 875, 99, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_7_0_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.r suffix692 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.r ([0, 875, 875, 99, 99, 875, 823, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 875, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_7_0_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.l suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.l ([2022114652592743246] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_7_0_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.r suffix726 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.r ([2211265682063573942] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_7_0_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.l suffix727 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.l ([2661626327942849006] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_7_0_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.r suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.r ([2805741365418213966] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_7_0_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.l suffix729 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_7_0_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.r suffix762 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.r ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_7_0_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.l suffix795 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_7_0_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.r suffix827 = some suffix860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.r ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 99, 99, 875, 875, 875, 99, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix860
  | decide +kernel

theorem ok_root_7_0_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.l suffix860 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.l ([1418632131112989158] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_7_0_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.r suffix861 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.r ([1625797559118410310] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_7_0_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.l suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.l ([2004100563673448486] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_7_0_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.r suffix863 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.r ([2157222804740399238] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_7_0_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.l suffix864 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 21, 21, 1220473077662085734, 875, 17, 1091, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_0_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.r suffix890 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.r ([0, 823, 823, 99, 99, 823, 823, 823, 823, 875, 875, 875, 875, 875, 823, 875, 823, 900717134793831310, 823, 99, 99, 823, 823, 823, 99, 927738595127464970, 1035824968920577058, 875, 99, 875, 823, 875, 823] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_7_0_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.l suffix923 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.l ([0, 875, 99, 99, 99, 875, 99, 875, 99, 875, 99, 875, 99, 875, 875, 875, 99, 1679840703442792718, 99, 99, 99, 875, 99, 99, 1091, 99, 1091, 99, 875, 99, 875, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_7_0_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.r suffix955 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_7_0_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.l suffix988 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.l ([1589768556175606638] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_7_0_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.r suffix989 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.r ([1787926776336372686] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_7_0_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.l suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.l ([2193251421588423118] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_7_0_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.r suffix991 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.r ([2337366437622473278] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_7_0_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.l suffix992 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 17, 1091, 875, 875, 875, 875, 1091, 1091, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_7_0_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.r suffix1016 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.r ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 1259, 875, 875, 875, 875, 875, 875, 954760055452710026, 1062846429245822106, 875, 1091, 875, 875, 875, 875, 17, 1098875097415742738, 1091, 1091, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_7_0_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.l suffix1049 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.l ([0, 875, 875, 875, 99, 875, 875, 875, 875, 875, 875, 1091, 875, 875, 875, 875, 875, 1091, 875, 1091, 99, 875, 875, 875, 99, 1091, 1091, 1091, 1091, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_7_0_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.r suffix1082 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.r ([0, 99, 99, 99, 99, 875, 99, 99, 99, 875, 875, 875, 99, 875, 875, 875, 99, 99, 99, 99, 99, 99, 99, 99, 99, 875, 1091, 99, 99, 875, 875, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_7_0_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.r suffix588 = some suffix1115 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.r suffix589 = some suffix1115
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_7_0_8_b17_b0
            · exact ok_root_7_0_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_7_0_8_b17_b2
            · exact ok_root_7_0_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_7_0_8_b17_b4
            · exact ok_root_7_0_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_7_0_8_b17_b6
            · exact ok_root_7_0_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_7_0_8_b17_b8
            · exact ok_root_7_0_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_7_0_8_b17_b10
            · exact ok_root_7_0_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_7_0_8_b17_b12
            · exact ok_root_7_0_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_7_0_8_b17_b14
            · exact ok_root_7_0_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_7_0_8_b17_b16
            · exact ok_root_7_0_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_7_0_8_b17_b18
            · exact ok_root_7_0_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_0_8_b17_b20
            · exact ok_root_7_0_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_7_0_8_b17_b22
            · exact ok_root_7_0_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
            · exact ok_root_7_0_8_b17_b24
            · exact ok_root_7_0_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_7_0_8_b17_b26
            · exact ok_root_7_0_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_7_0_8_b17_b28
            · exact ok_root_7_0_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_7_0_8_b17_b30
            · exact ok_root_7_0_8_b17_b31

theorem ok_root_7_0_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_8.l suffix1115 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_8.l ([2035058815233167606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_7_0_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_8.r suffix1116 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_8.r ([0, 2976597316784906246, 3138779662455021574, 3444760743580442630, 3093480359460581526, 0, 99, 99, 4187749472300232710, 99, 875, 99, 4277025461931954742, 4330980696513401462, 875, 99, 4304799125071057014, 4349826325167886478, 875, 875, 5, 4330901445835494182, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3727916161011356038, 3328159656925204622, 3463267533775364318, 3972060449406930950, 3521392581093102158, 0, 875, 1091, 1091, 4439854337241633046, 875, 875, 875, 5, 1091, 1091, 1091, 1091, 875, 875, 1091, 99, 99, 99, 99, 99, 99, 99, 99, 875, 1091, 1091, 1091, 875, 875, 875, 875, 5, 3835848251190285270, 2535156137416826886, 2661318447851601926, 1, 2976297940678393862, 0, 99, 99, 99, 99, 1091, 99, 99, 875, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2994180913561165830, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2814748732788826174, 2931842181115052182, 3219800321200209926, 3354952264456691718, 0, 1091, 99, 99, 875, 99, 99, 1091, 1091, 1091, 875, 875, 1091, 1091, 99, 99, 1091, 99, 99, 1091, 1091, 1091, 1091, 875, 1091, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3647642981780992006, 3935776635021750302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_7_0_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.r T4_0.l T5_8.l suffix1333 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.r T4_0.l T5_8.l ([0, 8161818520512106, 1489591962750817474, 8601438504069194, 2128992609018844954, 21, 8672095815522090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_7_0_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.l suffix1341 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 823, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_7_0_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.r suffix1363 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.r ([0, 823, 823, 823, 823, 823, 823, 823, 823, 875, 823, 875, 823, 875, 823, 875, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_7_0_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.l suffix1396 = some suffix1419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.l ([0, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875, 875] ++ tail) = some tail from by
      intro tail
      rfl) suffix1419
  | decide +kernel

theorem ok_root_7_0_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.r suffix1419 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.r ([0, 823, 823, 875, 823, 823, 823, 875, 823, 875, 823, 875, 875, 875, 823, 875, 875, 823, 823, 99, 99, 823, 823, 875, 823, 875, 823, 875, 99, 875, 823, 875, 823] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_7_0_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.l ([5904904822402222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_7_0_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.r suffix1453 = some suffix1472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.r ([0, 823, 823, 823, 823, 823, 875, 823, 875, 823, 875, 823, 823, 823, 823, 823, 875, 823, 823] ++ tail) = some tail from by
      intro tail
      rfl) suffix1472
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_06
