import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_08.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.r suffix3787 = some suffix3804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.l T4_0.r T5_4.r ([0, 3825352258677231622, 4500008333459750918, 3501734744955351046, 3789657103643275270, 3852391191315169286, 4345980867050005278, 3717248386583867398, 4202867625924464646, 4184747812014215174, 4608023832553103974, 3771958939415040006, 4366028946872524806, 4327966031228839306, 4176386249624645638, 4512611893754394026, 4607795408493256862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3804
  | decide +kernel

theorem ok_root_9_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.l suffix3804 = some suffix3805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.l ([2974451638153918438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3805
  | decide +kernel

theorem ok_root_9_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.r suffix3805 = some suffix4059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.l T5_4.r ([0, 2417883327781400966, 0, 1625795211269239574, 1125895781571950018, 2220111895111577822, 279, 981780559220151922, 13, 1499632711939527802, 363, 363, 2030697497441071550, 363, 1107881666044220642, 648514641558107954, 1661762650092073598, 1166428306765665506, 13, 363, 13, 2084608082791187586, 13, 13, 363, 363, 363, 363, 13, 13, 13, 1490528755829044538, 3011822260735242246, 0, 279, 279, 279, 279, 13, 279, 13, 279, 2615813648412569630, 279, 279, 279, 2255886026054562014, 1787924711913550326, 5, 279, 13, 279, 13, 279, 13, 13, 13, 279, 2859025097144569862, 2534880084481028614, 3173780504138158086, 279, 13, 2120742432708727622, 13, 2687932103084306782, 1274215235975542346, 13, 2120540122418475926, 0, 5, 1715173629970346846, 5, 5, 5, 5, 5, 1570733604407866538, 5, 5, 5, 5, 13, 363, 13, 2489695395374952622, 13, 13, 2093115530654249662, 363, 5, 2586623521333443118, 1134587226596832498, 5, 0, 363, 363, 363, 363, 729579820689642938, 234184003483686970, 1481293913393197998, 792630095335339426, 363, 363, 363, 363, 558109491388741394, 8740843057494386, 5, 639121473813870322, 363, 363, 363, 363, 13, 363, 1571752101439034078, 363, 363, 363, 363, 363, 414327893993002850, 363, 1310165932168967282, 363, 0, 5, 5, 5, 5, 1475, 5, 5, 5, 2921614546827038726, 3155458873229971462, 5, 5, 2858256833728999574, 5, 5, 5, 0, 1475, 1207, 2957397426584899590, 279, 5, 1625382567312094022, 5, 2345536312649445710, 1475, 363, 1475, 1207, 1475, 1207, 1475, 1475, 2786774478158237702, 363, 3164536239482867718, 1207, 2300895539643805902, 1787845495704310430, 2822785631610810374, 2634047296940969990, 363, 363, 1475, 1207, 1475, 1475, 1475, 1475, 1544159186638599442, 423316818493437938, 2345386590123061870, 1715216619015238690, 13, 2201209092044179146, 13, 2858466356937516090, 13, 13, 2708787638805224078, 0, 363, 363, 363, 363, 13, 363, 13, 363, 363, 363, 363, 363, 363, 363, 1427636707439367226, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 13, 363, 13, 363, 3253072283253102698, 0, 363, 363, 3425718157773647878, 3520389949216981102, 13, 2183599313696703554, 13, 2822820189806047734, 363, 363, 3528879251740102662, 363, 2408981647450960054, 363, 3029726879905714182, 1475, 13, 363, 13, 3520143659072889558, 13, 13, 363, 363, 3988148996226801670, 363, 13, 363, 13, 13, 13, 1255840197894834426, 13, 2156199483697862074] ++ tail) = some tail from by
      intro tail
      rfl) suffix4059
  | decide +kernel

theorem ok_root_9_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.l suffix4059 = some suffix4060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.l ([3452299426591142310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4060
  | decide +kernel

theorem ok_root_9_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.r suffix4060 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_9.r T4_0.r T5_4.r ([0, 3245539288610770950, 3308624490169561094, 3510803186542899206, 2813786602004353278, 3308194352626216966, 0, 5, 279, 279, 5, 279, 279, 5, 3325919175230091286, 3582316525462941702, 5, 5, 5, 3380366193120972806, 279, 279, 3110589697990692870, 3110712525691883526, 3362492227408752646, 3452081185830342662, 3618529602675748870, 3798392259015454726, 5, 1475, 3398222399260921862, 3636350367282204678, 5, 2669430079045497126, 3218297848583663622, 3443670425868820894, 13, 3636912436985532422, 0, 3574003037488984070, 3808119497658638342, 3897875225851600902, 13, 3362931190841683974, 3547148239326253062, 3690692449609748486, 4023703521016705030, 4086516721877221382, 3317491449716011014, 3407615841216638982, 3618863223521128454, 13, 4132342937443246166, 4177071576957075462, 13, 4014872024805408774, 4599978847799410694, 4473693906779226118, 13, 3745341232359719006, 3907066756743405574, 4005565706890539014, 2903484760715498142, 3502094230002085894] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_9_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.l suffix4124 = some suffix4129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.l ([0, 3995061279055148030, 3100176835619583074, 4183851193651193482, 4193446940190438618] ++ tail) = some tail from by
      intro tail
      rfl) suffix4129
  | decide +kernel

theorem ok_root_9_0_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.l suffix4130 = some suffix4131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.l ([3706470606795306786] ++ tail) = some tail from by
      intro tail
      rfl) suffix4131
  | decide +kernel

theorem ok_root_9_0_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.r suffix4131 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_9_0_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.l suffix4163 = some suffix4164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4164
  | decide +kernel

theorem ok_root_9_0_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.r suffix4164 = some suffix4165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.r ([3526326313766160442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4165
  | decide +kernel

theorem ok_root_9_0_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.l suffix4165 = some suffix4190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.l ([0, 2668148505939276774, 363, 3091249273631666806, 363, 5, 363, 5, 2470288897632891870, 2379540254269290306, 2865568460110976410, 1983759769562281802, 5, 3082083856220681022, 363, 3572721000443277686, 363, 2452388642300097486, 363, 2965535022867542550, 363, 363, 3378191928082896290, 2073524031997810666, 2712656998624425346] ++ tail) = some tail from by
      intro tail
      rfl) suffix4190
  | decide +kernel

theorem ok_root_9_0_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.r suffix4190 = some suffix4223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 2172612028483000114, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix4223
  | decide +kernel

theorem ok_root_9_0_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.l suffix4223 = some suffix4224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.l ([3563348505764295486] ++ tail) = some tail from by
      intro tail
      rfl) suffix4224
  | decide +kernel

theorem ok_root_9_0_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.r suffix4224 = some suffix4256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.r ([0, 363, 363, 17, 1207, 2785127609845937022, 363, 3334223639800181190, 1207, 17, 363, 17, 2721655444735825226, 1207, 17, 17, 363, 363, 17, 363, 363, 363, 4013708580447318078, 363, 363, 363, 17, 17, 3198302857887225138, 363, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4256
  | decide +kernel

theorem ok_root_9_0_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.l suffix4256 = some suffix4256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4256
  | decide +kernel

theorem ok_root_9_0_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.r suffix4256 = some suffix4257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.r ([2909333670729100310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4257
  | decide +kernel

theorem ok_root_9_0_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.l suffix4257 = some suffix4257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4257
  | decide +kernel

theorem ok_root_9_0_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.r suffix4257 = some suffix4258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4258
  | decide +kernel

theorem ok_root_9_0_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.l suffix4258 = some suffix4259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.l ([2631060041703381442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4259
  | decide +kernel

theorem ok_root_9_0_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.r suffix4259 = some suffix4260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.r ([2171552460050385998] ++ tail) = some tail from by
      intro tail
      rfl) suffix4260
  | decide +kernel

theorem ok_root_9_0_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.l suffix4260 = some suffix4261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4261
  | decide +kernel

theorem ok_root_9_0_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.r suffix4261 = some suffix4262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.r ([3044441581914503642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4262
  | decide +kernel

theorem ok_root_9_0_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.l suffix4262 = some suffix4282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.l ([0, 4111794231107118602, 363, 363, 4327967107199165506, 363, 4562154094901273262, 363, 17, 363, 17, 21, 363, 17, 4336973676317222570, 363, 363, 17, 3526326245607590578, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4282
  | decide +kernel

theorem ok_root_9_0_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.r suffix4282 = some suffix4315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 17, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix4315
  | decide +kernel

theorem ok_root_9_0_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.l suffix4315 = some suffix4316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.l ([3922642493210011442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4316
  | decide +kernel

theorem ok_root_9_0_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.r suffix4316 = some suffix4317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.l T4_0.l.r T5_4.r.r ([3580369050680060378] ++ tail) = some tail from by
      intro tail
      rfl) suffix4317
  | decide +kernel

theorem ok_root_9_0_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.l suffix4317 = some suffix4344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.l ([0, 4607274911436561818, 363, 4526696759992070150, 363, 3711779736628731250, 363, 3954657663689685890, 363, 3706471027467228778, 363, 3733492273957766914, 2775522649684235898, 3396101783175331838, 3710971247689895390, 4607639851157839198, 363, 4607611428279993038, 363, 3797585624600677682, 363, 4139454576241073118, 363, 3368700335682325386, 3787534916537460938, 3671010180615798782, 4120798333117066930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4344
  | decide +kernel

theorem ok_root_9_0_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.r suffix4344 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_9_0_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.l suffix4377 = some suffix4378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.l ([4400022073174854070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4378
  | decide +kernel

theorem ok_root_9_0_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.r suffix4378 = some suffix4411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.l T3_9.l.r T4_0.l.r T5_4.r.r ([0, 363, 363, 17, 363, 363, 363, 4607673189507780758, 363, 363, 363, 17, 363, 363, 363, 17, 363, 363, 363, 17, 363, 363, 363, 4607637507983622958, 363, 363, 363, 17, 363, 363, 363, 17, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix4411
  | decide +kernel

theorem ok_root_9_0_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.l suffix4411 = some suffix4412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.l ([3305649807436966706] ++ tail) = some tail from by
      intro tail
      rfl) suffix4412
  | decide +kernel

theorem ok_root_9_0_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.r suffix4412 = some suffix4413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.l T5_4.r.r ([3071462717326191822] ++ tail) = some tail from by
      intro tail
      rfl) suffix4413
  | decide +kernel

theorem ok_root_9_0_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.l suffix4413 = some suffix4413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4413
  | decide +kernel

theorem ok_root_9_0_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.r suffix4413 = some suffix4414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.l T4_0.l.r T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4414
  | decide +kernel

theorem ok_root_9_0_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.l suffix4414 = some suffix4415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.l ([3053448291986885766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4415
  | decide +kernel

theorem ok_root_9_0_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.r suffix4415 = some suffix4416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.l T5_4.r.r ([2576066929460113206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4416
  | decide +kernel

theorem ok_root_9_0_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.l suffix4416 = some suffix4417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4417
  | decide +kernel

theorem ok_root_9_0_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.r suffix4417 = some suffix4418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.r.r T3_9.l.r T4_0.l.r T5_4.r.r ([3170541758645726010] ++ tail) = some tail from by
      intro tail
      rfl) suffix4418
  | decide +kernel

theorem ok_root_9_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r suffix4129 = some suffix4418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.r T3_9.l T4_0.l T5_4.r suffix4130 = some suffix4418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_9_0_4_b9_b0
            · exact ok_root_9_0_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_9_0_4_b9_b2
            · exact ok_root_9_0_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4190)
            · exact ok_root_9_0_4_b9_b4
            · exact ok_root_9_0_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4224)
            · exact ok_root_9_0_4_b9_b6
            · exact ok_root_9_0_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
            · exact ok_root_9_0_4_b9_b8
            · exact ok_root_9_0_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4257)
            · exact ok_root_9_0_4_b9_b10
            · exact ok_root_9_0_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_9_0_4_b9_b12
            · exact ok_root_9_0_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_9_0_4_b9_b14
            · exact ok_root_9_0_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4282)
            · exact ok_root_9_0_4_b9_b16
            · exact ok_root_9_0_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
            · exact ok_root_9_0_4_b9_b18
            · exact ok_root_9_0_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
            · exact ok_root_9_0_4_b9_b20
            · exact ok_root_9_0_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
            · exact ok_root_9_0_4_b9_b22
            · exact ok_root_9_0_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_9_0_4_b9_b24
            · exact ok_root_9_0_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
            · exact ok_root_9_0_4_b9_b26
            · exact ok_root_9_0_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
            · exact ok_root_9_0_4_b9_b28
            · exact ok_root_9_0_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
            · exact ok_root_9_0_4_b9_b30
            · exact ok_root_9_0_4_b9_b31

theorem ok_root_9_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.l suffix4418 = some suffix4418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4418
  | decide +kernel

theorem ok_root_9_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.r suffix4418 = some suffix4427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.l T4_0.r T5_4.r ([0, 17, 17, 4003707569241969606, 17, 17, 17, 4012714219830216266, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4427
  | decide +kernel

theorem ok_root_9_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.l suffix4427 = some suffix4430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.l ([0, 5, 2866595048575727058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4430
  | decide +kernel

theorem ok_root_9_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.r suffix4430 = some suffix4631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.l T5_4.r ([0, 2311825405721443142, 0, 363, 363, 1669254896676763066, 363, 557652764105013346, 44321700270701186, 5, 647619237895911482, 1290697844947605746, 363, 1758852295278892850, 1416578852447475962, 5, 494079534362352338, 5, 980274728532498714, 363, 363, 363, 363, 8679390288247154, 363, 1134042641353143874, 363, 363, 363, 1740662035038459866, 363, 494158510221146778, 7813868452691150, 1151446501176457226, 602060286403762842, 2748234924308822270, 0, 1475, 1207, 1475, 1207, 1475, 1475, 1475, 1475, 5, 1956685386650105642, 5, 2586767195031680242, 5, 5, 5, 1475, 1475, 363, 1475, 1207, 1475, 1475, 1475, 1475, 2469840580180440338, 363, 3136021344299250414, 1475, 5, 1475, 1475, 1475, 1264426819017242506, 134428018473958050, 5, 0, 5, 5, 1475, 5, 5, 5, 5, 1475, 1475, 1475, 5, 5, 5, 746636685357348874, 5, 1475, 5, 5, 1965481187614366106, 1398080617281944522, 2685511813176489666, 2226048143269189946, 655865789852122090, 5, 1434583827799292162, 2933127592485363122, 0, 363, 363, 363, 363, 8749047052770034, 363, 2113780323928915366, 363, 363, 363, 363, 363, 7905806765874478, 363, 2158359279407464198, 363, 363, 363, 363, 363, 13, 363, 13, 363, 363, 363, 363, 363, 2217473311069327358, 363, 2496172875794898846, 363, 3508911200765213378, 0, 363, 363, 3382436826777123334, 363, 2451141393939168226, 363, 1475, 1475, 3040101999489056054, 363, 3323661839585180430, 2922841730623122414, 2477815983725608166, 2036304890648592050, 2779302218388470562, 1475, 363, 363, 3720254773974821558, 363, 2716985597707582486, 363, 3049860544253721274, 2707547390410656698, 3517315803185335950, 363, 3670438590308453322, 363, 2828986249719303706, 363, 3211343617595473026, 2832878521401814522, 1107133576819767698, 8440226505801166, 2582053599055968986, 1947094361686580314, 2072604277636070918, 0, 1141147294153444798, 363, 1910779105447455554, 363, 1, 1, 1173199754615823146, 565231624739638838, 1, 1694250511062412790, 1, 1, 363, 2986340403230519294, 363, 1, 1, 2509411558123565054, 2153834252443095038, 1, 1, 1, 1, 3377706987839027466, 2837273444460690986, 844708294902398542, 268370971963838462, 2163726364480370858, 1995970551943790150] ++ tail) = some tail from by
      intro tail
      rfl) suffix4631
  | decide +kernel

theorem ok_root_9_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.l suffix4631 = some suffix4632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.l ([3288759255942821378] ++ tail) = some tail from by
      intro tail
      rfl) suffix4632
  | decide +kernel

theorem ok_root_9_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.r suffix4632 = some suffix4705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_9.r T4_0.r T5_4.r ([0, 3298475425080013206, 0, 5, 3244371257738654094, 5, 5, 1475, 5, 5, 5, 3600190392323960838, 1475, 17, 1475, 1475, 5, 5, 17, 17, 5, 1475, 5, 3941571169546661918, 5, 0, 5, 5, 5, 5, 1475, 5, 5, 1475, 5, 5, 5, 3189013634277701098, 5, 5, 3978069647252517038, 0, 3924255717094567942, 4455034020718456838, 17, 3398152133378035718, 1475, 3771475991096381446, 17, 17, 17, 3501102344207069334, 1475, 17, 4401381745051492358, 4608023978112590390, 17, 3726817664550875142, 3107923554855369242, 4158644345600139270, 17, 17, 17, 4095225179682721798, 3152524483361475434, 17, 4607540346949808150, 3092056200842310126, 2572488003289086318, 3690436774561050638, 3247101238767512158, 2554021288217672474, 3563180530553844566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4705
  | decide +kernel

theorem ok_root_9_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.l suffix4705 = some suffix4708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.l ([0, 4608093638237316370, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4708
  | decide +kernel

theorem ok_root_9_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.r suffix4708 = some suffix4783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.l T5_4.r ([0, 4158783993226397058, 3609011231564053018, 4608836273130267302, 4086023545137305514, 13, 3029040193531504818, 13, 3609723070620083754, 4607539613904050482, 3581018700238560382, 4607531259832682018, 4273922261045664370, 3861146194007046798, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 13, 363, 13, 363, 363, 363, 363, 3626630377117850258, 363, 13, 363, 13, 363, 4554608179058729894, 0, 363, 363, 4581507422129251166, 4140014269050271410, 13, 363, 13, 3906574107794302306, 363, 363, 4607786518580286770, 363, 363, 363, 4608520163612361494, 363, 3590918063354239346, 13, 4031712536922675410, 363, 4049436999369636210, 13, 363, 13, 3500942467035831186, 3333734025343802534, 3806119491109133234, 3235238704742145294, 3725796941440064194] ++ tail) = some tail from by
      intro tail
      rfl) suffix4783
  | decide +kernel

theorem ok_root_9_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.l suffix4783 = some suffix4783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4783
  | decide +kernel

theorem ok_root_9_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.r suffix4783 = some suffix4784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.l T4_0.r T5_4.r ([4535393260215887658] ++ tail) = some tail from by
      intro tail
      rfl) suffix4784
  | decide +kernel

theorem ok_root_9_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.l suffix4784 = some suffix4784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4784
  | decide +kernel

theorem ok_root_9_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.r suffix4784 = some suffix4801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.l T5_4.r ([0, 13, 13, 13, 2362709758484916866, 13, 0, 363, 13, 13, 363, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4801
  | decide +kernel

theorem ok_root_9_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.l suffix4801 = some suffix4801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4801
  | decide +kernel

theorem ok_root_9_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r suffix4801 = some suffix4805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_9.r T4_0.r T5_4.r ([0, 13, 3780675138264187954, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4805
  | decide +kernel

theorem ok_root_9_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.l suffix4805 = some suffix4807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.l ([0, 4607240450982717794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4807
  | decide +kernel

theorem ok_root_9_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.r suffix4807 = some suffix4889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.l T5_4.r ([0, 3787534032729660330, 3449764284303793646, 3904627717480720706, 3625404712599853930, 4441156169148890546, 0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 2991535555294010606, 363, 3464066096431111130, 363, 13, 363, 13, 363, 2946117444025982430, 363, 3396099243625159910, 363, 2595254169749167750, 363, 3144284340498734414, 363, 4363994020739491922, 0, 363, 363, 17, 363, 363, 363, 4607619530059015546, 363, 17, 363, 17, 3904627863781497482, 363, 17, 363, 4013065498060135050, 363, 3904935375528794786, 3932510242767755754, 363, 3932299488646928930, 3432092967941184638, 3787780169498893274, 363, 3778729178715659130, 3368699807912856670, 3188555926173523366, 17, 3197562807148334606, 2864314207657558014, 17, 3278627712512617614, 3850584007322377662, 3270165287810375078, 3688454850149907702, 3760977181577060038, 3036417284974321262, 3688779575782808902, 3296642025734037166, 2972725548033253334, 3377706578529844718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4889
  | decide +kernel

theorem ok_root_9_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.l suffix4889 = some suffix4889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4889
  | decide +kernel

theorem ok_root_9_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.r suffix4889 = some suffix4892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.l T4_0.r T5_4.r ([0, 4039735397454219426, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4892
  | decide +kernel

theorem ok_root_9_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.l suffix4892 = some suffix4893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.l ([3081895914872097862] ++ tail) = some tail from by
      intro tail
      rfl) suffix4893
  | decide +kernel

theorem ok_root_9_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.r suffix4893 = some suffix4984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.l T5_4.r ([0, 2812128538786671734, 0, 363, 363, 363, 363, 13, 363, 13, 363, 2915197023569858558, 363, 3310946176700559286, 363, 1, 1, 13, 363, 13, 363, 13, 363, 1, 1, 13, 363, 1, 13, 3977980300300510954, 0, 3428224485653494834, 363, 4608476105720652542, 363, 13, 363, 13, 13, 3670785546435677750, 363, 4607267943684056650, 3638913161562504550, 13, 2703105363027058454, 3351267467668499562, 3053955125701856654, 13, 363, 13, 13, 13, 13, 2973507885427858694, 3689052460875258714, 13, 13, 13, 13, 2429146648059739222, 2495695452001390590, 0, 1, 1, 3238682458248200190, 363, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3481288922164825090, 3472280210864222090, 1452253630037176318, 2104905555719729150, 2640178113018322550, 2531863023681097674, 13, 3405935531312651582, 2379054672691732478, 3197746572964347902, 1, 2406339015428890622] ++ tail) = some tail from by
      intro tail
      rfl) suffix4984
  | decide +kernel

theorem ok_root_9_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.l suffix4984 = some suffix4984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4984
  | decide +kernel

theorem ok_root_9_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.r suffix4984 = some suffix4991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_9.r T4_0.r T5_4.r ([0, 4021864008304740854, 2941972065805285938, 3733489410594736994, 3652424132449098490, 3643418406940466230, 3733761176481443318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4991
  | decide +kernel

theorem ok_root_9_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_9 T2_8 T3_9 T4_0 T5_4 suffix2973 = some suffix4991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_9 T4_0 T5_4 suffix2974 = some suffix4991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3805)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4430)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4784)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
