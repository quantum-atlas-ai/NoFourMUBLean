import MUB6Joint.FirstArithmetic.Parts.Slab11_07.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_3_11_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_3.r.r T5_11.r.r suffix4890 = some suffix4923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_7.l.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_7.l.r T3_11.l.r T4_3.r.r T5_11.r.r ([0, 2847, 2827, 2831, 2827, 2851, 2827, 2831, 2827, 1160199202141671406, 1390704449789968382, 2835, 2847, 1731654698343165566, 1723482612780191742, 2851, 2827, 2363205458552823070, 2463000811144224126, 2839, 2839, 2560703929022827654, 2696836190233443998, 2839, 2839, 2020782198672977262, 2057940855557316598, 2839, 2940848005902957758, 9, 2318313944979132022, 2894172156321524514, 3093319533454122206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4923
  | decide +kernel

theorem ok_root_11_3_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.l T4_3.r T5_11.r suffix4250 = some suffix4923 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_7.l T3_11.l T4_3.r T5_11.r suffix4251 = some suffix4923
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4638)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4502)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4377)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4281)
            · exact ok_root_11_3_11_b19_b0
            · exact ok_root_11_3_11_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4344)
            · exact ok_root_11_3_11_b19_b2
            · exact ok_root_11_3_11_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4438)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4405)
            · exact ok_root_11_3_11_b19_b4
            · exact ok_root_11_3_11_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4469)
            · exact ok_root_11_3_11_b19_b6
            · exact ok_root_11_3_11_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4570)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4504)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4503)
            · exact ok_root_11_3_11_b19_b8
            · exact ok_root_11_3_11_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4537)
            · exact ok_root_11_3_11_b19_b10
            · exact ok_root_11_3_11_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4572)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4571)
            · exact ok_root_11_3_11_b19_b12
            · exact ok_root_11_3_11_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4605)
            · exact ok_root_11_3_11_b19_b14
            · exact ok_root_11_3_11_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4800)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4717)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4657)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4643)
            · exact ok_root_11_3_11_b19_b16
            · exact ok_root_11_3_11_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4686)
            · exact ok_root_11_3_11_b19_b18
            · exact ok_root_11_3_11_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4743)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4718)
            · exact ok_root_11_3_11_b19_b20
            · exact ok_root_11_3_11_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4767)
            · exact ok_root_11_3_11_b19_b22
            · exact ok_root_11_3_11_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4863)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4802)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4801)
            · exact ok_root_11_3_11_b19_b24
            · exact ok_root_11_3_11_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4831)
            · exact ok_root_11_3_11_b19_b26
            · exact ok_root_11_3_11_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4865)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4864)
            · exact ok_root_11_3_11_b19_b28
            · exact ok_root_11_3_11_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4890)
            · exact ok_root_11_3_11_b19_b30
            · exact ok_root_11_3_11_b19_b31

theorem ok_root_11_3_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_11.l suffix4923 = some suffix4923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4923
  | decide +kernel

theorem ok_root_11_3_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_11.r suffix4923 = some suffix4924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_11.r ([2477778917689569278] ++ tail) = some tail from by
      intro tail
      rfl) suffix4924
  | decide +kernel

theorem ok_root_11_3_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_3.r T5_11.l suffix4924 = some suffix4925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_11.r T4_3.r T5_11.l ([2864297099605101482] ++ tail) = some tail from by
      intro tail
      rfl) suffix4925
  | decide +kernel

theorem ok_root_11_3_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_3.r T5_11.r suffix4925 = some suffix5085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_11.r T4_3.r T5_11.r ([0, 1945562844793965814, 0, 1, 1, 1270022917902085654, 1, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1477188792080543670, 1577432775069790206, 1, 17, 1, 1, 1, 1306632436270452734, 1, 1, 1, 2476987193053686474, 0, 17, 1684353212462739198, 17, 2855288128429001370, 17, 17, 1540238581886233950, 2513476359114698750, 2296842735622134362, 2827, 17, 1, 17, 2675144253632494918, 2296843327756676182, 4102785739330117370, 4494598919872747898, 4607558467711364826, 17, 2657165820415062014, 3967677037324028834, 1927548402274242286, 2827, 2855, 2827, 2278828893868793398, 2306650309124345854, 17, 3868597741256023910, 2486345685551615998, 3242624194472939518, 1594282338859937766, 1757734659935924222, 2431951083941240150, 0, 1067360813585670134, 1, 1927547651431439534, 2589957619253334014, 1, 1, 17, 2306068959963922430, 1, 1, 1414190172638748670, 1834144843176914942, 1, 1, 1963576378577985350, 1, 1612912094169935870, 1722171969670909950, 2855, 2827, 2036047938374016870, 1, 2882310710832627110, 3054449272074211326, 1469443234071384014, 1, 2144758379589082758, 2827, 1, 1, 2468885473925619150, 2523680039622184886, 1, 3180672855250137086, 2954642250717458142, 3028031443999621118, 4003707855741283154, 0, 3206570824742309390, 3406509322409811966, 4607470663780484962, 2843, 17, 3450731670961786878, 4608441601027656354, 2622114144515943942, 2843, 4184510692888316490, 2843, 2757001999083695494, 2883933452504182606, 3833053905604074242, 4257530376779803878, 3582000774954920882, 4006693016697126374, 21, 4610262512708778042, 3663583824771034438, 3019437720777772026, 3227561570969050542, 4131923070365649122, 4610627583922313866, 3163904219998317854, 4159401394951785194, 3315944730954256382, 4284191489348497198, 2758615566755892902, 3289336772783786754, 0, 2280434102956371406, 2317333197787541486, 2851, 2827, 2478354837430562126, 2524032518997561022, 3180792813091556274, 3370770160169610542, 2073611438876192182, 2047257949043994470, 2659061411701460054, 2827, 1, 2793923041198713886, 2884627845637057894, 9, 2777184058996034974, 3389040289621731906, 3655693239703694258, 2830769823328136462, 3325638016758262410, 3501964007854558098, 2479928908583669142, 2947810688621652762, 3092629108872080462, 3092180551078079494, 3618652625700031806] ++ tail) = some tail from by
      intro tail
      rfl) suffix5085
  | decide +kernel

theorem ok_root_11_3_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.l T4_3.l T5_11.l suffix5085 = some suffix5085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.l T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5085
  | decide +kernel

theorem ok_root_11_3_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.l T4_3.l T5_11.r suffix5085 = some suffix5085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.l T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5085
  | decide +kernel

theorem ok_root_11_3_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.l T4_3.r T5_11.l suffix5085 = some suffix5089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.l T4_3.r T5_11.l ([0, 50445427392116738, 1234522271574391418, 1488346763826329354] ++ tail) = some tail from by
      intro tail
      rfl) suffix5089
  | decide +kernel

theorem ok_root_11_3_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.l T4_3.r T5_11.r suffix5089 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.l T4_3.r T5_11.r ([0, 6407203928492810, 21, 0, 21, 21, 5444169165576906, 6186919694822338, 5382784800857382, 6037638811930054, 4819937990204446, 5729689816571158, 21, 21, 5435372062072142, 6142929675480590, 6020535770160270, 6688583945825638, 5677651368385274, 6644543485643846, 5567879763672606, 6363359732149998, 347463185109875758, 6152261955821134, 6108333131332742, 6855456021122438, 420166810805624126, 6556589824704358, 0, 6960435066367214, 21, 21, 6643826779369046, 7601896962519030, 21, 21, 7672986774916598, 62845681911513086, 7172055264628734, 359111898036101118, 61443605660422142, 593769059976896510, 21, 205585044245344254, 566518866446036990, 222992778884362238, 0, 4784967590428366, 5584845563584334, 662186930175212654, 5021835447721766, 374501773898334206, 5, 680227364281515886, 5, 5668098790678510, 644937194028097486, 9, 375306710621843374, 1171603852143492118, 816439305491029574, 1113764747338104462, 1730093817035209706, 1550411339060862310, 9, 871001139795058286, 1460814137967926686, 0, 24350773553238014, 1, 132269669601636350, 502575599988641790, 1, 1, 744363282536628222, 970536501402267646, 240742968144293886, 1, 1, 1, 502216101365657598, 728072781133352958, 745454092215963646, 1070662419532206078, 943234535584673790, 1, 1352982532960563126, 1489022178150903806, 736649099845464062, 971512953186111486, 1281241512372023150, 1335970245262692350, 6925515641658122, 21, 961565017767451958, 818354813836111870, 0, 168555025171197206, 7251859372813990, 591779006575409810, 7577434729999742, 673441358666886766, 1415778858953890466, 1182400635420069006, 673159926640712698, 241667325737496134, 1114960719635893574, 1686839141266614610, 1561710032215411458, 2047557574552873706, 0, 53180053991669758, 189149699117711254, 1175437073604156942, 584204535729639422, 882035195241906174, 882061883171106806, 1355581032178573214, 242656212377964542, 854688304247574470, 1125519339106934782, 1652819285611453614, 17, 2057597876649987294, 2202257796156906862, 1769033214604143982, 17, 1768606775891308070, 0, 9, 9, 1785530836824345614, 2136582720362253266, 9, 9, 0, 1115206958700138366, 1219444518421581822, 1678323599802289710, 1733417207277076478, 1605720905695317598, 1534340232954531838, 2101178059400236358, 2111095078756274038, 1507160365553798750, 1480934281866153982, 1903116407049424262, 1858774855447236422, 9, 1787329053729800078, 2354162473631427638, 2454292248792809046, 9, 9, 2624672630763277654, 9, 2111614177093250686, 9, 1282262056731290202, 1053558673170828542, 2309306084300631118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_11_3_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.r T4_3.l T5_11.l suffix5250 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_11_3_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.r T4_3.l T5_11.r suffix5250 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.r T4_3.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_11_3_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.r T4_3.r T5_11.l suffix5250 = some suffix5250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_11.r T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5250
  | decide +kernel

theorem ok_root_11_3_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.r T4_3.r T5_11.r suffix5250 = some suffix5280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_11.r T4_3.r T5_11.r ([0, 2271048027457510902, 0, 1, 1, 1279961681181941758, 1, 1, 1, 1, 1, 1, 1, 1893141663332675198, 1875909498810732542, 1, 2226232010818567622, 1, 1758385466692718182, 1, 1, 3046448585419567038, 2182549315789901542, 0, 1, 2362070101129784502, 2398758141268356670, 2578532699046538622, 2164588630140661310, 2732270873017674934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5280
  | decide +kernel

theorem ok_root_11_3_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_11.v).add T4_3.v).add T5_11.v) T1_11 T2_7 T3_11 T4_3 T5_11 suffix3942 = some suffix5280 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_7 T3_11 T4_3 T5_11 suffix3943 = some suffix5280
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4228)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4216)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4199)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3950)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3944)
            · exact ok_root_11_3_11_b0
            · exact ok_root_11_3_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3964)
            · exact ok_root_11_3_11_b2
            · exact ok_root_11_3_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4200)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4199)
            · exact ok_root_11_3_11_b4
            · exact ok_root_11_3_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4201)
            · exact ok_root_11_3_11_b6
            · exact ok_root_11_3_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4225)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4216)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4216)
            · exact ok_root_11_3_11_b8
            · exact ok_root_11_3_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4218)
            · exact ok_root_11_3_11_b10
            · exact ok_root_11_3_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4225)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4225)
            · exact ok_root_11_3_11_b12
            · exact ok_root_11_3_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4225)
            · exact ok_root_11_3_11_b14
            · exact ok_root_11_3_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5085)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4923)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4235)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4229)
            · exact ok_root_11_3_11_b16
            · exact ok_root_11_3_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4250)
            · exact ok_root_11_3_11_b18
            · exact ok_root_11_3_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4924)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4923)
            · exact ok_root_11_3_11_b20
            · exact ok_root_11_3_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4925)
            · exact ok_root_11_3_11_b22
            · exact ok_root_11_3_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5250)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5085)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5085)
            · exact ok_root_11_3_11_b24
            · exact ok_root_11_3_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5089)
            · exact ok_root_11_3_11_b26
            · exact ok_root_11_3_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5250)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5250)
            · exact ok_root_11_3_11_b28
            · exact ok_root_11_3_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5250)
            · exact ok_root_11_3_11_b30
            · exact ok_root_11_3_11_b31

theorem ok_root_11_3 : run_root_11 T4_3 suffix3560 = some suffix5280 := by
  have h12 : allH [] run_root_11_3 suffix5280 = some suffix5280 := rfl
  have h11 := prepend (f := run_root_11_3) ok_root_11_3_11 h12
  have h10 := prepend (f := run_root_11_3) ok_root_11_3_10 h11
  have h9 := prepend (f := run_root_11_3) ok_root_11_3_9 h10
  have h8 := prepend (f := run_root_11_3) ok_root_11_3_8 h9
  have h7 := prepend (f := run_root_11_3) ok_root_11_3_7 h8
  have h6 := prepend (f := run_root_11_3) ok_root_11_3_6 h7
  have h5 := prepend (f := run_root_11_3) ok_root_11_3_5 h6
  have h4 := prepend (f := run_root_11_3) ok_root_11_3_4 h5
  have h3 := prepend (f := run_root_11_3) ok_root_11_3_3 h4
  have h2 := prepend (f := run_root_11_3) ok_root_11_3_2 h3
  have h1 := prepend (f := run_root_11_3) ok_root_11_3_1 h2
  have h0 := prepend (f := run_root_11_3) ok_root_11_3_0 h1
  exact h0

noncomputable def run_root_11_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_11.v).add T4_4.v).add v.v) T1_11 T2_7 T3_11 T4_4 v

theorem ok_root_11_4_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_0.l suffix5281 = some suffix5285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_0.l ([0, 13, 1335959412800720014, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5285
  | decide +kernel

theorem ok_root_11_4_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_0.r suffix5285 = some suffix5285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5285
  | decide +kernel

theorem ok_root_11_4_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_0.l suffix5285 = some suffix5285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5285
  | decide +kernel

theorem ok_root_11_4_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_0.r suffix5285 = some suffix5285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5285
  | decide +kernel

theorem ok_root_11_4_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_0.l suffix5285 = some suffix5289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_0.l ([0, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5289
  | decide +kernel

theorem ok_root_11_4_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_0.r suffix5289 = some suffix5289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5289
  | decide +kernel

theorem ok_root_11_4_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_0.l suffix5289 = some suffix5289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5289
  | decide +kernel

theorem ok_root_11_4_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_0.r suffix5289 = some suffix5289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5289
  | decide +kernel

theorem ok_root_11_4_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_0.l suffix5289 = some suffix5293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_0.l ([0, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5293
  | decide +kernel

theorem ok_root_11_4_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_0.r suffix5293 = some suffix5293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5293
  | decide +kernel

theorem ok_root_11_4_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_0.l suffix5293 = some suffix5294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_0.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5294
  | decide +kernel

theorem ok_root_11_4_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_0.r suffix5294 = some suffix5294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5294
  | decide +kernel

theorem ok_root_11_4_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_0.l suffix5294 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_0.l ([0, 13, 13, 13, 13, 1, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_11_4_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_0.r suffix5301 = some suffix5302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_4.l T5_0.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5302
  | decide +kernel

theorem ok_root_11_4_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_0.l suffix5302 = some suffix5303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_0.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5303
  | decide +kernel

theorem ok_root_11_4_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_0.r suffix5303 = some suffix5303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5303
  | decide +kernel

theorem ok_root_11_4_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_0.l suffix5303 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_0.l ([0, 2984717599931111362, 0, 3691060560210654722, 3011712122574231402, 3299432093000382514, 13, 13, 3917406298546640074, 4259292549791315266, 3566275060849186490, 5, 4106565986697220998, 3917203695611656034, 3611416317673969874, 4178205765872559170, 2553158366587353770, 13, 0, 2543667382652754482, 13, 13, 2822270434296236762, 13, 13, 1940413730399804758, 13, 13, 2300099167501020598, 13, 13, 3165665774039734562, 2994502788710406618, 3773405167002219930, 13, 2827, 3300799884411681450, 3890085340485199426, 13, 2697572809927826446, 2688425087966649258, 3408727945945774082, 13, 2827, 2949651054444371118, 3556950908977014914, 13, 13, 13, 3557101813020759706, 0, 5, 4611198023077328114, 5, 3800691299959445114, 5, 4575520889688535790, 4503419366007641786, 5, 4611127490974102454, 4233080191767188930, 5, 5, 5, 5, 4521610158211618442, 5, 4611347762171769846, 5, 5, 4611109958414525554, 3503708999608440898, 4215364902926013562, 0, 3521635231255763034, 5, 4287396066246268146, 5, 2827, 3611777257305020906, 4377063438045484442, 4025984977350358858, 3184041180568541850, 3030760515354761922, 3882098564868216666, 3611882647481096362, 3584861194563189698, 3328156050665855922, 4079949007429695458, 3782869761948891394, 3764961826920470498, 5, 4305437307756115226, 5, 4161322316384639090, 5, 4611611498530821466, 5, 3467768283082660266, 5, 3999192601395091202, 5, 3783020067441490538, 3530818402929203906, 4341465923497662314, 3972170771585153162, 3890868191697607702, 4187789107748284114, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_11_4_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_0.r suffix5412 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_11_4_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_0.l suffix5412 = some suffix5413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_0.l ([3556827763415811458] ++ tail) = some tail from by
      intro tail
      rfl) suffix5413
  | decide +kernel

theorem ok_root_11_4_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_0.r suffix5413 = some suffix5413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5413
  | decide +kernel

theorem ok_root_11_4_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_0.l suffix5413 = some suffix5531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_0.l ([0, 0, 13, 3492479945930410266, 13, 13, 13, 4348744417206822482, 13, 4438200682689759098, 4060707554606712914, 3701030912931912010, 4249841147005568282, 4195217408507480402, 13, 13, 13, 3726526387618622686, 13, 0, 3091888276955229066, 13, 13, 13, 13, 13, 2650808191727554078, 13, 13, 13, 13, 13, 2827, 3426452072756443914, 3997762712755734266, 13, 3898217326991944594, 13, 13, 13, 2827, 3129364030486846702, 3700665874359535898, 13, 3547191642062728718, 3291071404154752294, 13, 13, 13, 13, 3483798200268311782, 13, 13, 0, 4610599939746936306, 5, 21, 4367546065110358034, 4610907622119085994, 4151962621303920866, 4610678924137301138, 4250751542296999490, 4610278786797725858, 4205548419542899058, 21, 13, 21, 5, 4611242328416991050, 5, 21, 5, 4610732197502289946, 4611435395619043610, 4097488416689134522, 4439471717434877650, 4501998743739517958, 3952973006029212666, 0, 2827, 3908908978486491810, 4457706018403903066, 4070686721720637362, 4520488131054127874, 4007539569067039514, 4529354593663878954, 13, 2827, 3629835334676053150, 4196629180883331202, 3854601900168026458, 4196470875431349654, 3764503518355999990, 4304315349238507826, 3926334038395521466, 4611594034023577930, 4107278820107860466, 4611198124681192978, 4467496069769017170, 4611013577289296386, 4512567249387223770, 21, 4494174619528415186, 4242386936549596042, 3810041347369745282, 4611488223344052218, 4260400872431433986, 4124589873268509618, 4188343388951280782, 4611030903397468330, 4332141789538560362, 3845322021576563750, 4097294902325217402, 13, 4178073821684542574, 3781937374973938750, 4006910648199014842, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5531
  | decide +kernel

theorem ok_root_11_4_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_0.r suffix5531 = some suffix5532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.r T4_4.l T5_0.r ([3362737572522847486] ++ tail) = some tail from by
      intro tail
      rfl) suffix5532
  | decide +kernel

theorem ok_root_11_4_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_0.l suffix5532 = some suffix5533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_0.l ([4608616421803152810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5533
  | decide +kernel

theorem ok_root_11_4_0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_0.r suffix5533 = some suffix5533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5533
  | decide +kernel

theorem ok_root_11_4_0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.l T4_4.l T5_0.l suffix5533 = some suffix5637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.l T4_4.l T5_0.l ([0, 1976688817155951774, 13, 0, 1373092264049999870, 13, 1804866107330596862, 13, 13, 13, 1192658565585809406, 13, 1561579874812538878, 13, 13, 2157220130487279278, 2346362527669034430, 3003535920366148226, 13, 2499247127365722110, 2580505418111712974, 3201307275383089890, 13, 1733688568742354942, 2589336695498267894, 13, 2066532736777334782, 2211122510639521790, 2841168838229683510, 13, 13, 13, 1562366446835371470, 13, 2498552218838469966, 13, 3057940364805167706, 3710794575314749306, 0, 2751695727481896110, 2769710023339703422, 3463263902082054586, 3310141532207848026, 3084961807124250110, 2985882573055745358, 3737807376574544474, 3512732948749671122, 2355379062849453710, 17, 3057940038186425330, 3012904007972060154, 2643609197715791862, 2661623493971918534, 3391170942155705558, 3238083748394867870, 3129998396484828018, 17, 3674933496507832570, 3503796633693583794, 3418228608794729550, 3265106093264895022, 3981178055884077450, 3710962044376685090, 17, 3355177982649637594, 3057940741206384142, 17, 3629897378956295058, 3454256916787223466, 3557531450125941950, 0, 3854795414650705674, 13, 13, 3962600330353821562, 13, 13, 3548621008272402754, 13, 13, 3683465113925773722, 13, 13, 4152314645044795026, 3900113057548294106, 4395350515187246226, 4404445674625631978, 4089237681501583386, 4449173808080094466, 13, 3846069921478736042, 17, 4143175323922581154, 13, 4134300073818482978, 3864084105222986194, 4215030607502567170, 13, 13, 2634601878978317306, 3327839072945891730, 3355045387610721558, 3539165207477529178, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5637
  | decide +kernel

theorem ok_root_11_4_0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.l T4_4.l T5_0.r suffix5637 = some suffix5637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.l T4_4.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5637
  | decide +kernel

theorem ok_root_11_4_0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.l T4_4.r T5_0.l suffix5637 = some suffix5644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.l T4_4.r T5_0.l ([0, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5644
  | decide +kernel

theorem ok_root_11_4_0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.l T4_4.r T5_0.r suffix5644 = some suffix5644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.l.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5644
  | decide +kernel

theorem ok_root_11_4_0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.r T4_4.l T5_0.l suffix5644 = some suffix5738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.r T4_4.l T5_0.l ([0, 0, 2200668328272302078, 13, 13, 1, 1, 13, 1, 1, 13, 13, 1, 1, 13, 2831880257778814974, 2805254390419496670, 3390075829225352010, 13, 3110553747070373886, 1, 13, 13, 2372364094588899326, 1, 3074986582497742198, 13, 1, 1, 13, 13, 13, 13, 13, 3308465677763185910, 13, 13, 13, 2948582327798017302, 13, 13, 13, 3182567198114163966, 1, 13, 13, 0, 3467556419255054166, 3292127020683206262, 3899541138475338458, 3620502680064002834, 3408139248977481222, 3503461865190780654, 4043260501904370530, 3719274008241769306, 2850176800558444382, 2931839187496542198, 3584447493629938990, 3381908656413084878, 2948662496600297022, 1, 3701092585916476750, 3503206778829098230, 3638649843105221878, 3512803874635840766, 4404516110910810714, 3981177781022898866, 3511872003484896358, 3809988432278543870, 4404006057406114506, 4143096157848161066, 3111385978377768302, 3229077183616786022, 3890956494318226486, 3701954681037028430, 3119900751042555086, 3309737442236730934, 3737192310025128922, 3936036127610563830, 3629166831347199126, 3827114108702935522, 13, 3935086149657259222, 3637892555403431038, 3808857817430067890, 13, 3629289975614287126, 3453535241717255390, 3628973317012212458, 13, 3737050936882007326, 3520842945347415214, 3664808599833873250, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5738
  | decide +kernel

theorem ok_root_11_4_0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.r T4_4.l T5_0.r suffix5738 = some suffix5739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.l.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.r T4_4.l T5_0.r ([3290653590004976718] ++ tail) = some tail from by
      intro tail
      rfl) suffix5739
  | decide +kernel

theorem ok_root_11_4_0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.r T4_4.r T5_0.l suffix5739 = some suffix5748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.l.v) T1_11.r T2_7.r T3_11.r T4_4.r T5_0.l ([0, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5748
  | decide +kernel

theorem ok_root_11_4_0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.r T4_4.r T5_0.r suffix5748 = some suffix5749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_11.r.v).add T4_4.r.v).add T5_0.r.v) T1_11.r T2_7.r T3_11.r T4_4.r T5_0.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5749
  | decide +kernel

theorem ok_root_11_4_0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_11.v).add T4_4.v).add T5_0.v) T1_11 T2_7 T3_11 T4_4 T5_0 suffix5280 = some suffix5749 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_7 T3_11 T4_4 T5_0 suffix5281 = some suffix5749
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5303)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5289)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5285)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5285)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5285)
            · exact ok_root_11_4_0_b0
            · exact ok_root_11_4_0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5285)
            · exact ok_root_11_4_0_b2
            · exact ok_root_11_4_0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5289)
            · exact ok_root_11_4_0_b4
            · exact ok_root_11_4_0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5289)
            · exact ok_root_11_4_0_b6
            · exact ok_root_11_4_0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5294)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5293)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5293)
            · exact ok_root_11_4_0_b8
            · exact ok_root_11_4_0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5294)
            · exact ok_root_11_4_0_b10
            · exact ok_root_11_4_0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5302)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5301)
            · exact ok_root_11_4_0_b12
            · exact ok_root_11_4_0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5303)
            · exact ok_root_11_4_0_b14
            · exact ok_root_11_4_0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5533)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5413)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5412)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5412)
            · exact ok_root_11_4_0_b16
            · exact ok_root_11_4_0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5413)
            · exact ok_root_11_4_0_b18
            · exact ok_root_11_4_0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5532)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5531)
            · exact ok_root_11_4_0_b20
            · exact ok_root_11_4_0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5533)
            · exact ok_root_11_4_0_b22
            · exact ok_root_11_4_0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5644)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5637)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5637)
            · exact ok_root_11_4_0_b24
            · exact ok_root_11_4_0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5644)
            · exact ok_root_11_4_0_b26
            · exact ok_root_11_4_0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5739)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5738)
            · exact ok_root_11_4_0_b28
            · exact ok_root_11_4_0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5748)
            · exact ok_root_11_4_0_b30
            · exact ok_root_11_4_0_b31

theorem ok_root_11_4_1 : run_root_11_4 T5_1 suffix5749 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_2 : run_root_11_4 T5_2 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_3 : run_root_11_4 T5_3 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_4 : run_root_11_4 T5_4 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_5 : run_root_11_4 T5_5 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_6 : run_root_11_4 T5_6 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_7 : run_root_11_4 T5_7 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_8 : run_root_11_4 T5_8 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel

theorem ok_root_11_4_9 : run_root_11_4 T5_9 suffix5750 = some suffix5750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5750
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_07
