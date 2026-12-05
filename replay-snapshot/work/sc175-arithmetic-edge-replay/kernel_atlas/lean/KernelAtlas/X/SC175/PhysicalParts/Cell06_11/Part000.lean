import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_11.v).add v.v) T1_6 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 1, 1, 591661378413916158, 6291081150029422, 1866856917592063998, 2326337912786095310, 1380511622320000390, 6958575489760494, 7065060554873522, 1785634163857965054, 304547136018078642, 7284361996188170, 2309245253187541034, 2588494629343074282, 2038691020715072082, 6926148215488142, 21, 1389865459330849918, 5, 1, 6556123681082990, 13, 1078712971921726426] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2810253478166400702, 2225258954447687678, 1909567810764894206, 1702367472045604862, 2793867849462673126, 0, 1, 934303519276773374, 1900736645768581118, 1883389926269300734, 1, 1, 1650410940889820758, 2188896429452333054, 2234617374887972862, 1, 1694981749246300158, 0, 114095919996055550, 6765027301084950, 6977022004902982, 1378257885098045438, 0, 1361233150994956286, 277087094745026558, 2063517032275910654, 941403327645478910, 1, 853021103458815998, 0, 861030538115518462, 159722293254230014, 339707082181505022, 6863436795964862, 879452451721404414, 610184979740475230, 7002683898584358, 1909532926679977910, 1531231055178850094, 0, 178042154939269118, 17, 2432371967564546046, 1918671870566068222, 7434032084520894, 1, 1, 1595824135794982910, 1221338721013424126, 2612093893200944206, 1865819833004003326, 1244367536181964798, 0, 295383215684713474, 1139470887351746278, 1415567104433715706, 195583903659880446, 358135994013858998, 2216798210440034498, 690803759667723782, 5, 160256746880528382, 1, 0, 1, 1, 1, 1, 51626444181446654, 0, 951862988132842114, 7074799339379918, 0, 2019292695105744838, 2451910937471274182, 13, 0, 502696723859803446, 7354537424645026, 0, 1289702541654958078, 1452429494211231374, 376991758847536822, 2127292036074839854, 536232336261181438, 1821899889732025510, 1344290484998397950, 700469595371085822, 602075258556071934, 0, 636795330856075262, 601354859488616382, 21, 7785373932023054, 548537562787212114, 4698448837762698, 4963159924042730, 320948324615052174, 5604695619402278, 7179598523256734, 21, 7776681525210862, 21, 1587782759665519702, 0, 9, 21, 1633328929627826794, 890516466013448754, 9, 395459156449234286, 21, 160151495463530494, 7205969690217686, 7486801092750422, 1506937867579796266, 376930185120529146, 0, 1282144914589174442, 2577668860854246734, 2019090385075932574, 2335494646909438226, 8211160103186054, 1569504899287834622, 919926502633496574, 1354211305302060094, 2265768016899500930, 13, 13, 1290650736357027158, 13, 0, 278391952661928474, 5, 1345613123673827330, 612036557246674706, 879768076797607022, 928495387134654918, 780024408084281858, 766769833147627602, 8124194599439438, 251748587425073930, 72959939290562558, 7558060821814278, 6280418340543874, 8247374119303850, 5, 1883257597583161818, 5, 2516008066918994886, 1595625566394906430, 62597676729891482, 1266668913903533202, 1149769627622963830, 1372669905382733762, 1070999982791718554, 2299465849266096474, 0, 2218867249276815074, 1813824757530830226, 2174033563134395842, 1345595531893868922, 485962156461754650, 1336755458339735554, 2624279176247452698, 2435413864569573894, 13, 1445114527438460218, 1949209822934050122, 0, 1, 304654041736458238, 170305562948734902, 13, 376860503485411326, 13, 1, 0, 7601741682208350, 7716536801225894, 8115390444146046, 21, 7821222657138142, 7940647558020026, 8677403894316046, 8528981611190842, 7760053883342390, 8238586875358502, 8195271367334842, 1741230601595513714, 386174879221656522, 0, 0, 5622914422098086, 0, 8088333320956290, 7680043685632314, 0, 739858847534937914, 8195356844022090, 5, 5, 0, 1237764347162260390, 8722028311550026, 5, 5, 187710362789868738, 7514003588184858, 7829916535265770, 0, 0, 1070273560596777514, 2119700096469190370, 0, 214537576393107818, 1273322434139829490, 7623763985551966, 475010169957269502, 6802328872480166, 978247592235339774, 122946104128581630] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add v.v) T1_6 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix246 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix246 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([2738195438999039206, 2693159502167633150] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix248 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([3441248575412076542, 0, 17, 2711173627680284454, 3035433247368084838, 2198502064630611966, 2927531540105666222, 17, 2828266908423507694, 17, 1, 2396624894122926078, 2990396993324891982, 0, 17, 0, 17, 17, 17, 17, 1, 1802212458111795198, 2756509360959004342, 17, 0, 17, 1297888897586835454, 17, 2891318110626794662, 17, 1568051262208851966, 636132117681582078, 2684152656733617846, 2233793028241469126, 17, 0, 17, 17, 1, 17, 2405430453386690558, 1779178672644222974, 17, 17, 17, 2729284834329051134, 2458972605489270566, 17, 17, 0, 17, 17, 1540573275206283262, 1243986850082962798, 17, 17, 2080670943913532926, 1910664361101892194, 17, 17, 17, 2197851727567237118, 0, 1, 1, 1, 2189188006215753726, 1, 1, 1, 1613412841784037374, 2666375615011438590, 2459025768719523838, 1, 1, 1, 1, 0, 807722073464950782, 438840667182919342, 1783899699893612542, 1, 1, 1041583871003004926, 1172839162046553158, 2134714431926374334, 1865316515842034918, 1, 1406221690032926718, 2792238858275753590, 2558052028926316054, 0, 1972584222480481130, 1005906809887161614] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_11 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix342 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix342 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([0, 2801719888308101118, 3089687377640168990, 2235167934525743054, 2802213284957134238, 3161892637326909438, 3242598332245614166, 2559364800405151742, 3053992239433785158, 3081861973122489886] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_2.l suffix353 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_2.l ([0, 2523095592675057062, 2297660765127057022, 2280230740144692598, 2873972129718607118, 2828646077123534206, 2730085468422020294, 1559672958383824822, 1605174606732205750, 2342758625790926382, 2280143277019635070, 2792994679241580006, 2648343230189412118, 2820662077230685398, 2631299889845304614, 3116823410529803582, 17, 3063316321602116718, 3072007041980570774, 2181090035527327462, 1712610412987613182, 2217637166714985982, 1731239705413951270, 2684996712568724942, 2540547573513461430, 2649411697533525286, 2487110767531269550] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_2.r suffix380 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_2.r ([0, 1864911018564607998, 1324426779910053886, 1892727898721230438, 1180864952269946878, 17, 2612719439761644854, 2414060125506510374, 1005827287142645758, 907169724373278718, 21, 2000177611598208918, 1955734836496834150, 1370060674721472510, 1112395708321455370, 725086797095439258, 0, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 883, 883, 1403, 1403, 1403, 1403, 1403, 1403, 883, 883, 1403, 883, 1403, 883, 1403, 355, 0, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 883, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 17, 17, 0, 17, 17, 9, 1403, 17, 355, 17, 17, 2667417540476542014, 355, 17, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 0, 1403, 1403, 17, 17, 1403, 1403, 17, 355, 17, 355, 1403, 355, 355, 1403, 355, 355, 355, 355, 355, 545562236352405502, 321333429916413950, 0, 1403, 1403, 1403, 1403, 1812191059376086630, 1403, 1403, 1403, 1227066198240272294, 880377245125132286, 1290388834118278902, 1403, 883, 883, 883, 883, 883, 883, 1403, 1403, 883, 883, 494209533942587390, 1403, 1254078862527045598, 871387560646524926, 1335494932999184110, 1403, 0, 1403, 1403, 1403, 1403, 21, 1403, 883, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 2224873923605143550, 1711428990533775358, 0, 2280108298596261278, 2099815063215939174, 2271382230938950942, 1403, 2604037807223610654, 17, 2568268220238666942, 355, 1839045823241920142, 1505709399656636342, 1839309354067566094, 1542054409658179310, 2262014915508182486, 2090742064919617182, 2235239333634252142, 2064014792900746758, 355, 355, 355, 355, 355, 355, 355, 355, 163, 1577608706911150078, 163, 355, 163, 355, 163, 355, 0, 1820350461585137606, 1403, 1403, 17, 355, 2198362645214535374, 1190501706333822974, 1403, 1403, 1829331409857159134, 1820706381422927614, 1478336477468467198, 355, 1403, 355, 355, 355, 355, 355, 355, 1226398677661753342, 825701919028998142, 355, 1403, 355, 1666903425076166654, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.l suffix620 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.l ([0, 9, 9, 2244474759205100798, 9, 3036580184904965042, 9, 1875925905390615942, 2649815854165793950, 2469592798798552286, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_2_3_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l suffix632 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l ([1947359779982687542] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_2_3_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r suffix633 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r ([1442895289584377246] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_3_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_2_3_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_2_3_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l ([2541202341806218350] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_2_3_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r suffix637 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r ([2333786336651123926] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_2_3_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_2_3_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_2_3_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l suffix640 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l ([997672064548609838] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_2_3_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r suffix641 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_2_3_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l suffix642 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_2_3_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r suffix642 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_2_3_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l ([1938168583708220822] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_2_3_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r ([1415663392378592950] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_2_3_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l suffix645 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l ([1938528802833440006] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_2_3_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r suffix646 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r ([1479153050965777846] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_2_3_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l suffix647 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l ([0, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_2_3_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r suffix667 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r ([0, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_2_3_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_2_3_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_2_3_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l suffix695 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l ([0, 9, 1403, 1403, 9, 9, 9, 9, 1403, 9, 1403, 9, 355, 9, 9, 355, 355, 1403, 355, 355, 355, 355, 355, 1403, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_2_3_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r suffix724 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r ([0, 1403, 1403, 1403, 1403, 17, 17, 9, 9, 1403, 1403, 1403, 1403, 355, 1403, 1403, 1403, 355, 1403, 1403, 1403, 355, 355, 355, 1403, 355, 355, 355, 1403, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_2_3_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_2_3_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r suffix758 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r ([0, 1403, 9, 1403, 1403, 9, 9, 9, 1403, 9, 9, 1403, 1403, 1403, 355, 1403, 1403] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_2_3_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l suffix775 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l ([0, 1403, 1403, 1403, 1403, 1344677899621375590, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_2_3_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r suffix796 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r ([0, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1403] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_2_3_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l suffix818 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l ([1588214146540428290] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_2_3_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r suffix819 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r ([809372937521937510] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_3_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l suffix820 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l ([0, 2271628186745838766, 1403, 9, 1403, 2550482245429238878, 355, 9, 2451561211637013574, 1857560912299302294, 1403, 9, 1403, 2217444554150255894, 2055271150224678286, 2217655385672654022, 2055499531017002278, 355, 355, 1403, 355, 355, 355, 355, 355, 1983670266181459286, 355, 2019980091777359062, 1403, 163, 355, 2370759983399705710, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_2_3_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r suffix853 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r ([0, 1403, 1403, 1403, 1403, 355, 1403, 1403, 1403, 1403, 1403, 1403, 1403, 1821022620145950286, 1460647058129035142, 1839300523740634558, 463, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 1403, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_2_3_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l ([2199816136575466606] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_2_3_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r suffix887 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r ([0, 1403, 1403, 9, 1403, 9, 1403, 9, 9, 1403, 1403, 1403, 1857552056219344198, 463, 9, 463, 1403, 1403, 1403, 1403, 355, 355, 1403, 1403, 1403, 1403, 1403, 1403, 355, 355, 1403, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.r suffix631 = some suffix919 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.r suffix632 = some suffix919
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
            · exact ok_root_2_3_2_b3_b0
            · exact ok_root_2_3_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_3_2_b3_b2
            · exact ok_root_2_3_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_2_3_2_b3_b4
            · exact ok_root_2_3_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_2_3_2_b3_b6
            · exact ok_root_2_3_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
            · exact ok_root_2_3_2_b3_b8
            · exact ok_root_2_3_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_2_3_2_b3_b10
            · exact ok_root_2_3_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_2_3_2_b3_b12
            · exact ok_root_2_3_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
            · exact ok_root_2_3_2_b3_b14
            · exact ok_root_2_3_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_2_3_2_b3_b16
            · exact ok_root_2_3_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
            · exact ok_root_2_3_2_b3_b18
            · exact ok_root_2_3_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_2_3_2_b3_b20
            · exact ok_root_2_3_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
            · exact ok_root_2_3_2_b3_b22
            · exact ok_root_2_3_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_3_2_b3_b24
            · exact ok_root_2_3_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_2_3_2_b3_b26
            · exact ok_root_2_3_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
            · exact ok_root_2_3_2_b3_b28
            · exact ok_root_2_3_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_2_3_2_b3_b30
            · exact ok_root_2_3_2_b3_b31

theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_2.l suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_2.l ([2954368428582215054] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_2.r suffix920 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_2.r ([0, 2990652647297522870, 17, 2549774803967941982, 2342266572782968414, 2891749420137716958, 17, 17, 17, 17, 17, 2810552642550373790, 2621102850167913950, 3134521707818130702, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_2.l suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_2.l ([2873998166120733982] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_2.r suffix936 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_2.r ([0, 2865052908733340702, 2810702107680709718, 9, 2694127091888167866, 3053914070995442710, 17, 2946205688658926514, 2936969962843020210, 2460120308154113238, 2234751494203121006, 2388414257315191918, 2154121729759255750, 2766035443983064182, 2675734993510079702, 2667294687081012262, 2550047354136829022, 3269954611410115482, 3269620686150449946, 3189469862258809554, 3252133495396375146, 3377733499761990602, 17, 3279155350380485418, 3404834211041909466, 2712062308179254454, 0, 355, 355, 355, 2532041725891845302, 355, 17, 2820131364563590182, 2774928457186942070, 355, 2072674967211744870, 2235212936865914150, 463, 2558931596786801958, 2468666373501361590, 2514132846063393998, 463, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 2658506832191953922, 0, 9, 2505305657771564094, 9, 9, 2784339821680663514, 2730164856496856078, 9, 9, 2226434144156523718, 463, 9, 463, 2487326512202652798, 463, 851, 463, 355, 355, 9, 9, 355, 355, 9, 3018438844090424058, 355, 355, 9, 463, 355, 355, 2667593264919485378, 355, 2999923574690552942, 3008500143285607622, 2910282272999480290, 2873972275898489850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_2.l suffix1033 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_2.l ([0, 1785134345984417350, 1, 1, 970685676439961598, 1, 1901625721529311158, 2244448336415301070, 1893114986432044726, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_2.r suffix1044 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_2.r ([0, 1172645114347003838, 546838648923455486, 430043704465747966, 7031146166710006, 259372425065406462, 7373593211899478, 1397306512032464894, 771552921536360446, 1262620203729240062, 555810646198874110, 7487685259398974, 1, 619265163589640190, 7101463932587926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_2.l suffix1059 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_2.l ([1308217523258384382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_2.r suffix1060 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_2.r ([0, 1227057290809450206, 21, 21, 133798491356487678, 21, 395380258176016102, 21, 1236099305236864870, 367142552027635710, 1326636795349180006, 223580599657611262, 493550844319694846, 7400007696314126, 403900369039622142, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_2.l suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_2.l ([2540644133135982214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_2.r suffix1077 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_2.r ([0, 2063803841312202278, 1532199267609878478, 2297063587811696622, 1837767248925433854, 2198634787529301678, 1667025918532845566, 2873304343459733054, 2738679843594968486, 2567059834985791214, 1, 1487607031694106598, 852854978091139070, 2279743655658921550, 1802142797919272958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_2.l suffix1092 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_2.l ([2397350976081108310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_2_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_2.r suffix1093 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_2.r ([0, 1992115374107139478, 1523670987579596470, 1947386949182430510, 1506025638664871414, 2451104484428881126, 2225779633729576334, 5, 2127065213634092310, 1596018723838238182, 2136089704502664654, 0, 1811901303438188166, 1460532949244977094, 1803140077166009870, 463, 2225902718772321750, 2027603910994173606, 2190106769265532278, 463, 1289791678487469982, 21, 1299027241388220182, 463, 1829836674457149086, 1496491510563086286, 1812041920742956598, 463, 355, 355, 355, 355, 355, 355, 355, 355, 1280714127609708542, 934060410221887486, 1308025567257304910, 463, 1901753591085932246, 1541369305826959358, 1875013133517463118, 355, 2100482664933891366, 0, 463, 463, 1812560091883248982, 463, 851, 463, 851, 463, 1317252428508176038, 463, 1344458435181157966, 463, 1794229574838525406, 463, 851, 463, 355, 355, 463, 463, 355, 355, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 2613027345681882374, 2414579094571195870, 2532344873332251790, 2307006854279994646, 1470023161012559606, 673080012861505534, 1470400938022805070, 520370501344919550, 2190071576278343094, 1694552952712208174, 2109358317628300606, 1631959508370595406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_2_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_3.l T5_2.l suffix1183 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_3.l T5_2.l ([0, 3377837627628592670, 2305848471618018370, 3217004635835865882, 2261432059528944202, 17, 17, 3544822897920973826, 3715476113443724138, 2460026927327485838, 1626226972464513022, 2550902796463521198, 1451192629472812662, 2954851930255400494, 2891318128095182558, 2955458225337539870, 2409540858519604798, 3904626314221378434, 2994898844853144258, 3852011453018146186, 17, 4273922003222890394, 3008990333003571198, 2422941176542031654, 13, 0, 883, 883, 883, 883, 13, 883, 883, 883, 883, 163, 163, 163, 163, 883, 883, 883, 883, 13, 883, 883, 3386713494735978022, 0, 17, 883, 17, 17, 17, 17, 163, 163, 17, 17, 163, 163, 883, 17, 17, 3450151020758310006, 883, 17, 17, 3545103703042260094, 0, 3653234684340476546, 883, 3572842165208193242, 883, 17, 17, 3797349881048209874, 163, 163, 163, 163, 163, 163, 163, 163, 163, 883, 883, 17, 4607601843819476450, 3581414206966143650, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_2_3_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.l suffix1281 = some suffix1300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.l ([0, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883] ++ tail) = some tail from by
      intro tail
      rfl) suffix1300
  | decide +kernel

theorem ok_root_2_3_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.r suffix1300 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.r ([1369101088249891274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_2_3_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.l suffix1301 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.l ([0, 883, 883, 883, 883, 883, 883, 883, 355, 883, 883, 883, 883, 883, 355, 355, 355, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_2_3_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.r suffix1334 = some suffix1364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.r ([0, 883, 883, 1403, 883, 1403, 1403, 1403, 883, 883, 883, 883, 883, 883, 355, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883, 355, 883] ++ tail) = some tail from by
      intro tail
      rfl) suffix1364
  | decide +kernel

theorem ok_root_2_3_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.l suffix1364 = some suffix1365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1365
  | decide +kernel

theorem ok_root_2_3_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.r suffix1365 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_2_3_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.l suffix1366 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.l ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_2_3_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.r suffix1390 = some suffix1407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.r ([0, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355, 355] ++ tail) = some tail from by
      intro tail
      rfl) suffix1407
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
