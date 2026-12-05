import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_08.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_10_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_7.r suffix13958 = some suffix14059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_7.r ([0, 6721927313013402, 21, 5617786528066966, 21, 0, 43, 1143, 43, 43, 1143, 43, 43, 1143, 1143, 43, 1143, 43, 1143, 43, 43, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 6950582471596770, 0, 43, 43, 43, 43, 43, 1143, 43, 0, 43, 1143, 43, 43, 1143, 1143, 43, 1143, 1143, 1143, 43, 43, 1143, 1143, 43, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 5947579576569190, 5433652698107310, 21, 21, 5477444126330094, 0, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 21, 21, 4853239558852102, 5772035664817358, 5354779851648230] ++ tail) = some tail from by
      intro tail
      rfl) suffix14059
  | decide +kernel

theorem ok_root_7_10_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_10.v).add T5_7.v) T1_1 T2_8 T3_7 T4_10 T5_7 suffix7922 = some suffix14059 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_8 T3_7 T4_10 T5_7 suffix7923 = some suffix14059
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
            · exact ok_root_7_10_7_b0
            · exact ok_root_7_10_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8162)
            · exact ok_root_7_10_7_b2
            · exact ok_root_7_10_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_7_10_7_b4
            · exact ok_root_7_10_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
            · exact ok_root_7_10_7_b6
            · exact ok_root_7_10_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
            · exact ok_root_7_10_7_b8
            · exact ok_root_7_10_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9545)
            · exact ok_root_7_10_7_b10
            · exact ok_root_7_10_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
            · exact ok_root_7_10_7_b12
            · exact ok_root_7_10_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11490)
            · exact ok_root_7_10_7_b14
            · exact ok_root_7_10_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
            · exact ok_root_7_10_7_b16
            · exact ok_root_7_10_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11668)
            · exact ok_root_7_10_7_b18
            · exact ok_root_7_10_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11841)
            · exact ok_root_7_10_7_b20
            · exact ok_root_7_10_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
            · exact ok_root_7_10_7_b22
            · exact ok_root_7_10_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12178)
            · exact ok_root_7_10_7_b24
            · exact ok_root_7_10_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12305)
            · exact ok_root_7_10_7_b26
            · exact ok_root_7_10_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13228)
            · exact ok_root_7_10_7_b28
            · exact ok_root_7_10_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13958)
            · exact ok_root_7_10_7_b30
            · exact ok_root_7_10_7_b31

theorem ok_root_7_10_8 : run_root_7_10 T5_8 suffix14059 = some suffix14061 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_8 ([0, 6678556564884354] ++ tail) = some tail from by
      intro tail
      rfl) suffix14061
  | decide +kernel

theorem ok_root_7_10_9 : run_root_7_10 T5_9 suffix14061 = some suffix14061 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14061
  | decide +kernel

theorem ok_root_7_10_10 : run_root_7_10 T5_10 suffix14061 = some suffix14061 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14061
  | decide +kernel

theorem ok_root_7_10_11 : run_root_7_10 T5_11 suffix14061 = some suffix14061 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14061
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix3226 = some suffix14061 := by
  have h12 : allH [] run_root_7_10 suffix14061 = some suffix14061 := rfl
  have h11 := prepend (f := run_root_7_10) ok_root_7_10_11 h12
  have h10 := prepend (f := run_root_7_10) ok_root_7_10_10 h11
  have h9 := prepend (f := run_root_7_10) ok_root_7_10_9 h10
  have h8 := prepend (f := run_root_7_10) ok_root_7_10_8 h9
  have h7 := prepend (f := run_root_7_10) ok_root_7_10_7 h8
  have h6 := prepend (f := run_root_7_10) ok_root_7_10_6 h7
  have h5 := prepend (f := run_root_7_10) ok_root_7_10_5 h6
  have h4 := prepend (f := run_root_7_10) ok_root_7_10_4 h5
  have h3 := prepend (f := run_root_7_10) ok_root_7_10_3 h4
  have h2 := prepend (f := run_root_7_10) ok_root_7_10_2 h3
  have h1 := prepend (f := run_root_7_10) ok_root_7_10_1 h2
  have h0 := prepend (f := run_root_7_10) ok_root_7_10_0 h1
  exact h0

theorem ok_root_7_11 : run_root_7 T4_11 suffix14061 = some suffix14124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([0, 3431749936401000466, 3715476945423795426, 2748778446666301514, 0, 873151458110828702, 0, 1341487597582553402, 0, 1359034244948579642, 5, 2884225001798506490, 0, 0, 135105746254336850, 0, 0, 1391610800562054086, 21, 2643506987119154118, 729581715166324306, 1913484481231762054, 8566404246955370, 0, 21, 0, 322634691628768218, 8824177210157510, 1225548675729047478, 5608844975542270, 1201527171722516642, 7373886535163166, 5, 888007462048366590, 6494784505367010, 21, 680235352674332414, 5486309256875582, 656425281891866142, 8310898247137474, 1774593186853821990, 293031346426695638, 0, 21, 21, 5851346790239678, 21, 0, 21, 0, 21, 310755791635762718, 21, 1032621737487472850, 6327580904966658, 1369102206250917214, 4616552902586070, 4713438548725110, 0, 21, 21, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14124
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix138 = some suffix14124 := by
  have h12 : allH [] run_root_7 suffix14124 = some suffix14124 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_8.v).add v.v) T1_1 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix14124 = some suffix14125 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([3806504863642589738] ++ tail) = some tail from by
      intro tail
      rfl) suffix14125
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix14125 = some suffix14125 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14125
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix14125 = some suffix14126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix14126
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix14126 = some suffix14128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([3245600218855773258, 3172451693382273474] ++ tail) = some tail from by
      intro tail
      rfl) suffix14128
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix14128 = some suffix14130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([4064577905846125154, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14130
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix14130 = some suffix14132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([4337859252307158746, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14132
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix14132 = some suffix14134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([4508107778730952578, 4129954797785688050] ++ tail) = some tail from by
      intro tail
      rfl) suffix14134
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix14134 = some suffix14134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14134
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix14134 = some suffix14135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14135
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix14135 = some suffix14172 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0, 0, 2467978801294535902, 0, 2260812651718200766, 13, 2495000536455597342, 2287834386862509550, 2107690839737101494, 1846481546180283814, 2323864025401314414, 2143719662500580614, 0, 2531029342056041790, 17, 2368900004495084694, 2531029736904354322, 0, 17, 1810453230038232270, 17, 17, 17, 2422943474553727770, 0, 2486123341843942958, 0, 2170741217298328894, 2499502409458088642, 0, 17, 17, 17, 17, 17, 1927546879871577374] ++ tail) = some tail from by
      intro tail
      rfl) suffix14172
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix14172 = some suffix14405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([3634411525556512282, 0, 3053447405712517586, 0, 0, 2359892530546912566, 2576065836444962022, 2531029934693915966, 2170741681062399078, 2377907564426218582, 2314857255567428766, 0, 2098683219810266638, 1720380091229499222, 1945560969977220702, 1477185900397064102, 2395921464962714974, 2134712154217704998, 2305849592716176814, 1990597120810880622, 1954568546937638158, 1630308884392627702, 9, 1405129014751915606, 2224784919531957430, 1999604577562561862, 2125705822252535038, 1846482301951364502, 0, 0, 2242799309652282878, 1846482070232551102, 9, 1693360017741835750, 2449964136530832638, 2828267759199951842, 0, 2639116274186079478, 2449964677670948214, 2603087588878015806, 2350885623357910454, 2720181041717271806, 2684152390785686846, 2449965175669042294, 2278828106478767318, 2395922083244838070, 2179749026395974934, 2170741766953110782, 2522022752535415934, 2657131093493111942, 2476986876570946750, 2855615173350136838, 0, 2594080518513991062, 2278828166817463814, 2260813914395319910, 2675145346216590734, 2350886190083734782, 2089677145559518558, 2017619671822445998, 5, 2440958208451140870, 2422943964610542934, 2467979170493877350, 0, 0, 1882511244848499822, 1603287733137206566, 9, 2134713072946465854, 1927547232532155574, 2017619559969328262, 1765417731896429830, 17, 1720381881576197278, 0, 1594281040587525462, 2224784764787747854, 2476986988043520762, 0, 17, 2179749052048600166, 2269821327988100190, 2071662746932898990, 17, 2107691466600590518, 17, 2341878922051079270, 17, 2008612420818988118, 17, 0, 2206771027719236766, 1963576458997066990, 1855490179651153206, 2278828647568764070, 2233792780185836774, 1873504526529031318, 2170742265060076630, 2314857032082893778, 2134713227414244446, 0, 1630307772390592430, 707589617131499398, 0, 2161733743383563862, 1999604320082341518, 1468196379185631230, 2495000613806697886, 2386914377452318166, 1963575411419401966, 2026626132377070974, 1657330387642330774, 1864496666117828038, 1387114547548024550, 1981590307885206886, 2323864051212848374, 2035633228535860678, 2224784979745123638, 1846482173144247822, 2206770521072708854, 1396481651842134014, 0, 1837474888182779606, 1216074201146732542, 1702367054055788342, 2296842548188945950, 1756410017647800118, 2233792342467911294, 1567259030975573910, 1693360000603835918, 1103387917161566014, 1522223343679770214, 797143280039923630, 1873504002744364462, 2107691518349454718, 1630309537159892566, 2008612481233042894, 1414136909765455542, 2134713021549112630, 1855489544180829622, 0, 446187187217092606, 896222154006261734, 563061540905807870, 0, 1621302097286884726, 1179948810087337622, 1387115011228356046, 824164542730112774, 17, 1369100853136411966, 851186535471902270, 0, 1130409935622925862, 409833488807022470, 1094381370431589790, 0, 1954568787346664686, 1612294812124425670, 1783432096062901558, 1351086128335220246, 17, 1927547275481697558, 1666338205212781990, 2224784996782681222, 1954568701438962982, 2107691509617249478, 1765417620260801902, 17, 1927547206804172062, 17, 1594280688392195374, 1729389046496316614, 1333071996004691334, 17, 17, 17, 17, 2035634001420078190, 1720381795701984502, 17, 17, 0, 689056382160727958, 1558251461952089654, 1252006790521056910, 734092816344886958, 17, 1242999891788221918, 508912637416460134, 17, 0, 1594281014859591038, 1049345073669500534, 1396122742983085526, 716078821595418342, 1801446563249843550, 1486194306059210230, 1981590840368557318, 1549244958506675646, 1855490179709775182, 1297043516905066006, 2053648314088803574, 1792439303924272486, 1648324210379566510, 1531230757439974678, 1022323716314451430, 1306050887807667558, 662035866484559438, 1756410669988310302, 1900526115736800430, 1486194718258539846, 1738396658059103478, 1215978869557546398, 17, 1747403419252682022, 1576266719353834870, 0, 247756541382897638, 878208150449278710, 85864285991514110, 445862732409958262, 1414136600427679270, 229689761326427958, 869201234536599110, 4632762026471318, 409834210143145670, 21, 1378108000884968902, 2107691329052953654, 1792439569960725718, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14405
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix14405 = some suffix14415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([3896368994629719314, 0, 2153792408729427054, 1486195856608165182, 0, 545523445661081598, 6045195768204790, 130612240105885438, 5685079756016902, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14415
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix14124 = some suffix14415 := by
  have h12 : allH [] run_root_8 suffix14415 = some suffix14415 := rfl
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

theorem ok_root_9 : run_root T3_9 suffix14415 = some suffix14461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3055551617305561586, 3352639658992241130, 3636181718606580010, 3825007446877415842, 3825193484081239250, 0, 4063835593762493750, 0, 4454065511242253434, 0, 0, 3805547890373092514, 3869652016530532338, 3995638456971675386, 4291934893722298570, 4318956886673827610, 0, 3625404471832249538, 3958669985314571882, 3661432753044154314, 0, 0, 17, 4139305044202829826, 4274281091637196610, 3913633289087035554, 3922640746006276034, 3643418011130210418, 0, 0, 3886613523076430010, 0, 17, 3688454531590850346, 0, 3544655600515434514, 3368697778260183882, 3242974370047536182, 0, 3490295641264351538, 0, 3760511353184430258, 0, 0, 2909330641535405214, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14461
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_10.v).add v.v) T1_1 T2_8 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix14461 = some suffix14461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14461
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix14461 = some suffix14461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14461
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix14461 = some suffix14461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14461
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix14461 = some suffix14462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([3869903393552513482] ++ tail) = some tail from by
      intro tail
      rfl) suffix14462
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix14462 = some suffix14464 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([3501348663039366754, 4608076892728358698] ++ tail) = some tail from by
      intro tail
      rfl) suffix14464
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix14464 = some suffix14468 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0, 3913634771331884546, 0, 3724482933979867234] ++ tail) = some tail from by
      intro tail
      rfl) suffix14468
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix14468 = some suffix14476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 17, 3508310821382162282, 17, 3368699782135965570, 0, 0, 3449763613943146650] ++ tail) = some tail from by
      intro tail
      rfl) suffix14476
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix14476 = some suffix14479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0, 3125506007521175402, 3224585809158170050] ++ tail) = some tail from by
      intro tail
      rfl) suffix14479
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix14479 = some suffix14482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([3269718878391724202, 3278954776794425010, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14482
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix14482 = some suffix14658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 2891318624765979162, 2900722776721615306, 2341880436325452674, 2792407687712024594, 2323865909302847866, 0, 0, 0, 0, 3688454942565853562, 17, 2963376445849734158, 2873304943397776154, 2783232216218594462, 2648124592905366574, 17, 2774225820499937642, 17, 0, 3697461824680634618, 0, 527, 527, 2379224413876049666, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 4608073267323082146, 2413937962246831430, 2576516381848971026, 2377988562530601130, 2153661802637760122, 4090411950373898042, 4608901511278384334, 0, 2135128432903982350, 4450084194500278366, 1837714935863488062, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 1442145836569763438, 527, 527, 527, 1577478125905575046, 1478785962699291466, 1271198167073545542, 1181513203063299094, 1927962850556116462, 1478354954023763254, 2171025288653745106, 1982419462658320906, 1900624593250929886, 1712062747678665506, 13, 1523637241036659290, 1334068241975258214, 1244387675994790690, 17, 1550197043782990966, 0, 4513859614894200398, 1749336183898380410, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 1515113707317762434, 1443100213693708834, 1163850648618294010, 5, 1757371422927543470, 1415665199406423118, 1865822852063443034, 1812193073233893122, 1595510117523724658, 1541924319134111754, 1487960288115742994, 1217717922286680554, 1236031388201916642, 1829209114657119122, 1730574125845846658, 1469497288694324098, 1451799549776607922, 2324473072704297786, 2963377254326936970, 2909817939091350302, 2666139146612975498, 2675146913482319114, 2630585965396829770, 2576973779155666050, 2152870153763227674, 0, 1910762091347797778, 1658463755300800546, 1604851568615405226, 13, 1262630773275187426, 1280944239190464442, 17, 13, 2386969373732395338, 0, 2856372449216304634, 3744521670581294474, 2684840268562141950, 2198992468476097810, 0, 3397650423291582890, 3217575651168356954] ++ tail) = some tail from by
      intro tail
      rfl) suffix14658
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix14658 = some suffix14788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 1783433628120493150, 0, 0, 17, 2458973052333608206, 2341879084283022774, 17, 0, 3517317444641745506, 3706468492323645714, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 3842210299126445810, 2035634662487801382, 1694012307299900686, 2269822439331405302, 1963806930510036502, 17, 2152729038535576130, 1874104374495189026, 17, 1540266256501234298, 17, 2386914755233516606, 0, 1504219865287823254, 2625606277812735114, 1324093146255200254, 941692125161349022, 942391414028410374, 870738440663375078, 609059071123349222, 555442486458408398, 1675594145848803070, 1459245356184903678, 1217110991423512030, 960357434319470230, 17, 1405659643552709702, 1103663382047669670, 1014259892083473694, 942611316748205042, 636313765696593086, 17, 1288944285081345302, 0, 3139201242727717478, 1289898412828793474, 888400910064033182, 1087192294622239626, 898120635585141690, 1105585036599499394, 663924581660105846, 898401801491979058, 1514062693991153078, 1496589109416696918, 1270692392437137142, 1325399435449998622, 1172444422776823030, 5, 960766384176897414, 5, 1298162591122176666, 1253623574380730666, 987247091267419114, 951785642487126626, 924957558345923266, 961303014931528122, 636700794040916890, 682062245940738714, 1603905988112055422, 1514326577041980258, 17, 1289023450505288806, 1226276520646261798, 1217585980949748570, 987541760047914198, 987884807860050950, 1022325309452344942, 0, 726134726519168758, 952013722421828766, 483754096717733166, 736254536888359906, 798601527429176870, 357416044635331726, 2558052386590567290, 2170743333789387870, 1946029812166433934, 1612578515918528014, 2368901537567754162, 1639318852990413282, 1905031167469938170, 1022440260141644538, 2035635646026939010, 17, 0, 3576814404367017542, 2386976560633699606, 2793914318108788522, 1514787487854107546, 2019041292578724626, 1766716456591957070, 2369025345003042154, 1703477762293356346, 1902168094785148618, 1171824307979196834, 1946100395839552010, 1567542940610517954, 0, 3681289384545491410] ++ tail) = some tail from by
      intro tail
      rfl) suffix14788
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix14788 = some suffix14790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14790
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14461 = some suffix14790 := by
  have h12 : allH [] run_root_10 suffix14790 = some suffix14790 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix14790 = some suffix14833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([17, 3260613867308885874, 2622713461092866078, 3352520901752517930, 5, 2822341310390737626, 1578714108378934446, 0, 0, 1451500482597215042, 1740231712459200986, 13, 1559098690534197530, 1640537318371022810, 0, 1866156915663312626, 5, 2956974688254827082, 1596289501101157250, 0, 0, 609186615373405478, 1235758151278533442, 5721591547846294, 753828924953205950, 1694843743590423506, 1334529307992661190, 797876004777335514, 987445003876186554, 311839089265875874, 1549783628597451602, 1022765715415096494, 0, 1650405658421369402, 1281048899200490386, 5, 1316665027582761138, 735630341326248594, 1730635347001350778, 1316242634494188466, 2515316117812025634, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14833
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_8.v) T1_1 T2_8 L3 L4 L5 suffix0 = some suffix14833 := by
  have h12 : allH [] run_root suffix14833 = some suffix14833 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
