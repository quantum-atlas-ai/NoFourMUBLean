import MUB6Joint.FirstArithmetic.Parts.Slab00_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_0.v).add v.v) T1_0 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 3290583222458899894, 1958973708241076222, 2030371775372881918, 2571436920991129510] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([315248925502532750, 1661771093794515946, 612486094014532602, 2012884739909044994] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1688847807528743946, 8240025722980282, 0, 17, 0, 774615976215496946, 657522265653274970, 2156560121653803762, 0, 17, 17, 0, 54039422503324122, 477378306780989738, 954759321637005738, 216169511607708002, 8906403052702338, 17, 342270184849508810, 909723059226323514, 144111767262751218, 765607802883713610, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix33 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([8749709542557338, 0, 576457816041891842, 1017810171078895810, 540428958943815626, 1035824354995263642, 0, 0, 0, 21, 63047390271867026, 477378053151844698, 8906935410420186, 8793010992183530, 21, 8563922436000114, 369009303093402202, 224779766152100418, 8995295629953218, 0, 783623055286683890, 540428645595457890, 13, 657522463263737954, 936745352196688082, 333263264591603946, 603478902772140402, 17, 585464487367764330, 720572746486851602, 13, 396313530651592898, 702557879993682258, 8687544378657026, 126096930725710306, 8696589479356298, 0, 21, 288227165062838506, 162126590596982762, 423334952205047930, 21, 0, 8731395609160106, 21, 8854236178524538, 8379483772455458, 8230293595973738, 0, 1035823684800297634, 117072077525089130, 7820862459075490, 1328214450300361282, 1116342958278150786, 0, 5, 819650997591046514, 0, 8871424193411874, 225034852237531922, 8264185602149422, 7820558078630378, 1794315021996104926, 2605024594720980454, 0, 0, 7151935437200414] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix100 = some suffix107 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 5780685507500778, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix107
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix107 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 0, 0, 2233792349503818854, 5399810776767678, 3307043771892625262, 0, 3571819653764255134, 2972383756715231906, 2080697384464895998, 1459174248783694754, 3395722611257974422, 2549045676291557938, 2288734604364975902, 1612385421237103670, 1948082627284143254, 0, 2197764337424108522, 2928723888317942894, 2476988475349371746, 9, 1838607376948746898, 807278321324052478, 5066152332864498, 6741402661318262, 21, 1245038429874122278, 0, 2756211189210869030, 2179750352002525778, 2467981087266270846, 1720383370248727146, 3197564493061803494, 2413937978899556890, 2847092558773792046, 2017770959660370434, 13, 13, 13, 13, 1068021612459617390, 482298575244560738, 257976211771026558, 21, 1442414117415824274, 852191878628288634, 835043893964163978, 114133703376078810, 1162676369681050630, 761627305114790418, 21, 21, 13, 13, 1005881613110971234, 537252165989329178, 736896579887344814, 6794704165914866, 609318555516602858, 42498321014786354, 294453609232738714, 5583976385056094, 555505987346276350, 1498294429788675302, 0, 6442500815383918, 6108095207803394, 1515078367815146518, 807459348145879322, 97368349654506498, 612854586076159562, 7224765292546186, 7366203178416082, 7959603866949922, 7585658446342034, 0, 1, 0, 1, 21, 21, 21, 0, 1, 177843804597533990, 21, 1624053214066253542, 610611580929227862, 1106856206716116926, 7797639266032718, 763338144401030106, 21, 21, 21, 1, 7726850739206562, 21, 21, 7384095286385146, 21, 0, 6513093242128850, 21, 21, 21, 6900456132479338, 6671406076643098, 7348498397055170, 7075579532535506, 21, 21, 21, 21, 285771866626210290, 6346311403366450, 21, 21, 21, 21, 21, 21, 7453888807692242, 7251432903911066, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7840718124730802, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6979139917195386, 21, 1, 21, 7959315886631082, 7673400140638066, 21, 21, 21, 21, 0, 0, 1157592228578240154, 0, 1936556392805660482, 1243591628622796474, 4846242264873114, 293789505359218194, 392543242319614870, 6363636485154314, 446779951285667754, 6091206801491738, 104836232674871162, 0, 5773869757810706, 6337231952283162, 7304183616849506, 0, 21, 21, 6890947386467914, 6574391414990010, 21, 21, 6662446502635314, 21, 21, 21, 21, 21, 21, 21, 7005253193164658, 0, 0, 9, 0, 7260544850135170, 21, 6786019850995858, 8161409944685338, 0, 21, 21, 21, 21, 21, 0, 0, 21, 21, 6425329235822258, 21, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_0.v).add T3_6.v).add v.v) T1_0 T2_0 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix324 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([1, 3055359976837976030] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix326 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

noncomputable def run_root_6_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_6.v).add T4_2.v).add v.v) T1_0 T2_0 T3_6 T4_2 v

theorem ok_root_6_2_0 : run_root_6_2 T5_0 suffix328 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_6_2_1 : run_root_6_2 T5_1 suffix328 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_6_2_2 : run_root_6_2 T5_2 suffix328 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_6_2_3 : run_root_6_2 T5_3 suffix328 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_6_2_4 : run_root_6_2 T5_4 suffix328 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_4 ([2660588169493814486] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_6_2_5 : run_root_6_2 T5_5 suffix329 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_5 ([0, 2848917404477520842, 0, 13, 13, 13, 2452064857639132042, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2038524489529879178, 0, 9, 2640354024572258426, 9, 13, 9, 13, 13, 13, 1759170118561385258, 0, 13, 13, 9, 2414826598242109674, 13, 13, 9, 13, 13, 13, 13, 13, 13, 13, 1758211448771725994, 1172497207649683354, 1326481610691013274, 619108607251506922, 13, 13, 1741261376825833906, 13, 13, 13, 13, 13, 13, 13, 13, 13, 9, 0, 9, 2073181946609518674, 9, 9, 13, 9, 9, 13, 9, 773365688748714618, 7349004641928714, 9, 7889354335143354, 9, 530276863165965578, 9, 8743141589132286, 13, 13, 9, 21, 13, 13, 9, 13, 9, 1588068621452182866, 9, 1210091707939333450, 13, 13, 13, 13, 13, 13, 2191691708718646354, 1525185352038360298, 934747608153343922, 1975948862195505794, 0, 1150691693608662762, 755430456606022050, 0, 13, 13, 853454117816416522, 13, 13, 13, 13, 13, 13, 13, 13, 13, 331405997627586570, 13, 7507283882432426, 7278336654091818, 5, 13, 79881717540075290, 13, 13, 13, 13, 13, 1246591096641935354, 854430484125299946, 13, 5, 5, 7942209409140338, 8329641220289810, 189054423858043682, 0, 8321101365762386, 0, 322539535148562618, 7041125337892418, 7788646376761418, 7418867552519690, 674145761256667154, 214576289914406266, 170353931305359266, 7823796917921050, 13, 13, 115338767959431474, 7023421340092226, 13, 13, 13, 13, 7735569850308442, 7497886666778122, 7915554649450282, 7682312470414826, 8039266895255258, 7770754478482786, 8206048948184746, 7933172865533258, 7427972924241946, 7243057658554090, 7594806533515226, 21, 13, 13, 7850090715527042, 7629982533944898, 8303053796411618, 0, 8091639022569434, 7708760539555298, 21, 21, 8628586882918210, 8100444209095930, 8874473618376442, 8328807494657242, 21, 21, 21, 21, 13, 13, 8171267472623650, 7814682787817018, 21, 21, 21, 21, 8346494278387330, 8073656858764602, 21, 21, 21, 21, 21, 21, 7959792669804370, 21, 21, 21, 719960211049797578, 350321994817045690, 314864942728652722, 8241885476349114, 178934520014887306, 7392968471529322, 7907461865605370, 7515821557049130, 13, 52912895563253242, 8258713669277682, 7933164015502986, 8179351113025498, 7906612402128538, 8602190692808466, 8214982555780450, 8135637187683730, 7744194044282666, 21, 8021563006797394, 7942243416917578, 1327787831799968890, 2256302632614594054, 7727022102554450] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_2_6 : run_root_6_2 T5_6 suffix565 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_6 ([0, 0, 13, 13, 13, 1523505299919602738, 1496180237508600222, 13, 13, 0, 2162677796385318058, 1703886778234987650, 13, 2019763274704782030, 13, 13, 13, 0, 13, 13, 1757019579016201514, 1342442123717308958, 13, 13, 13, 13, 13, 13, 13, 13, 13, 789436153448121578, 563996687969198758, 141401592344953782, 6012026181370198, 13, 13, 583264528848986830, 312740688760954886, 13, 13, 13, 13, 13, 13, 13, 13, 933797631986696550, 394201304759075774, 456882264315060558, 1380551195753513534, 1, 1007077881964405310, 1, 13, 13, 456935040285394322, 474623983873442718, 13, 13, 13, 13, 1060364613887689062, 2092243038987526150, 1, 1452863876078297510, 1, 1914856671983511582, 825913550457053950, 13, 13, 0, 13, 196104494849385422, 312784669141836166, 736985050605118014, 880739539061014534, 13, 13, 7656302215423234, 7392488337556350, 8021709467927366, 7779911659602206, 493218924824404046, 0, 0, 6794611819078794, 6565819238728470, 7154821985494138, 6934859849458486, 13, 6900311283188150, 7498110064239454, 7234133162123750, 13, 13, 6812126494295506, 6618526833984666, 13, 13, 13, 13, 7313074459231474, 7145905943725054, 21, 21, 7559519665734706, 7374750391059230, 7735157957878834, 7559193374507822, 7075820423636458, 21, 21, 21, 13, 13, 7462736730056002, 7304347127702602, 6988254497030678, 7489218899231930, 7225439540372222, 259911353259229726, 430687439521193990, 7885575593869926, 52631369962258438, 7049835322279354, 6706848130532362, 7234295401768394, 6979260520834162, 13, 13, 7577772459033618, 7313950167351846, 7708855246783834, 7506605409059866, 7726301278291346, 21, 7986258602689502, 7806016236167710, 7950902297920570, 7805835700888254, 7533053594961466, 21, 21, 21, 7797202681767186, 7603731765642166, 7761880745149754, 7603585598514186, 7243520924992070, 1142687248707805302, 1, 2071097274310500362, 1, 983046956719855910, 7084950631719986, 268936144171696998, 475802660094992630] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_6_2_7 : run_root_6_2 T5_7 suffix723 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_6_2_8 : run_root_6_2 T5_8 suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_6_2_9 : run_root_6_2 T5_9 suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_6_2_10 : run_root_6_2 T5_10 suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_6_2_11 : run_root_6_2 T5_11 suffix724 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix328 = some suffix724 := by
  have h12 : allH [] run_root_6_2 suffix724 = some suffix724 := rfl
  have h11 := prepend (f := run_root_6_2) ok_root_6_2_11 h12
  have h10 := prepend (f := run_root_6_2) ok_root_6_2_10 h11
  have h9 := prepend (f := run_root_6_2) ok_root_6_2_9 h10
  have h8 := prepend (f := run_root_6_2) ok_root_6_2_8 h9
  have h7 := prepend (f := run_root_6_2) ok_root_6_2_7 h8
  have h6 := prepend (f := run_root_6_2) ok_root_6_2_6 h7
  have h5 := prepend (f := run_root_6_2) ok_root_6_2_5 h6
  have h4 := prepend (f := run_root_6_2) ok_root_6_2_4 h5
  have h3 := prepend (f := run_root_6_2) ok_root_6_2_3 h4
  have h2 := prepend (f := run_root_6_2) ok_root_6_2_2 h3
  have h1 := prepend (f := run_root_6_2) ok_root_6_2_1 h2
  have h0 := prepend (f := run_root_6_2) ok_root_6_2_0 h1
  exact h0

theorem ok_root_6_3 : run_root_6 T4_3 suffix724 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([1080264307370249774, 2489059716997123002, 0, 9, 0, 151877736727045842, 9, 304489951219787658, 9, 9, 709778732963014458, 13, 8734164355771154, 0, 8294017076562098, 7858473821849250, 8215239356941594, 21, 7885532048279034, 21, 8082731671717314, 21, 21, 7805654054152034, 395208456998216938, 7612561182541538, 21, 305070493862061458, 0, 0, 7287535053808566, 710104189181018694, 133001322456024410, 159706261408547718, 13, 664461263210160662, 835395738793476590, 1299750284899394078, 1, 493262904165328058, 583079810434704150, 295183685490541730, 421011796726924014, 13, 1164422394239443158, 13, 1087869996893544630, 0, 7585795391366418, 21, 7907325157450510, 7683119719514334, 21, 21, 21, 7612767726928986, 7401713378198198, 21, 21, 21, 21, 7915597566248066, 21, 21, 21, 21, 21, 21, 21, 7252248248107790, 7462864720004378, 421926590098793102, 1, 7339899747485066, 7137735754556506, 21, 21, 214743415053656950, 385660298753040846, 160629850957202238, 376573934853939654, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix806 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([463698692351239898, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_10 : run_root_6 T4_10 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix808 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([2891317327266713414] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix324 = some suffix809 := by
  have h12 : allH [] run_root_6 suffix809 = some suffix809 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

theorem ok_root_7 : run_root T3_7 suffix809 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1, 3043975432127911662, 0, 1, 2911650596872642566, 0, 0, 0, 0, 953368938104644134, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add v.v) T1_0 T2_0 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix822 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix822 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add T4_2.v).add v.v) T1_0 T2_0 T3_8 T4_2 v

theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix824 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix824 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix825 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_8 ([0, 3396531895384670214, 2900326378189804626, 1, 3395722689396568094, 3459921196612092590, 0, 13, 2927348019045795202, 13, 13, 3716960523844845574, 0, 3949665150875783990, 3449765120177055122, 4589211447786459142, 3886614133607830430, 21, 3751506474966034106, 21, 4391017372617848034, 21, 3706682393037357110, 3206571221654176614, 1, 3715521865514962950, 3788239766838280926, 3490298358276015282, 4265981623439065094, 4336974941870510294, 3368700516458259462, 3796542455314182422, 13, 3634413117391627570, 4499834441382297606, 4264916953428967982, 4382010286553915942, 2387523526907302094, 2721506205463625734, 13, 0, 13, 13, 13, 3118570640083607558, 0, 1, 2648477218865332430, 1, 13, 0, 13, 13, 1, 2513052570913170158, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 0, 1, 1, 3170947551720227014, 1, 1, 1, 3350686916787184278, 1, 1, 1766989779454935046, 2189716987819778358, 1, 13, 1, 3536125711912214534, 13, 1, 1, 3779781345926889478] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_8_2_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.l T4_2.l T5_9.l suffix920 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.l T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_8_2_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.l T4_2.l T5_9.r suffix920 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_8_2_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.l T4_2.r T5_9.l suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.l T4_2.r T5_9.l ([2648124219546859026] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_8_2_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.l T4_2.r T5_9.r suffix921 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_8_2_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.r T4_2.l T5_9.l suffix921 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.r T4_2.l T5_9.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_8_2_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.r T4_2.l T5_9.r suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.r T4_2.l T5_9.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_8_2_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.r T4_2.r T5_9.l suffix924 = some suffix1019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_8.r T4_2.r T5_9.l ([0, 3422742985777034714, 17, 3742498532971714298, 3323663407285155938, 17, 2792239592322844098, 17, 3134512970771805094, 2711174185143768578, 0, 17, 17, 17, 3634412635877140658, 17, 17, 17, 17, 2945362117092017714, 17, 2963376875983816922, 17, 3206571066774562754, 2945362073882044490, 17, 17, 17, 3224585379602606066, 17, 2549044984727529570, 0, 3652426626801612282, 17, 4192857989322617758, 3796541093550085338, 4075765016906508170, 3733491299516221474, 4607444103531550130, 4336972919255619202, 17, 17, 3922642329725482186, 17, 3877606736725034954, 17, 4400023812304819778, 4021721323656955658, 3206570590579332122, 2927347224896689466, 3643577414203732118, 3278627343190413870, 3625405454020896218, 3242599258388285146, 4481202860335297022, 3859591565466801134, 3215577837162194202, 17, 3580369024828396174, 3260613279645701110, 3526326288281749130, 3251606526546691914, 4102786546589127690, 3652426386585507178, 0, 17, 5, 17, 17, 3931648815705577306, 3616396678874478594, 17, 17, 17, 17, 2684152690567624210, 17, 2918339201420088230, 5, 2936354303598520218, 2666138162974050354, 3359691809645942122, 2945360429506623098, 17, 3008411554635019514, 17, 17, 17, 3323663450821940834, 3044440119524251418, 3278628038781142090, 17, 17, 3544340425041806682, 3107490874933413706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1019
  | decide +kernel

theorem ok_root_8_2_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.r T4_2.r T5_9.r suffix1019 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_8.r T4_2.r T5_9.r ([0, 17, 2422943267842914578, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.l T4_2.l T5_9.l suffix1023 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.l T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.l T4_2.l T5_9.r suffix1023 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.l T4_2.r T5_9.l suffix1023 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.l T4_2.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.l T4_2.r T5_9.r suffix1023 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.r T4_2.l T5_9.l suffix1023 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.r T4_2.l T5_9.r suffix1023 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_2_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.r T4_2.r T5_9.l suffix1023 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_8.r T4_2.r T5_9.l ([3287634860111898402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_8_2_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.r T4_2.r T5_9.r suffix1024 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_8.r T4_2.r T5_9.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_8_2_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.l T4_2.l T5_9.l suffix1025 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.l T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_8_2_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.l T4_2.l T5_9.r suffix1025 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_8_2_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.l T4_2.r T5_9.l suffix1025 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.l T4_2.r T5_9.l ([1963578128831459726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_8_2_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.l T4_2.r T5_9.r suffix1026 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_8_2_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.r T4_2.l T5_9.l suffix1026 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.r T4_2.l T5_9.l ([0, 2044642673040221650, 13, 1594282633018624186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_8_2_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.r T4_2.l T5_9.r suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.r T4_2.l T5_9.r ([878209734198258282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_8_2_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.r T4_2.r T5_9.l suffix1031 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_8.r T4_2.r T5_9.l ([0, 2197765069036614542, 1801447829540984338, 2522155994809126918, 1954569950852543390, 0, 13, 17, 2287837078880912482, 2089678437687649658, 13, 2143722027907713138, 2458974182061581858, 2206772259532875546, 13, 17, 2531031312687801682, 17, 13, 17, 2693161113668789954, 2495002472509155194, 13, 13, 1360553279547310742, 1058477853230449494, 13, 13, 13, 1171437279338751370, 13, 1630311697160234106, 13, 13, 13, 1666472598501811730, 0, 17, 1900527064477001282, 17, 17, 17, 1981592037830805450, 1738397477740398690, 17, 17, 17, 1040340240480659050, 797145757901423714, 21, 1103636994272937978, 17, 797330647300769354, 382814678023603986, 1486196277198136690, 17, 1477189309686687450, 1288037910697895818, 0, 2422944827453059286, 2134714142181069510, 1, 2270445799089287174, 3, 3, 2982538001277145094, 2612701735126298790, 2675146320543294198, 2458973297995220042, 1, 2630109693333745942, 2945362495292261498, 2648124610832770490, 3458842723509194758, 2972383273138049654, 1424122068436324358, 941718076753571846, 1406665178257772550, 1280051436141183038, 752620106805178670, 1767507396196945926, 1289800329180155910, 1783654038624927750, 1549246766831845758, 1739206328384270342, 1901020419035865622, 1567279057922974454, 2127021812866760710, 1739180133319905286, 0, 1873505136298701858, 1576267363499939098, 1927969737149509958, 1567655146979062430, 3, 1684353831509456594, 2144142407170519686, 1675714994810909714, 2260814734102955330, 17, 2350886293199065790, 2089677317385671654, 2413937198440695458, 2188757041137928026, 2603087837606966314, 2278828441295115610, 599268394444206446, 410240011799491382, 924489670220075014, 618209487982694790, 184779405857641078, 31841195314558090, 600371251759665158, 321121386028069454, 1369102498294350614, 1148425893307196466, 1342423368740737030, 1121808284772741606, 1351088314339910794, 1112397250747327922, 1243256366332104838, 1004661960852517598, 2639117471850374218, 2972383784322797878, 2513016137091908722, 2693160924925388162, 2305850850341676938, 3179549513000641062, 0, 17, 2603088052455670834, 17, 17, 17, 2810253635037660522, 2585073473423132226, 17, 17, 17, 9, 1891519711514046910, 9, 1945563301599774122, 1774426309685216890, 1981591781202797294, 1747404338670429258, 17, 9, 2368901365967012978, 9, 1104652942740530186, 203418446324024866, 1289687315256172550, 5659873130984030, 1784146730969613270, 1121405094103991802, 2153731905351426054, 1243002104242201006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_8_2_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.r T4_2.r T5_9.r suffix1189 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_8.r T4_2.r T5_9.r ([0, 1161936450685315410, 1112396137923794994, 67560234846616394, 17, 2152727694623385554, 21, 5922686315144954, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.l T4_2.l T5_9.l suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.l T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.l T4_2.l T5_9.r suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.l T4_2.r T5_9.l suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.l T4_2.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.l T4_2.r T5_9.r suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.r T4_2.l T5_9.l suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.r T4_2.l T5_9.r suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_8_2_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.r T4_2.r T5_9.l suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.r T3_8.r T4_2.r T5_9.l ([3350685650924979198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_8_2_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.r T4_2.r T5_9.r suffix1199 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.r T3_8.r T4_2.r T5_9.r ([2513015364361955514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_8_2_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add T4_2.v).add T5_9.v) T1_0 T2_0 T3_8 T4_2 T5_9 suffix919 = some suffix1200 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_0 T3_8 T4_2 T5_9 suffix920 = some suffix1200
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1025)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix921)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix920)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix920)
            · exact ok_root_8_2_9_b0
            · exact ok_root_8_2_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix921)
            · exact ok_root_8_2_9_b2
            · exact ok_root_8_2_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix924)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix923)
            · exact ok_root_8_2_9_b4
            · exact ok_root_8_2_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1019)
            · exact ok_root_8_2_9_b6
            · exact ok_root_8_2_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
            · exact ok_root_8_2_9_b8
            · exact ok_root_8_2_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
            · exact ok_root_8_2_9_b10
            · exact ok_root_8_2_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1023)
            · exact ok_root_8_2_9_b12
            · exact ok_root_8_2_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1024)
            · exact ok_root_8_2_9_b14
            · exact ok_root_8_2_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1026)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1025)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1025)
            · exact ok_root_8_2_9_b16
            · exact ok_root_8_2_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1026)
            · exact ok_root_8_2_9_b18
            · exact ok_root_8_2_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1031)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1030)
            · exact ok_root_8_2_9_b20
            · exact ok_root_8_2_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1189)
            · exact ok_root_8_2_9_b22
            · exact ok_root_8_2_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
            · exact ok_root_8_2_9_b24
            · exact ok_root_8_2_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
            · exact ok_root_8_2_9_b26
            · exact ok_root_8_2_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1198)
            · exact ok_root_8_2_9_b28
            · exact ok_root_8_2_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1199)
            · exact ok_root_8_2_9_b30
            · exact ok_root_8_2_9_b31

theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix1200 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_10 ([0, 4817848894709022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_8_2_11 : run_root_8_2 T5_11 suffix1202 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix824 = some suffix1202 := by
  have h12 : allH [] run_root_8_2 suffix1202 = some suffix1202 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

theorem ok_root_8_3 : run_root_8 T4_3 suffix1202 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([3326201424422903814, 0, 1, 0, 4607945772774126438, 21, 4347181472444477446, 4535853459163910150, 4401215735522131974, 0, 1, 1, 1, 0, 0, 4607276771778008330, 4048741942228121434, 4327965952331461978, 17, 3787710194549436422, 4364381648570020182, 3652583470913287426, 3841577648790073646, 4391016570939601438, 3688454522641028458, 4608278934909808766, 4607715070673973862, 0, 2990518347361155090, 3224583306107598746, 4400023229766099822, 3463273966341974026, 4609038857351438670, 3960405706634847634, 0, 3046001580579336198, 2450967071152927150, 3146028230066909358, 3545237309373800454, 3287634414421864862, 1, 3743890735896186886, 1, 988612810067316742, 1, 2072951563993702406, 1, 0, 1568243003422668290, 2585072177111217562, 1954673005484652698, 3216836779591627646, 87918414340215898, 1388241006112027606, 0, 3950033742418599942, 3490296706697544502, 1, 4085369038613647366, 1, 2873822948830593030, 0, 3008411108624819706, 3895618900262761070, 9, 1, 3870808703412397046, 0, 1235824689577479034, 2639729815433087538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix1272 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_00
