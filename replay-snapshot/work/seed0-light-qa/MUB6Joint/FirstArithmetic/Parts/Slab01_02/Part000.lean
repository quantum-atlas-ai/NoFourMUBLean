import MUB6Joint.FirstArithmetic.Parts.Slab01_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_2.v).add v.v) T1_1 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1115198434434154494, 2290496868909588254, 2408074020776844966, 2965790076052708894, 2876131387872648854, 3047567198177467430, 3575114839934541702, 0, 0, 0, 2713879367789488818] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1114301285274050558, 527474724520964094, 0, 0, 1, 0, 0, 1, 1, 3619082928090258830, 3182172018955796478, 2038462603346496114] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix23 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2073179418881306622, 3554967390067781302, 2722268209835462654, 2695677062058748698, 13, 2336163455410633482, 2669068880012401570] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix30 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 1070326900477394094, 1336347669357779898, 1308973691656207382, 1588461373459561274, 1151796399545777190, 1336003682147236894, 1417438434485599162, 0, 1498018713255804190, 1687539908350049178, 1723075592313633902, 1876559219998587706, 2362718835305347482, 1651616063571360762, 1858201044936997874, 1858632215877909394, 13, 2947949010414155506, 0, 9, 1561690730634222162, 1795750436628019754, 0, 2020965439160023370, 9, 1859103562181540274, 2048052548060617170, 2552397888072185754, 2264226167692531682, 3434690369621250054, 2201343834979083842, 2715220351129186310, 3029385442420056070, 2858574455451099142, 0, 0, 3210344170837250326, 0, 3989140937981886470, 0, 4607691636692067538, 4409410538258306346, 4336974273861695282, 4391017207653070514, 0, 4165837208656164906, 21, 4608337390715835230, 4607602616133375562, 0, 0, 0, 3590440861168572594, 4003707901511399818, 4580176827762350106, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_2.v).add T3_4.v).add v.v) T1_1 T2_2 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix89 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix89 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix89 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix89 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix89 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([6660164996103050, 699263417252315006] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix91 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 268273356497747174, 547954187153964102, 691514930037259302, 944147826122685378, 223879431641365646, 583586521005685846, 692104259147136022, 6968448370105346, 0, 5, 5, 5, 5, 1488678417527208746, 5, 5, 727639458052046246, 899242848614874090, 1867331389720861026, 6871408306846658, 1159765171476888782, 0, 5, 5, 1210106125274315698, 5, 5, 5, 5, 5, 5, 1489144652786244586, 5, 5, 5, 5, 5, 854329782685400358, 1007729547073813614, 1579541160941058770, 241418605411958062, 5, 403865078513794150, 1088200742411434626, 1124378608614243734, 13, 1273305585395170550, 1822542035177962322, 556406687792102822, 1191167558489734198, 718879574846340350, 1398641287631993610, 0, 5, 5, 13, 5, 348467260102278382, 0, 5, 5, 5, 5, 21, 5, 60703754621549838, 834961950529026818, 5, 0, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix163 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 665685674229062410, 21, 1192329813830548154, 1768830569458833682, 7610828463201226, 0, 1561536867726162234, 5, 1867447485341694322, 2578664099940398602, 1308236318651709890, 859802065474417574, 2336282676425651198, 1805360529032197642, 1, 7637028631984370, 1642161944628556046, 711338196213953502, 0, 1552476840373467770, 1894758847461980426, 9, 2147048808339150810, 998349617428953786, 5, 1471359760148863338, 1858660334491924266, 9, 2110703042733955442, 9, 1371884606721972962, 5, 9, 2119561369832208338, 1336624729108020002, 1796000210720127346, 1705876364763527626, 2066331065583966202, 656414369046854498, 1354256489711139050, 1174451823482427866, 1669873853154719530, 1669658142507064130, 2039027490332080658, 9, 2291238522687387786, 1043473351227341778, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1309343775448718218, 5, 1660624855620966986, 2318229050801256266, 5, 5, 1124301053735443074, 5, 1570262497514650514, 2245705182421711050, 1849538700077603442, 2462071766009157602, 1042770050475359202, 5, 1416780088845548210, 2119121419613763458, 1561475638671890978, 1993847273351411690, 0, 5, 5, 5, 5, 5, 5, 2453358270434244242, 2714849012996895866, 2182698597382878586, 2525333225090314990, 2651301192507848514, 2903815522074228042, 2452562799839147570, 2795241425116066758, 1, 0, 1624820840010209434, 2057342145709987234, 9, 2318203598681896610, 2976067493665173606, 0, 5, 5, 5, 817396898917776162, 5, 5, 7364392299477850, 763704981084698810, 287045188751194658, 1133431442072663730, 5, 403127607668766434, 304302994696961054, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 943269290604231378, 5, 5, 5, 5, 5, 782107007669582506, 0, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5, 1015801839171402106, 5, 1371788579843176594, 2101178016938849530, 5, 5, 943384052197488802, 5, 1254281633289124330, 2010622256572528258, 1623779112872728834, 2254080639147963802, 870851546546436602, 5, 1132324267510200618, 1902184511572014538, 6362248163023786, 438162377700014506, 6767125456632570, 816922400447788954, 0, 5, 5, 5, 5, 2506255204106629814, 5, 5, 5, 0, 1561744280580519034, 1435322596533344514, 1948688964999058802, 1299388368395695394, 0, 1, 1, 1, 0, 3452396887879733254, 4194769298003783686] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix363 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0, 1, 3519934393440440326] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix367 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([3209740713574019078, 3727179663223173710] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix369 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 0, 1, 4607691730377376358, 0, 4327967349049648138, 4048744353211733090, 3877607111803438738, 3652427121836918314, 4003707699699271226, 0, 4093779833309963818, 3796542133693089674, 3751506025658050594, 3589376585202411306, 3544340520133765058, 3877606763969914674, 3697462830389765866, 3625405167565285250, 3490297431904167738, 4607541851112759526, 4174844193662117194, 3850585157767193882, 0, 3553347719195568242, 3323664215559555138, 3841577632027641666, 3562354678368503570] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix397 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 0, 0, 0, 3697463058181806034, 5, 13, 3850585252297684842, 0, 3670441318532835418, 3643419634777090226, 5, 5, 3490297359166154738, 3463275701205330002, 3413736174208018578, 17, 5, 13, 3553347818323372090, 5, 3778527555063236594, 3724484290739906642, 5, 3616398002779170730, 17, 3580369197203687474, 17, 3404729262480857538, 3332671423496276154, 3251606711799359906, 3580369828294834482, 3422743635061516546, 3377707750498499098, 4300945241160742298, 3886613911861020522, 3652426756815046474, 0, 3368700293579761954, 3287635706487167402, 3197563499082877194, 17, 3125506025303828906, 17, 3251606935104006482, 3224585474811968010, 3098484831391840722, 3670441078081980466, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix448 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix89 = some suffix450 := by
  have h12 : allH [] run_root_4 suffix450 = some suffix450 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix450 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 1837476098445937234, 6327056307608138, 0, 5825472654515066, 0, 0, 0, 5975366912457242, 824342284819494026, 0, 3665938550802030770, 0, 0, 0, 17, 17, 17, 3152527700310198826, 3008412684150385138, 2648124868738976234, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix472 = some suffix482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1621304033775479474, 6908410379994698, 238698819848940138, 5636915959753338, 6371737619302186, 5914572547041178, 1315058421621885618, 58554220180151398, 2657131655484279482, 2053649271732357562] ++ tail) = some tail from by
      intro tail
      rfl) suffix482
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix482 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1873505118727048238, 1103389350787492974, 7410440944321430, 7410578098733454, 547622545041170438, 6486241656972794, 7041272445141014, 808532196903256070, 6011210170926322, 6300900799375394] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix492 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([7743409278403014, 917224380363620358, 7532500673298630] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix495 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3378012969669295206, 2965330091285826146, 4609320230161650582, 3699056191202633978, 2911146157913237922, 2029416997923858466, 917895916299683122, 4078353290757677062, 3708450417834214954, 2901272543529933426, 0, 763527769411958378, 9, 0, 1052489428169548126, 4455379452355548038, 2631124151099716422, 0, 1766383030395254978, 420788288270144930, 5, 1488009926712726006, 1469032742288093934, 0, 7179471248487666, 1097165145163874310, 808266566481842182, 3969898986306383878, 4608032480148984758, 3044438925892323986, 0, 0, 3627467479140832282, 4607901611157493058] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_2.v).add T3_10.v).add v.v) T1_1 T2_2 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix529 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([3745403569847670602, 3529317984462076106] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix531 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([4024590797509821014, 3362288973083952786] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix533 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([2901927852275423546, 0, 1686712417585522938, 2092001200037381826, 0, 521010602796550162, 1579480038487606346, 1080025580194603958, 2291162338253358922, 1931645040107754994, 0, 3943078415648198662, 3825456046629360802] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_2.v).add T3_10.v).add T4_7.v).add v.v) T1_1 T2_2 T3_10 T4_7 v

theorem ok_root_10_7_0 : run_root_10_7 T5_0 suffix546 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_0 ([3144115079511267858] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_10_7_1 : run_root_10_7 T5_1 suffix547 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_1 ([0, 2280193609543449082, 0, 1632581260167321970, 1515399710397846510, 5, 1605147002805416950, 13, 13, 2109558200955729762, 2360567909567887946, 0, 5, 5, 2649053372086179986, 2046094844694099818, 5, 5, 0, 13, 2550189684621056690, 0, 13, 13, 2478598283010210378, 2451035914135141098, 13, 2757619149205494966, 13, 5, 2531950986238785818, 0, 9, 2127089691495755998, 13, 2919374903360100122, 2622440793599259874, 9, 2830195714187588494, 2657128314920835498, 0, 2126769196095238734, 3017759263901611834, 2594887572962407682, 2927397549683767258, 2504517126908278298, 3170574458813411910, 2918338394565956738, 2802796408002835342, 5, 3225646719278510358, 3081197833202692790, 0, 13, 3261784814816929506, 2738755928990399090, 0, 13, 2946378908581705890, 3215627315849345522, 2990641097509697834, 13, 3171277414377782178, 3508510826119542418, 3251604178396018522, 3571359038844475978, 3073099822320424658, 3099637926691075842, 13, 3473410016360920290, 3490831073405826354, 3572185742362302530, 5, 2776592323368727254, 2947061361378587270, 3046131001013647146] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_10_7_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_7.l T5_2.l suffix624 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_7.l T5_2.l ([0, 79745609619208650, 403820762268979846, 448505468344594862, 1164928179709642538, 8282693660018458, 700855142219511194, 7992980349470170, 1696388376883622822] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_10_7_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_7.l T5_2.r suffix633 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_7.l T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_10_7_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_7.r T5_2.l suffix634 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.l T4_7.r T5_2.l ([0, 358547479651678562, 727315726393668342, 0, 5, 1641897318137460522, 21, 5, 21, 1695483920843272838, 21, 5, 5, 2073671076902073682, 1061136045673804742, 1965488336600561002, 1105970066555401226, 5, 5, 2236126170133296282, 1570157006394749806, 5, 5, 7619652586141082, 1114238050650552050, 7197843277968962, 1759034975400752154, 764553856439808606, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_10_7_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_7.r T5_2.r suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.l T4_7.r T5_2.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_10_7_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_7.l T5_2.l suffix664 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_7.l T5_2.l ([0, 1273032161262378142, 13, 630086141287566358, 0, 13, 1026112634949852270, 13, 13, 13, 990088238031579342, 13, 13, 0, 8951442978024378, 864414675090223102, 333262625336691886, 8916079194245666, 21, 13, 1273969210960769022, 288227792159448774, 684543558350067386, 13, 13, 1498937820471250774, 13, 1247193638160815938] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_10_7_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_7.l T5_2.r suffix692 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_7.l T5_2.r ([0, 8521191964117682, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_10_7_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_7.r T5_2.l suffix695 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_1.l T2_2.l T3_10.r T4_7.r T5_2.l ([0, 755100611166207518, 8080733112315206, 799759311176727942, 791531248432082942, 0, 2056262671467928322, 872797300219444002, 1921005621319039610, 926502477468006922, 13, 1696722368567828206, 2389344325650013534, 1327519557429788590, 2605033323742484858, 99, 2442719302411876634, 99, 13, 99, 2839114950846389302, 99, 1507620361728948330, 5, 1471402882426206194, 1777844645192006562, 13, 1921559947313673890, 2515216941367424850, 1840293354831607378, 13, 13, 2290766510932621938, 0, 21, 21, 396269234997186558, 17, 341945092588846710, 21, 99, 21, 99, 21, 99, 8978647504964950, 99, 8671144771201986, 990313759320513298, 801136454083278202, 8987804247086418, 926824273874515250, 21, 1202447910998621106, 17, 1152442938085603842, 324256922917378314, 0, 5, 926274199880726946, 5, 2236107588682800638, 1237162353208753766, 5, 1182873395356671366, 2271486283324848362, 538019031639128570, 5, 1290265617823168546, 2766819861986958502, 794868340467170782, 2622467385247923462, 1659489468735814862, 5, 1687557663728073466, 5, 5, 5, 2812304475908209274, 2128417666166159818, 5, 5, 0, 21, 413633697396636958, 21, 467386939683028070, 7888361255556818, 21, 142693073711789850, 89312719646981566, 8398731966212818, 250954647055735934, 8152630172707434, 999048674828606042, 971592272686609746, 21, 5, 21, 1174512949692201242, 180001332059052122, 1160716672898693346, 296708117616105506, 2299272333995175286, 0, 1588852254882959358, 1372714862922551294, 540147937886261246, 1, 1993828552924614654, 1143295693823234046, 1786645575066750974, 801127949680463870, 13, 1876850003328114686, 2317744841533591550, 1714738180438355966, 13, 17, 1904358541715742438, 972712871671172550, 13, 1733319389272305662, 2181756530422284158, 0, 1152021150619602934, 449935499715677990, 1124758038254571222, 503706265468784150, 1, 1, 1, 1, 1552379495475269630, 422869895951060990, 1309044699829227518, 323553544410328862, 2191573863339307006, 1534585605090455550, 1, 1345390671885553662, 1525802250196434150, 1768916979906125150, 999339100516248646, 1678568421529730158, 1008038754342984562, 2309150602307538942, 1598106177787727670, 2164851151427538710, 1543799486015917566, 2236556190639175562, 1107371664087185002, 2173128439517673418, 1264290514186794746, 13, 1994465719423687634, 2641633865520429922, 1886010767786408874] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_10_7_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_7.r T5_2.r suffix853 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_1.l T2_2.l T3_10.r T4_7.r T5_2.r ([0, 8240154462292514, 7915050663029290, 162004123259944958, 8548144935161846, 1143419482176989970] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_10_7_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_7.l T5_2.l suffix859 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_7.l T5_2.l ([0, 9, 701288346057859182, 1497439922187268102, 944122386216493062, 1921155123655500898, 1070745513078023134, 0, 9, 9, 2208383934205341702, 1515507706494300166, 9, 9, 2928500944872141414, 1668497036468203526, 9, 9, 9, 9, 9, 9, 9, 1759044575499382790, 2316874773235232774, 1749932097712812038, 13, 2119568412907655174, 2839159353519370878, 2029224655654482014, 9, 9, 9, 9, 9, 9, 2560025284798861318, 0, 9, 21, 323324755788751222, 8328851236496350, 458076948823638022, 21, 9, 9, 9, 9, 9, 9, 1, 953995227053658118, 1160734671323516934, 314661392704606214, 9, 9, 1867078696958795782, 1219080007136550918, 9, 9, 9, 9, 9, 1984216139724529670, 1, 2263806488964330038, 2317568647259500550, 1660651221476704262, 9, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_10_7_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_7.l T5_2.r suffix930 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_7.l T5_2.r ([0, 8407642957070814, 1390401400136482822, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_10_7_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_7.r T5_2.l suffix934 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.l T4_7.r T5_2.l ([0, 1451973252019449862, 952795574094278662, 1433528102209712534, 0, 2091211470804086806, 1470375141903503366, 2001104516908314862, 1380206546742185990, 2640315355985081022, 1578258484443459590, 2442157440116978510, 1551131685234405662, 9, 9, 2396986032621522950, 1893229902316236806, 3224987506868646030, 2334239000404037638, 3044676722097123454, 2190009703301853190, 5, 1713824324625625094, 5, 5, 2649947145938924190, 1957000433671074006, 5, 1893827193964851566, 1, 1, 5, 1, 3162680222327762950, 2433845665046450182, 2937500639992737998, 2316664336883068934, 0, 21, 21, 619907699625455622, 21, 592701581107531782, 21, 1, 1470384513513205766, 1578417931000905734, 890009976928722950, 1506246116284293126, 907883663413870598, 21, 21, 1201038644110635014, 21, 1164860519417286662, 21, 1, 1, 1839942938641149958, 1299968938379886598, 1776795932628963334, 1299854657672228870, 0, 5, 5, 2288991381248537598, 1505990350240477742, 5, 5, 2288697477311688710, 1794018880645541894, 2792554633715773894, 2036698397296873478, 17, 1892433821370937566, 5, 5, 5, 5, 5, 5, 5, 2199447781448298502, 5, 5, 501952040667181262, 1, 2577195465056808966, 1992748684485959686, 2522277435936862302, 1884073272756318214, 1, 2308113572426674334, 1714316631115984902, 2253675084726137430, 1596880353484533766, 1, 1, 1, 2721609848067018758, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_10_7_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_7.r T5_2.r suffix1035 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.l T4_7.r T5_2.r ([0, 8003387189018902, 21, 1480024963219030022, 1362509396376682502, 1151846726130130950, 1043509929437466630, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_10_7_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.r T4_7.l T5_2.l suffix1044 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_1.l T2_2.r T3_10.r T4_7.l T5_2.l ([0, 13, 1606963053177198698, 0, 2677433966803224962, 3199051078715648130, 1556948055669081918, 2974504415691402278, 9, 9, 9, 3171827936435152258, 13, 13, 3599757096974199490, 13, 13, 2668699445607544154, 13, 13, 13, 3424468555422405238, 13, 0, 1107134052261599746, 8873466132494722, 103, 8574836566738610, 2300037595339743094, 1381731509303516590, 1548868843807787318, 765196031984934286, 9, 9, 1651397191389414758, 899395001074037710, 2938660896215407710, 2056493248842570522, 2282151024712935302, 1512893691617343170, 1544387233973822986, 1017809391161643318, 306242818499109766, 13, 1805833506658334614, 1071853586550934058, 2497915183639020438, 1089464286223012550, 2335645344671105030, 1044103357873889286, 13, 2066409937705114202, 2417821679416235546, 1634803314355001098, 13, 2309313075532692646, 9, 3100244953463448794, 2569929325491983542, 3307612459276863818, 3182514828660971778, 2749834607954261394, 2120760025653486102, 2696613846686083250, 3289958700767101590, 2867553623689273350, 3353985461538760098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_10_7_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.r T4_7.l T5_2.r suffix1111 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_1.l T2_2.r T3_10.r T4_7.l T5_2.r ([0, 234185208818349770, 1553114688902929290, 1697063671680832238, 2345163592745097306, 5, 1229480055686316742, 17, 2192634967808647174, 2868789629082014762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_10_7_2_b14_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l suffix1122 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l ([0, 3207724026360633266, 99, 3144282299751724842, 99, 13, 99, 3324844004355320586, 99, 3922798011682534786, 103, 3679445765601113386, 99, 3779351325828295154, 103, 3868983513674688954, 99, 3163250979537483266, 103, 3000998659715233202, 99, 13, 103, 3280282996744534322, 99, 3725475256160891914, 3352120999368699910, 3599172482625434502, 359, 13, 103, 3716520832830502890, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_10_7_2_b14_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r suffix1155 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r ([0, 99, 103, 99, 99, 99, 103, 99, 99, 103, 103, 99, 107, 103, 103, 99, 103, 103, 9005732308750598, 99, 8689390418989110, 103, 363, 99, 363, 103, 1210266192945143814, 359, 363, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_10_7_2_b14_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l suffix1188 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l ([0, 2847062951800600386, 99, 2630864197725976490, 991695920477239574, 3324470170201021266, 99, 3305954394113031170, 99, 3377705062569276794, 99, 3125503830955677218, 2414226176970060694, 3841575042273147314, 99, 3535330731133032882, 371, 2802770345218536938, 99, 5, 5, 3280036705905490226, 99, 3126765111176329538, 2487879147766937642, 3306447809368028178, 359, 5, 2496333057498280718, 3779201791556245434, 359, 3688857334630578146, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_10_7_2_b14_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r suffix1221 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r ([0, 99, 7797038342136790, 5896553990428742, 7568408374916146, 99, 99, 99, 99, 99, 403401795577798662, 1158532465766166630, 168986139497320470, 99, 99, 99, 99, 99, 188411278769778910, 1317692428790002598, 368194632498016782, 99, 99, 99, 99, 359, 1151297493866475526, 1749404829693767942, 998043340957749254, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_10_7_2_b14_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l suffix1254 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l ([0, 13, 13, 3136299750037556806, 13, 13, 3635785893284392198, 3761398499479112734, 3707478449361603854, 13, 13, 3644775499883368102, 13, 13, 3109682772167158722, 13, 13, 13, 3572955400198744714, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_10_7_2_b14_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r suffix1274 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r ([0, 103, 363, 99, 107, 13, 2245828419512721406, 2758631232292311038, 2101678218586898430, 103, 103, 103, 103, 3370698252302704638, 2704720584620646262, 3361462457532743678, 2641564722452856830, 363, 363, 359, 363, 13, 2363444702437584894, 2921138517782351606, 2210392820833333246, 103, 103, 103, 103, 13, 3002537735329587198, 3415927547187908038, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_10_7_2_b14_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l suffix1307 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l ([0, 3396892801914080574, 3099971885554298582, 3414577346717474270, 3036503675925299190, 13, 3253305379049754622, 1, 3154024091621871614, 3824070662162000990, 3779043462039752038, 3886663659965787366, 3742495824113585638, 3734403289641561518, 3707504837120536334, 3797119432764329510, 3761134616075947974, 13, 3091501247555165162, 3352059115252153298, 3046236552431426662, 13, 13, 3208480488371990054, 3698532822171994762, 3626699528338401914, 3752250562091195090, 3662336898916448954, 13, 3581918618593954998, 3680527219453365350, 3626673139656412438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_10_7_2_b14_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r suffix1339 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r ([0, 99, 99, 99, 99, 2659411474532380670, 367, 2524136591595589630, 111, 99, 99, 99, 99, 3298139555421663230, 107, 367, 111, 99, 99, 99, 99, 2867024953052983166, 2003245052953866238, 2749808337170132990, 1813891974758338342, 99, 99, 99, 99, 359, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_10_7_2_b14_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l suffix1372 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l ([0, 9, 9, 3697460864399279218, 3269936272355492406, 4363992445522897058, 3878123411202451370, 4048740952249378850, 3922675785569183434, 9, 9, 9, 9, 4175149390751912518, 3608303601345138710, 4120798580900098430, 3369534046646710278, 13, 4238674508135220538, 4238190722499540586, 4472245962314789750, 9, 9, 9, 9, 4300942557361931594, 4139033380126155606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_10_7_2_b14_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.r suffix1399 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.r ([0, 9, 9, 2487040992165978222, 1632250712238571526, 3189746492748281538, 103, 103, 103, 9, 9, 9, 9, 9, 9, 9, 2694422251101344694, 2712981113565372422, 1984076080253861894, 2559762217908977670, 1920902651464663046, 103, 103, 103, 103, 9, 9, 2874636106214146054, 1, 9, 2965165418799505958, 3608207578760298894, 2901877855872466950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_10_7_2_b14_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.l suffix1432 = some suffix1458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.l ([0, 3463273966883337426, 3143519055167689182, 2909332071651767006, 3787532551475324938, 3607389017653855906, 17, 3332669749202773730, 3305648873798181382, 3625403845844272546, 17, 3805547036036436510, 3198230409607098374, 3544338570804138766, 3026909128850141318, 4183848665782580786, 4147820186876629830, 3886611519533241994, 3751503925950092286, 17, 3405123597443960838, 3323777492224299014, 4039734139399578986, 4012712941386048262, 17, 3724482856872915870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1458
  | decide +kernel

theorem ok_root_10_7_2_b14_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.r suffix1458 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.r ([0, 2315666943466233862, 1524014881712627718, 2126216919327625222, 1352684736185278470, 107, 107, 371, 107, 2783733441733394454, 2145054053374074886, 2666340955890327558, 2018777444825522182, 3278873686980682710, 2595022298257048190, 3134512388445987806, 2450450065531822478, 2424531272483426310, 1830707616434446342, 2298254732629151750, 1713491009451732998, 359, 107, 359, 371, 2757437099982241798, 1, 2667193712294047750, 2163446275027795974, 3634780824872304646, 2712612493643128838, 3458876805387235334, 2559305551257894918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_10_7_2_b14_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.l suffix1491 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.l ([3590521199108737362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel

theorem ok_root_10_7_2_b14_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.r suffix1492 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.r ([0, 3851629467348884502, 2785214397365099178, 103, 103, 3932962111344353086, 3019445068378414374, 4220651373273899006, 3082258037407227238, 9, 9, 3788017003081250954, 3180665213896767442, 5, 4319291396600224974, 3369987294466415442, 4041276986198518186, 103, 103, 103, 13, 3537701089606376894, 3969175410886134918, 367, 4139833515351979914, 3528000172607198914, 4247506653246064178, 375, 3753249865111444258, 4607855362560645906, 4140101976383822474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_10_7_2_b14_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.l suffix1523 = some suffix1546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.l ([0, 4093776724698131210, 4048741003528424162, 17, 3724482250874849922, 4238137945587453486, 4093776750144515566, 3931648027640187106, 17, 4228885014501526514, 17, 4103232266676529554, 4247321066615875802, 4201871653718882754, 4228884618615683282, 4004645655780985794, 4013239438563503034, 4103337819331136514, 4363992977662936866, 17, 4039734199243671338, 21, 4354985528763124346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1546
  | decide +kernel

theorem ok_root_10_7_2_b14_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.r suffix1546 = some suffix1579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.r ([0, 107, 107, 371, 107, 4256170159947390974, 107, 3994697919286611782, 367, 3823570991466014722, 3135233668315346674, 3517317677948995546, 3071638242182706786, 4237892600688368702, 3527098847622863706, 3886612194373315450, 3697461783636818882, 359, 107, 359, 367, 4094893570230307950, 367, 367, 367, 4391050249894864130, 371, 3985691523691291930, 371, 4607468557621922402, 367, 4427043432231217650, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1579
  | decide +kernel

theorem ok_root_10_7_2_b14_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l suffix1579 = some suffix1580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l ([2884599548804486194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1580
  | decide +kernel

theorem ok_root_10_7_2_b14_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r suffix1580 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r ([0, 1831814162062242342, 801436346206908470, 1795539469399487070, 990103994422522062, 2345553019652797962, 1292530001643042106, 2192040022100669810, 1166244957653038054, 2344670521179418630, 1633648013776998406, 2227418944497373190, 1615431502445096966, 3092433634447766286, 363, 359, 359, 2038716136723313270, 2354090555517957314, 17, 1, 1, 2353669086954647630, 1, 13, 2219796257302376566, 2786075403226182302, 2129249872564449502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_10_7_2_b14_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l suffix1608 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l ([0, 5, 5, 5, 5, 2704561802661852818, 5, 5, 5, 2695089205935075854, 5, 5, 3671682748130506306, 3208366732800423090, 5, 2983099211181978906, 5, 5, 5, 5, 5, 5, 3091642715599795250, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_10_7_2_b14_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r suffix1633 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r ([0, 1750327808820769478, 1070878662565294454, 5, 1097693655113658918, 2074691838907774298, 1237801560918979590, 1975428255460619674, 1246501137385780322, 2119200852311797862, 1552258116760555526, 2028997089966420302, 1444083919166033926, 359, 359, 359, 383, 5, 2254844602924135610, 1714927802911814582, 5, 5, 2272490176204763350, 1, 5, 5, 2623787903402111710, 2056915545059488102, 2497555455748862790, 1984655855504585214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_10_7_2_b14_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l suffix1663 = some suffix1664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l ([3037783508357441730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1664
  | decide +kernel

theorem ok_root_10_7_2_b14_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r suffix1664 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r ([0, 13, 17, 2705431928159853042, 1742889314942409098, 13, 2400035975744581174, 13, 2413925369751742058, 359, 359, 13, 13, 363, 13, 17, 17, 13, 2688082012597646426, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_10_7_2_b14_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l suffix1684 = some suffix1685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l ([3217478892130064650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1685
  | decide +kernel

theorem ok_root_10_7_2_b14_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r suffix1685 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r ([0, 2561255416096880986, 1652360556859578466, 2371840958800066794, 1588941172846155762, 2903317632603282582, 2237581577862212758, 2840240900527504598, 2102157449383533442, 359, 359, 359, 367, 3371102656418147130, 367, 3397974720152738642, 367, 2615254949189121906, 2003412552217785986, 2479980255423493962, 1931100249430947426, 13, 2399649583207037450, 2876419334207429226, 9, 3101221325264385458, 2471452568035783730, 2893889106134169018, 2327060732459349098, 13, 3039089726087493818, 3362288970510514450, 2822662432608999434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_10_7_2_b14_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l suffix1718 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l ([3627077847727534086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_02
