import MUB6Joint.FirstArithmetic.Parts.Slab04_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_11.v).add v.v) T1_4 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3961770794107841758, 3844952585045977834, 1677947101289531042, 773066625003303590, 0, 3538134464704950278] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix6 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3583972505466776290, 3484372373354846570, 4476433604401961018, 0, 2780818235405113082, 0, 0, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix15 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3593526416181827674, 0, 3056600761258481466, 5, 3453624952203253498, 3683940774321910750, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix24 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4196001821489786886, 3975312198623826606, 3610525356732661766, 0, 3003045868975691242, 3638904218907304534, 2157220281488401414, 3308843911776273570] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix32 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([17, 0, 17, 0, 3111587126540993914, 2344871281119553842, 0, 3319148954852615158, 2904625130606958138, 17, 0, 3485016460292834294, 0, 3980570748407563214, 13, 17, 17, 3557531450580354458, 13, 17, 2346186297025881698, 0, 13, 13, 0, 13, 3863635488641259018, 3182804694902089778, 3281101404911041026, 2922832454874658002, 2327978385580324634, 13, 0, 13, 13, 2794123195254160194, 1894766406274533674, 9, 9, 13, 2076155630377878602, 1152345368782882706, 1760904043842459010, 1061724187675445466, 2741878541746669930, 2570908882364849026, 13, 17, 1886133040453085698, 1498841065338772474, 0, 1767354998747982746, 9, 0, 2262575938167143306, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_11.v).add T3_7.v).add v.v) T1_4 T2_11 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix88 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix88 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0, 1795555271497247322] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix91 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 2616588113128748770, 3570974066770712066, 5, 5, 0, 0, 17, 17, 2327846442638232010, 17, 1080859785572855126, 17, 17, 17, 13, 17, 0, 13, 13, 809966242975337990, 13, 864167768694188794, 13, 8308733567823102, 7903709822307694, 13, 0, 2679391784127175146, 2048385772482337862, 5, 1957123339763850334, 1634091581243923450, 791821033228213966, 5, 1218630410439761238, 1706685436841171186, 747365146048879530, 5, 1290916505722035082, 17, 8300887114030502, 5, 718942250209385670, 2345324280558198070, 5, 1606760991356362398, 5, 1552999065006906662, 5, 989821216107797974, 5, 0, 1705280970163342582, 13, 1614347957384429006, 1595893505116360182, 0, 1561741925186240438, 13, 1660069558499057662, 1686827136168091646, 953932472650784766, 1016727617712271358, 1079360808364269566, 1124167960329101310, 692943279172255742, 13, 926247037220257790, 998014179925901310, 188611142200803326, 278401462387724286, 395051490366406654, 466862604955574270, 13, 13, 13, 13, 13, 1642213635441172478, 13, 13, 13, 1615183070095507454, 13, 17, 13, 1151488659607101438, 13, 466430733763956734, 592260180339630014, 654870435464970134, 629334608622541950, 736822650606144710, 952715130268253366, 9, 7680427633196486, 7275425270353438, 61143674112868006, 150819473107738262, 13, 1893966382941372182, 13, 1219182593271193598, 13, 1263551138825772862, 1132594523902730222, 13, 13, 1281732461482516038, 13, 359211084445507550, 13, 754838281576783550, 619422060326092590, 8960438545260054, 432341884713778790, 0, 107107691519811446, 5, 754839251543137734, 421661174912785918, 17, 5, 340657825699077486, 70477307172625862, 5, 0, 7539921645141878, 7170099376197534, 16011126672220158, 33655719983693822, 7109840858324702, 6854436392312534, 7487540157152622, 7223339665132942, 7144870846553638, 6863069511540270, 7180286828297638, 6968905760226710, 808776104125931318, 592321486518575102, 7777193254174622, 7460186122633086, 367564361675316966, 7056102974054390, 7100546851282646, 909723808331405250, 8229423465204370, 791997737125026314, 0, 7966240854170434, 9, 9, 7619413067975686, 7328841459977278, 7259142939458806, 6950961906933014, 503431988846648686, 13, 9, 7882720785276486, 7548138630774342, 295621056901684806, 133227235523370662, 7417051146169258, 440115172250491858, 7276563084041334, 2543887284068833826, 13, 2075170829083089818, 1678611216446422390, 827273562321591942, 17, 1327888997167426330, 5, 908747047547722966, 5, 259943743010946470, 0, 13, 0, 13, 13, 13, 897651051079118702, 13, 9, 115000644155911814, 393644047712136822, 13, 6888173227822670, 0, 132927347553275902, 222437081921703934, 1, 21, 6581242498862734, 6193699312119670, 21, 1, 168886253038370742, 104608377885626366, 7336328100539354, 87953079019556006, 6792374241676454, 6290438812364142, 13, 628384647756254950, 808976975897341166, 115247510285585854, 1086058011852652094] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix303 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 0, 0, 5, 5, 0, 1685808263205051870, 9, 1015115412813127310, 870577694663139158, 565045927354572326, 9, 5, 5, 754134809076440902, 1344767088375372706, 0, 574044433335459510, 231392372309868542, 5, 501292051371925454, 259012593530707646, 6538095181004646, 168395277902815142, 195962130237759094, 6511586827468542, 5, 9, 6969447160045142, 6740456675835446, 5, 6494441166774014, 5, 664018999188660206, 5, 249899137313546174, 5, 6863387556388710, 1051294344213962126, 1309089877530254042, 223378848174243182, 1088273050241080194, 7162592015670710, 700435785710574958, 1605921639202037134, 1191573585504771366, 1106347888134331662, 808987742825356526, 0, 834218365552054046, 5886600434282446, 383322107169255422, 464801364804534270, 9, 6590339088682414, 5912498937007750, 6177386723450718, 618947363360841526, 709520196339842598, 105994583066402470, 1306049217125322398] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix88 = some suffix364 := by
  have h12 : allH [] run_root_7 suffix364 = some suffix364 := rfl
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

theorem ok_root_8 : run_root T3_8 suffix364 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 7004321917902158, 7109883649387606, 0, 6572901018578278, 21, 5441958482001646, 2191690245865478442, 0, 5, 6934211307118134, 5, 5, 7136478337842486, 511460643430210854, 592727454947220662, 0, 6370805928906278, 5649174114512686, 6054507641905022, 149258990710730750, 6731411257371902, 6282432581905790, 6582152704343590, 6907221850701230, 0, 1930191127881718434, 311965477435957246, 1432151822635953422] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix395 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 2552019563655348222, 1, 0, 13, 1, 1239182649139978238, 0, 2498099994557423414, 1, 0, 2705300315019771902, 2759291017415892846, 2858167288909041406, 2569946993430371830, 0, 5913485274475958, 986321159513014270, 2599514685437382654, 6881391799402038, 5012238530514758, 1918540676227394482] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix417 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1, 0, 866716762187227134, 3011360646630481614, 3353572044213305254, 2930076822865452230] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1556360819264131070] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_4.v).add T2_11.v) T1_4 T2_11 L3 L4 L5 suffix0 = some suffix424 := by
  have h12 : allH [] run_root suffix424 = some suffix424 := rfl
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


end MUB6Joint.Seed0Native.Slab04_11
