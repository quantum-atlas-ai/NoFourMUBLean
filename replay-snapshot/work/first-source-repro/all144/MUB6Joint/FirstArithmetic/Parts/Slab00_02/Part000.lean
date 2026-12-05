import MUB6Joint.FirstArithmetic.Parts.Slab00_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_2.v).add v.v) T1_0 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2965499846763323390, 2615037052023131758, 2642039900555189654, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 1, 1, 2388255753440481278, 3636094648165085182, 2758570504705593342] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix11 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1, 2946946255649459726, 2541684333788581886, 2326812900367612950, 2551711407094451462, 3872839119952418762] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix17 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1025026832992304214, 1956453404062268902, 0, 0, 3317165015139292046, 2561107621590661050, 3299512488830578694, 4061309092145070362, 0, 0, 1977078099166885850, 1923035625176225082, 0, 2398584207976950450, 2912974157344245066, 0, 9, 13, 3334928714487306570, 5, 3961799875901931638, 4608523364218488010, 3509997098026145242, 4517303714997868498, 0, 4437057179459353426, 4607876387701278538, 4409032030303156490, 0, 5, 0, 2064983705830562762, 0, 5, 5, 5, 0, 5, 1444783020585261594] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix56 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([6502273366326026, 897152461796538834, 1793547136432864318, 2641275531223005226, 3681624201186603014, 3146075063429674346, 3037803911469524754, 0, 0, 2298731363791759922, 2739398031951301402, 3474961879177912742, 3626817568983582346, 0, 13, 4364295899361043286, 13, 3832571725020665490, 13, 0, 3607840695157786834, 9, 13, 13, 4327967554168178194, 3796542506944153578, 3796542309249960090, 13, 3508311993362229250, 3260614459971553482, 0, 3472283710749477362, 3197564030811810146, 3071630865370397634, 0, 0, 1821094717971618810, 2360871364233919434, 13, 0, 13, 13, 3490298016421116002, 5, 13, 0, 3206791631043115658, 3526326975642335978, 13, 3107492184720558506, 13, 2801247462143654578, 3562355266618734842, 3598383891696589138, 5, 5, 3305650087859030098, 3341678764501543106, 3134513345228298546, 3215578009529481578, 13, 13, 5, 2379074364705348434, 2891372531745348562, 0, 13, 13, 2729189816289483642, 3288093918662695578, 13, 5, 0, 2405476352084085602, 3125506574648293986, 2927348483453475594, 2945362434993687074, 2891319230975961602, 2765218630488423138, 2702168270224341618, 3152528524465355386, 2963614843543935778, 2046036827684478158, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix140 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2275430514308265218, 0, 0, 0, 13, 2675146423159393010, 2603088906606987890, 13, 13, 2135005289462889106, 2396152494276558078] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix151 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([6574443138745690, 6618577921106986, 301748506029845458, 2368901769352411930] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix155 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([13, 13, 1052069477965012998, 6898777535866530] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix159 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([9, 9, 52967370643833630, 21, 494061155953647622, 8064088524259430] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix165 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([4204674460215676934, 4285017059363054526, 3424406982727903274, 2596272416244844538, 1209849827159451594, 17158209661470522, 4177519807885623302, 3415953936516629922, 2504533564372531706, 0, 1050143641587710754, 6299016122780322, 637470951720233146, 1442444914829154730, 393907419403511930, 9, 0, 21, 21, 9, 4607953521520571126, 4075762419920344970, 2675143675036793410, 0, 1188955249310481194, 5736422559709786, 1315460212596808226, 132153566716967026, 5345065173956794, 1149615535134463330, 0, 21, 421158948241875774, 4607206754537330474, 3634411008731240770, 986296614135560254] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_2.v).add T3_10.v).add v.v) T1_0 T2_2 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix201 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix201 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([2712477600905959802, 0, 1757626519556029330, 438590936300842262, 13, 1087478580875389578, 13, 1668267088489916522, 0, 7003179860216894, 7284058340084346, 809161401692662934, 1070195349242251074, 332225972429395842, 1795573226266286554, 7725326944615114, 4058830897347032138, 3824185088321517354] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_2.v).add T3_10.v).add T4_7.v).add v.v) T1_0 T2_2 T3_10 T4_7 v

theorem ok_root_10_7_0 : run_root_10_7 T5_0 suffix219 = some suffix220 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_0 ([2972380520198568618] ++ tail) = some tail from by
      intro tail
      rfl) suffix220
  | decide +kernel

theorem ok_root_10_7_1 : run_root_10_7 T5_1 suffix220 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_1 ([0, 1747612167860444302, 248626465534451158, 17, 418840262668197230, 1158656565392641942, 1252207927984214014, 1351138085016865754, 2000552618530020074, 0, 1289159799526177538, 6263479412685674, 1130944697607387978, 5894528476666650, 13, 753939529197112910, 1784344651742149862, 203884648172158950, 9, 9, 1792437590695909754, 698723322870307034, 13, 1361353802168888502, 2242990534592674818, 1148880017689689414, 231838632107710730, 5, 393643509988456610, 13, 13, 1051221084469787634, 2090857707886696322, 1172678001980528218, 2054288200154740586, 1023523004639868370, 1830317432375191994, 2450921377142069714, 1649566516896053722, 2098681883934948194, 0, 1639437815286504958, 59211483321212926, 598984810404141362, 17, 1206970094076656854, 1423143498360929282, 5, 1991510234169785226, 861648099603381310, 5, 5, 1162849325017986690, 2450147320948300394, 1531818046849546786, 2413934449847622258, 1594614080226720322, 13, 0, 13, 1397769634566344702, 13, 1901473426751917926, 13, 2244411102956579846, 2423591916021332898, 0, 1, 1, 2585070626090982886, 1828694913654157310, 1873502932606865086, 1, 1, 1604952731656986230, 1352175154007867390, 2702920645711559618, 2171698199854824718, 2765214602181237902, 2071660362502962806, 2541437571618663974, 2567759879736450974, 2351147294469503514, 0, 9, 9, 9, 9, 2846604826164828314, 2333537877460473698, 9, 17, 0, 17, 1801604197687227398, 17, 2296841075244554146, 2260812926077687882, 17, 0, 2540131482343616054, 2721216519947774650, 0, 2467978015316290766, 3062522521085926154, 2792236175051668370, 2639114749126884090, 2982143822792224086, 3026423629743042038, 3107489025174014210] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_10_7_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.l T4_7.l T5_2.l suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.l T4_7.l T5_2.l ([6678033429793846] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_10_7_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.l T4_7.l T5_2.r suffix332 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.l T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_10_7_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.l T4_7.r T5_2.l suffix332 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.l T4_7.r T5_2.l ([6273747957222378] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_10_7_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.l T4_7.r T5_2.r suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.l T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_10_7_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.r T4_7.l T5_2.l suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.r T4_7.l T5_2.l ([213904673677266942] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_10_7_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.r T4_7.l T5_2.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.r T4_7.l T5_2.r ([7311884408356454] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_10_7_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.r T4_7.r T5_2.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.l T3_10.r T4_7.r T5_2.l ([276392762303623166] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_10_7_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.r T4_7.r T5_2.r suffix336 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.l T3_10.r T4_7.r T5_2.r ([7092342486982262] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_10_7_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.l T4_7.l T5_2.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.l T4_7.l T5_2.l ([267209771115465698] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_10_7_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.l T4_7.l T5_2.r suffix338 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.l T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_10_7_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.l T4_7.r T5_2.l suffix338 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_10_7_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.l T4_7.r T5_2.r suffix338 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.l T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_10_7_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.r T4_7.l T5_2.l suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.r T4_7.l T5_2.l ([1163540248358141950] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_10_7_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.r T4_7.l T5_2.r suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_10_7_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.r T4_7.r T5_2.l suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.l T2_2.r T3_10.r T4_7.r T5_2.l ([1378486765249912830] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_10_7_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.r T4_7.r T5_2.r suffix340 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_2.r.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.l T2_2.r T3_10.r T4_7.r T5_2.r ([988393808855047742] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_10_7_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.l T4_7.l T5_2.l suffix341 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.l T4_7.l T5_2.l ([0, 7038097608895990, 6774618197355902, 9, 21, 276866987900562718, 7285419264695366, 6123656809835806, 21, 7441983432428694, 7152295987874818, 151153509896381930, 6660501861176602, 538550012282702394, 7698406216034842, 0, 21, 21, 1096503371544022742, 21, 393598781988560686, 21, 9, 9, 9, 21, 9, 9, 1739124642895317770, 60466624059730562, 754776110708815290, 21, 1533827523680647946, 21, 1159914508236356154, 21, 9, 21, 1316767939214438974, 21, 2199542232966342938, 178631804417509626, 1928939227274016682, 7196728209127002, 7408521274435922] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_10_7_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.l T4_7.l T5_2.r suffix386 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.l T4_7.l T5_2.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_10_7_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.l T4_7.r T5_2.l suffix387 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.l T4_7.r T5_2.l ([0, 21, 21, 5600769858907358, 21, 5073407593934070, 6853730875227074, 21, 6221083304539490, 0, 21, 5964359465434670, 21, 276110788190534758, 572579686677214022, 21, 707784672326710322, 1315135641917602434, 6203955141183770, 1148423870059575786, 6028316245796994, 21, 5, 1173223786950949154, 21, 1159563939600660666, 21, 1334729955828822718, 21, 1316654224850809702, 21, 1757697678042461906, 6937299077171250, 1658592685918779082, 159792362426463506, 0, 21, 21, 21, 32499204374919762, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_10_7_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.l T4_7.r T5_2.r suffix428 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.l T4_7.r T5_2.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_10_7_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.r T4_7.l T5_2.l suffix429 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.r T4_7.l T5_2.l ([0, 736691111759179774, 628350024519798782, 21, 1, 1, 1105651892979933182, 304698426921132030, 988101360762548222, 124246956209291262, 1, 1236618102092161022, 565738519342321662, 7768541643927262, 13, 1497842708169551182, 8194367806619558, 0, 13, 1227786115710324734, 1911505593045176318, 898953175847366654, 13, 13, 1803991772323639294, 2676571949652774758, 1695518277285363710, 2559069341041168310, 1361997028599275518, 13, 2326057271392026622, 2874783289545420798, 2208805488744513534, 1097783373648048126, 13, 593459508683534334, 1822401393271345150, 13, 1732082665006616342, 2631799835487382574, 476233678618553078, 13, 13, 2317251754776211454, 0, 21, 21, 1142438350503575550, 21, 890061228662070982, 196524864864001886, 21, 1687030686759837694, 1470778937276858366, 953279152306265814, 21, 1025823691483992062, 125464493387063294, 21, 8489165429418446, 21, 1669437963534573566, 1390223750041673726, 422623813537153022, 2011006774325866430, 1273094833959526398] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_10_7_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.r T4_7.l T5_2.r suffix495 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.r T4_7.l T5_2.r ([0, 21, 7932249136413902, 593522933394055118] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_10_7_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.r T4_7.r T5_2.l suffix499 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.l T3_10.r T4_7.r T5_2.l ([0, 501976959461421054, 21, 393591896043556862, 1, 1, 1, 879505264114151422, 6775520071958494, 806915961346297854, 6388826592702326, 1, 1150777356395896830, 1, 1051399423546867710, 403301670251769854, 7540280850992742, 276867225597739006, 21, 1, 836211021530632190, 1, 727975517338071038, 0, 1686105923881783294, 529543940401926142, 1442674341281943550, 151074772043001854, 1, 1632758396779745278, 1, 1, 2369416899556675582, 6338796012559702, 2116775850524995582, 483074559954522110, 2793472351551483902, 2055489754737209342, 2676128269989761022, 1884142085810294782, 1839711657705987526, 7983061169143774, 1524248663054876230, 7645085633789486, 13, 1606176006113259518, 2271890095796588534, 1380899507925471230, 2505373590337141798, 99, 2306753411615038598, 99, 2883939841473818182, 99, 2820599175419965126, 99, 0, 21, 899217796893777918, 21, 646954876811898878, 7180518341385726, 21, 6969635087101118, 1227479236060069886, 502981079938899814, 952619187380699134, 7594294793895902, 21, 21, 701617535062814718, 21, 350345843315888126, 21, 99, 21, 99, 21, 99, 8345793442791294, 99, 8090964167036398, 0, 1217257200132816894, 21, 21, 1, 1, 1, 1, 1900524461492330270, 104398803568193534, 1747402516182875774, 5117653361364870, 2540774230889574398, 1694771248025538558, 1, 1514416405571760126, 1434027815371537726, 7355321160711486, 5, 21, 2100577654115917822, 1151084272978653182, 1, 934753470134829054, 2072417289755425814, 99, 1910270656159677386, 501449880078646106, 2712121357947232182, 99, 2531687393547231230, 1406646114713731070, 0, 21, 21, 21, 21, 691243557860806654, 21, 465870311285862398, 21, 17018215689826302, 21, 99, 21, 99, 7866852539174118, 7109838218293166, 21, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 13, 2578302443588128766, 1, 2470066681949179902, 13, 1, 1, 0, 1, 1, 1, 1, 1, 1920945205168095230, 1344916114240536574, 1, 1151208751106400254, 1, 1, 1, 1, 1588399767809314814, 980832319676858366, 1, 737673347236851710, 1, 1, 1948309412071333886, 1255266024476360702, 1777093650138009598, 1007568285220978686, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2334791773301264382, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 943955413282881534, 1, 754698873184501758, 1, 1, 1, 1, 494479199002144766, 1, 21, 1, 1, 1, 1587828348247666686, 737308593108324350, 1398536666659811326, 494017713607675902, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_10_7_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.r T4_7.r T5_2.r suffix724 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.l.v).add T3_10.r.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.l T3_10.r T4_7.r T5_2.r ([0, 21, 565837848981389310, 448524622322147326, 7690639618821214, 21, 404205017919520766, 277853925737848830] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_7_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.l T4_7.l T5_2.l suffix732 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.l T4_7.l T5_2.l ([0, 9, 9, 9, 9, 9, 9, 214240540750201302, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 214328978420843366, 21, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_10_7_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.l T4_7.l T5_2.r suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.l T4_7.l T5_2.r ([304841084856042514] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_10_7_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.l T4_7.r T5_2.l suffix777 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.l T4_7.r T5_2.l ([0, 1004529349441137186, 5993399057779202, 1197964505274599978, 798146773481402806, 21, 0, 9, 9, 1567259881549312638, 419705088927477950, 9, 9, 2215777411518965594, 977781289554134498, 9, 9, 9, 9, 1883329290594791430, 1105161789759582214, 1775199141983416526, 978920434235445254, 2567303532813800498, 546670193417107074, 2341895252073247750, 716836136193880182, 9, 9, 9, 9, 9, 9, 2855288472865952654, 2036162059941290310, 0, 21, 132499517740295650, 21, 6214181650670938, 9, 9, 9, 9, 21, 21, 6970250522567126, 21, 6768085917606310, 21, 9, 1172821916947038214, 9, 9, 1050776350298095622, 394157325849354422, 0, 17, 580972314648053210, 17, 1694134485739631118, 762545535067320326, 2143869204414067954, 861039404595016302, 17, 897068261236012030, 17, 1783433050218500222, 17, 5835150427375114, 2279285409650000822, 1532713492516143710, 2215777900952630530, 1243458882629247518] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_10_7_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.l T4_7.r T5_2.r suffix851 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.l.v).add T4_7.r.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.l T4_7.r T5_2.r ([0, 21, 21, 682563074625077726] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_10_7_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.r T4_7.l T5_2.l suffix855 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.l.v) T1_0.r T2_2.r T3_10.r T4_7.l T5_2.l ([0, 1712455425721179758, 1015493739101035934, 2307365660311134206, 5, 2136975744219425626, 1282137429653887890, 0, 9, 9, 9, 9, 9, 3463949835870027774, 2748507309088104446, 9, 9, 9, 9, 9, 3270470956667259594, 1479639847199819986, 13, 13, 3000989452514115494, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 2001658473560940086, 1524743749962308838, 9, 9, 9, 9, 9, 863348138541325026, 768792956933363750, 142975105478171090, 2182285479242636990, 1606195124604247334, 1975023225351970606, 1309019379538599182, 9, 9, 9, 9, 9, 9, 9, 1911912477747059450, 2604989344646278798, 1912280650874887790, 9, 9, 2578356471578237738] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_10_7_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.r T4_7.l T5_2.r suffix920 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_2.r.v).add T3_10.r.v).add T4_7.l.v).add T5_2.r.v) T1_0.r T2_2.r T3_10.r T4_7.l T5_2.r ([0, 817907633573862494, 539273683491887810, 1534296014817598574, 1615159082870642642, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_10_7_2_b30_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l ([1522222725632159630] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_10_7_2_b30_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r ([375226686595145622] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_10_7_2_b30_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l suffix929 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l ([1693360051732901262] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_10_7_2_b30_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r suffix930 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r ([176237557129682942] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_10_7_2_b30_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l suffix931 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l ([2252755524519903230] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_10_7_2_b30_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r suffix932 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r ([1614146921713115086] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_10_7_2_b30_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l suffix933 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l ([2207104205189427198] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_10_7_2_b30_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r ([1505533116969082878] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_10_7_2_b30_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_10_7_2_b30_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.r suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_10_7_2_b30_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.l suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_10_7_2_b30_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.r suffix936 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.r ([1621303725380090802] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_10_7_2_b30_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.l suffix937 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_10_7_2_b30_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.r suffix937 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_10_7_2_b30_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.l suffix937 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_10_7_2_b30_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.r suffix937 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.l T2_2.r.r T3_10.r.r T4_7.r.r T5_2.l.r ([2198177399655374558] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_10_7_2_b30_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l suffix938 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.l ([0, 3017416938488564846, 1181259793312721514, 2774222991958109090, 1675433623674047566, 3441027354834718718, 2640073652695433214, 3287632589058846606, 2486573269454266366, 9, 9, 17, 2504113744864684274, 9, 9, 3413734005925211238, 3035432200318950718, 3278906409926486618, 99, 3062452573416126938, 99, 3396650910353460558, 99, 3405209508780584358, 99, 3562352493560285194, 103, 3305647713804658610, 99, 3994758848485968966, 3490743388604341334, 3724481761697139586, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_10_7_2_b30_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r suffix971 = some suffix1004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.l T5_2.l.r ([0, 708774774683212794, 277344591844219570, 104888375584406450, 6988159997401594, 1776250008606088902, 1245459275308866830, 1397569725818478574, 844542529406770550, 9, 9, 1622183214683215946, 645734288406403050, 9, 9, 2198555280030047422, 1542011099564481362, 99, 7700282612627498, 99, 7480508763490098, 99, 103, 99, 99, 103, 754488813165999522, 99, 385000593397978146, 103, 103, 99, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix1004
  | decide +kernel

theorem ok_root_10_7_2_b30_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l suffix1004 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.l ([0, 2585072142247209802, 1504209185588382658, 1387115800932305802, 3044438655518092958, 2288054520687931390, 17, 2089676535091695550, 2341878776609900762, 17, 2810252484811132022, 17, 2774222729391815082, 99, 2549043138496354770, 1215978671056025850, 3359689830294162966, 99, 3071459977801530758, 99, 3080468032723380170, 99, 2269821078982272698, 3463273386692946698, 99, 17, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_10_7_2_b30_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r suffix1031 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.l T4_7.r.r T5_2.l.r ([0, 5585063245998858, 21, 5435580688968426, 21, 1104506231332495358, 213871984054902374, 842998677517615102, 6486704735665710, 1324497399310272538, 510432879709919106, 1040339906135091290, 429200960298043298, 1945685575961025910, 1172390917185739690, 1765418599713660158, 608927036710329486, 99, 7278275606767322, 6064199963850602, 21, 99, 99, 99, 111, 99, 366783884238021638, 716080947638633430, 312547174244189282, 99, 107, 111, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_10_7_2_b30_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l suffix1064 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.l ([0, 3378645591353593854, 2883712080002269182, 3333345858209312766, 2802409946708033534, 1, 1, 3414393532604063742, 3751503402326159182, 3368997059658391550, 3333548666782261246, 13, 3091096903519105022, 3459736489038884614, 3018784377226522622, 13, 13, 1, 13, 3779263442574630910, 3931893170993540694, 3769816584605777918, 13, 3572370821308375038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_10_7_2_b30_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r suffix1088 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.l T5_2.l.r ([0, 2298746205791903742, 1794827528251121254, 2172460878535106558, 1578558195213803246, 1, 5, 1, 2028891322802249686, 2676608942087347750, 5, 2631225629072170694, 2046475203017448734, 5, 5, 2892631906887671806, 5, 2407148731918393342, 1687145456607436598, 99, 107, 2686389358990802942, 2173393057750294526, 2605183956908023806, 2047213266387902462, 2937905088775069390, 2199992984978595062, 107, 107, 3118224690338963454, 5, 3072960124386877438, 2452035924880531182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_10_7_2_b30_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l suffix1121 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.l ([0, 1, 2703097825793806334, 17, 1, 1, 1, 17, 3251604612470013902, 17, 1, 17, 3481867458948845486, 2892424317446615038, 3413988172120985598, 2739047109463445502, 1, 1, 1, 1, 3823560729670159902, 3598381066334064526, 17, 3296640354767130254, 3886962727387320254, 3527053504534466558, 17, 3450228608299667454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_10_7_2_b30_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r suffix1149 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.l T3_10.r.r T4_7.r.r T5_2.l.r ([0, 2028134781636124670, 1281171361011605470, 1874801485448888318, 1060319280555679742, 1, 1, 1, 1, 2549642046772092902, 1866085167861341606, 2396185622470868990, 1613523258160717478, 2820341362313125886, 2271496579573620446, 2721033626568900606, 2145114495377219534, 99, 107, 111, 111, 2514953793415704574, 1902983917880246270, 1, 1749738582589628414, 107, 107, 111, 107, 3000656407088963582, 2343738582126043086, 2892319516166897662, 2190387710924210174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_10_7_2_b30_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l suffix1182 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.l ([2801482368313976834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_10_7_2_b30_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.r suffix1183 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.l.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.l T5_2.l.r ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2855922289970198602, 2064024144147707826, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_10_7_2_b30_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.l suffix1202 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.l ([2630108611160311922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_10_7_2_b30_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.r suffix1203 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_7.r.r.v).add T5_2.l.r.v) T1_0.r.r T2_2.r.r T3_10.r.l T4_7.r.r T5_2.l.r ([0, 9, 9, 2585179044962638370, 1856370678681311642, 17, 1612692900326595010, 2198204162336670590, 1307288418838168150, 1999606240285795158, 1140431052227764854, 2756368375433201642, 1838479502876243714, 2558051833576228850, 1531725018676631218, 9, 9, 9, 9, 17, 2315227718910719330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_10_7_2_b30_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.l suffix1224 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_7.r.l.v).add T5_2.l.l.v) T1_0.r.r T2_2.r.r T3_10.r.r T4_7.r.l T5_2.l.l ([3440869377959873926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_02
