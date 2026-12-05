import MUB6Joint.FirstArithmetic.Parts.Slab04_02.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_3_0 : run_root_3 T4_0 suffix58 = some suffix514 := by
  have h12 : allH [] run_root_3_0 suffix514 = some suffix514 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

theorem ok_root_3_1 : run_root_3 T4_1 suffix514 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([2370133661190195530, 1077565384241592722] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix516 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([4610500577709278618, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_3.v).add T4_11.v).add v.v) T1_4 T2_2 T3_3 T4_11 v

theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix518 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_3 ([4609206401223420754] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix519 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_4 ([0, 4341123054676852502, 4043436424141229422, 21, 4610261683825696022, 9, 4025272903486795366, 21, 4609628734105939110, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_3_11_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_11.l T5_5.l suffix531 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_11.l T5_5.l ([3981151692790963966] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_3_11_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_11.l T5_5.r suffix532 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_11.l T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_3_11_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_11.r T5_5.l suffix533 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.l T4_11.r T5_5.l ([0, 13, 3701770410069597638, 13, 13, 13, 13, 4359163832875327358, 3765005479336550070, 13, 3548392309165579798, 13, 3899673079962602330, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_3_11_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_11.r T5_5.r suffix547 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.l T4_11.r T5_5.r ([0, 13, 2850775211031411862, 2607579964165962998, 3400186938220792250, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_3_11_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_11.l T5_5.l suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_11.l T5_5.l ([3935078836428872626] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_3_11_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_11.l T5_5.r suffix554 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_11.l T5_5.r ([3511802396906887530] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_3_11_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_11.r T5_5.l suffix555 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.l T3_3.r T4_11.r T5_5.l ([0, 5, 3863152415356230894, 4439516826069638694, 3827177042797927638, 4610235149396049510, 4160301806242504182, 21, 5, 4123346005410192406, 21, 4611110094456249138, 13, 4060927456118647370, 21, 21, 4609760204476430794] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_3_11_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_11.r T5_5.r suffix572 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.l T3_3.r T4_11.r T5_5.r ([0, 3174340107394095954, 3165323343826000910, 1877778138931403170, 5, 4170329129235077306, 3529858942510639202, 4313504213771491202, 4610252537575364346] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_3_11_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_11.l T5_5.l suffix581 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_11.l T5_5.l ([0, 3066631671828676006, 3683070838716554614, 3494412269935615398, 9, 3201194895587970206] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_3_11_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_11.l T5_5.r suffix587 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_11.l T5_5.r ([0, 2895812009629367414, 2427191460422175902, 2796478108650953774, 1850977798367025530] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_3_11_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_11.r T5_5.l suffix592 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.l T4_11.r T5_5.l ([0, 3453641661518974470, 3075937272526327462, 13, 3926291061412847182, 3638729068071321318, 4313450090905833374, 3575334741535063862, 2868165407789264238, 2859342028840136414, 3574584165298179406, 3291284016465071486, 3961637869165588134, 3529876987425812374, 4475905132841053446, 4034877825245137874, 13, 13, 3935561593703336922, 3628669851937278746] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_3_11_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_11.r T5_5.r suffix612 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.l T4_11.r T5_5.r ([0, 2211264097797983462, 1841968198750670118, 612486119826508498, 0, 2679638433283025826, 3075955925979503702, 2994890737751350430, 1941048838207576562, 2895811648609516566, 2778717659084287030, 1841969319728515562, 3202039217438129398, 2220272401068415602, 3139005985487027574, 1950056123084896874, 17, 17, 3120990810302319250, 17, 2931839393848969834, 3301135305902476034, 3256098781582985994, 2220271353562998914, 1463667381012126202, 0, 13, 1535724103306701146, 13, 13, 2877796550749904142, 1598774854638684626, 2643362298438290766, 1044831444055632298, 2598573098757803118, 1499695331847940546, 13, 963766341140220298, 783, 783, 1019, 697314680364994042, 13, 17, 13, 1941047640449714162, 13, 13, 13, 1850975398551455762, 13, 13, 3138846217780161258, 1932040406650857506, 13, 1580424826523871130, 666529543415540258, 2148214041654750566, 1062847039237925586, 1679838894949838318, 234184107190610690, 0, 2994627103457127478, 2220272074324347530, 2949740185498455238, 1959062969813232242, 3201546790848109726, 2355380501139274506, 3219587208269585750, 783, 3066262656828918778, 2445452132507388722, 3048274303001308262, 2184243010782874418, 3246151898823138374, 2625535034425752514, 3282101256127139038, 783, 3202055860471327482, 3129997768452410090, 2229278273360144570, 3418017918570720058, 2562545371252615458, 3503743992625367978, 2364386549884971226, 9, 17, 3291846085951146794, 2445451055050410282, 3426567944326843154, 2823754200693246362, 3521169430859721578, 2643609734856092002, 0, 1053839806374217778, 1418632071664769162, 972775494218057778, 63048705352599002, 1184444263926778018, 17, 1580761786688092418, 783, 63048851163416058, 1382602287307671154, 17, 17, 1535724708670957218, 17, 0, 2832760235844316558, 1562745743458781794, 2498948042584214774, 927737449338595922, 783, 783, 783, 783, 3021287318378851646, 1778918525006449490, 2858972129362644510, 1035823650846804890, 783, 783, 783, 783, 2931566285561375370, 1950054547127257186, 13, 13, 3381873471454735234, 783, 2939671885965208162, 783, 3219682312042572578, 2175234450758715610, 13, 1877398518435493954, 3701312505421990934, 783, 3245643981352864506, 783, 0, 522414715840784322, 21, 21, 21, 252199262427350970, 8442302542276034, 8292090444457786, 21, 585465161836521530, 21, 8625800348403626, 21, 783, 8345657062426082, 783, 21, 1026817139742967346, 432341388331537762, 873695074744378802, 8925340540339102, 27017611329049714, 21, 1134903504761759322, 21, 450355657807713650, 21, 783, 8890190419084150, 8897539301987434, 8168722198954958, 3310141505348815258, 2840913752170285322, 1661559988979983898, 3337163385905965458, 2031120246833866066, 2156793218459121410, 1238344769209545906] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_3_11_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_11.l T5_5.l suffix791 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_11.l T5_5.l ([0, 21, 3899349577983073510, 21, 21, 3736930020665891950, 21, 4611172615397604042, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_3_11_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.r T4_11.l T5_5.r suffix802 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.r T4_11.l T5_5.r ([0, 3264518270832614154, 5, 3444847411111926618, 2373378437491464098, 3709632085695142218, 4224373504893917122, 4395475560865494746, 4610584763970409634] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_3_11_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_11.r T5_5.l suffix811 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_4.l T2_2.r T3_3.r T4_11.r T5_5.l ([0, 21, 4115425087820144086, 4609760392016371310, 0, 4609875277567803166, 4430338162803351494, 4609417516044697366, 4429757075732021246, 4609304107390656174, 4213312984920890934, 4608828861030489758, 4608987225265315742, 4609576356283211558, 4447939342299922398, 1, 4402234358196199422, 4609013965052780206, 4555217249157259102, 4608494746825825958, 4608494841473966006, 13, 4610828532834000326, 13, 13, 21, 4609963110211009870, 4609092078227696942, 4609355703575915830, 4609839564949204366, 4610446125941607886, 13, 4312557288236592390, 21, 4609602633446800718, 4608793156993412390, 4608933679947140414, 21, 4159577695954410466, 21, 4609075126732971190, 21, 4033951670886538654, 4609189006345064070, 4609496672065478574, 21, 4609498179866606670, 21, 4608191540056939574, 21, 4610855265087986394, 4609821303667075994, 4213777164331043378, 21, 21, 21, 4609206308213967122, 21, 4610525814815345314, 4609425814149172122, 4591666116155288162, 21, 21, 21, 4608573354387851378] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_3_11_5_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.l suffix877 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.l ([0, 5, 5, 3219455611318049942, 2157090245919644266, 5, 3336523207984290998, 2418185026718931642, 3381488560728186222, 2166053636214364930, 5, 5, 3398645881887530094, 2453286128631945834, 3557840845631961922, 3602876305253063538, 2382401335544633450, 5, 3818293409613880170, 2706476452294957210, 3746992089658145738, 2616588979411810538, 3855077875292642342, 1023, 3854340279309966210, 2895531317070403842, 4106400743106288670, 2796504627300800730] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_3_11_5_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.r suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.r ([1931919164243450058] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_3_11_5_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.l suffix906 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.l ([0, 3255413584552795526, 1751897852004547258, 3327294282280214406, 954759980354099978, 3326482391651851366, 5, 3434023090403679598, 1849345893552102018, 1019, 783, 1019, 783, 1019, 1019, 1019, 1019, 3692947404808305610, 2121191977873803266, 3201043392550849170, 1670725518051108690, 4142384795889966118, 2517430254847399994, 4438948350033059030, 2003772358644913978, 1023, 1023, 1019, 1019, 1023, 1023, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_3_11_5_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.r suffix939 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.r ([0, 441350876843087658, 8503592391812770, 90070346443175754, 8081560198211298, 9, 521589924248426354, 7418413488797402, 945753107363079466, 180140540344607710, 846674654818694202, 9, 747594783880103154, 8758704717456158, 8731195897005006, 8133933273686894, 468372535412331406, 431124990354367470, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_3_11_5_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.l suffix958 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.l ([0, 5, 5, 5, 5, 3943317494000786242, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_3_11_5_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.r suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_3_11_5_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.l suffix967 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.l ([0, 5, 5, 5, 3707393438166031694, 2361253085499628202, 3952130767470992186, 5, 4428623433596673038, 2722410705679554530, 5, 1023, 1023, 1023, 1023, 5, 5, 4607233746108685314, 3171008327253497954] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_3_11_5_b15_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.r suffix986 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.r ([0, 9, 1016691335106663358, 1015617494709445738, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_3_11_5_b15_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.l suffix991 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.l ([0, 3484948601556327710, 2571246012786023250, 1023, 783, 3538345697050893454, 2723528708739570354, 1027, 1027, 3493529250429484214, 2877367839134587934, 1027, 783, 3844379553971584334, 2966538572129114954, 4051061325978148430, 1027, 3683414118272621450, 2805740249245538634, 1023, 1023, 4079318078993882098, 3120649914334321002, 1023, 1023, 3664942486135081802, 3157021131220474338, 1031, 1027, 3997800372810406818, 3539352969566755322, 1027, 1027] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_3_11_5_b15_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.r suffix1024 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.r ([0, 1436647123084040354, 855682702954051650, 8803814107731338, 5, 1300660019645126722, 8496724251587898, 1607784170438891818, 540431240273647154, 783, 8716084921210274, 1949125674522384610, 1027, 62293929667958098, 1751898289656071834, 1337566840957044202, 342271736506131318, 1841971072610858522, 1292531815672149242, 36027842803302910, 1950056793125242570, 17, 1027, 351279064450597678, 2085165756961715746, 1027, 8918601827443046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_3_11_5_b15_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.l suffix1051 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.l ([0, 783, 783, 783, 783, 1019, 783, 1019, 783, 783, 783, 783, 783, 1027, 783, 1019, 783, 1023, 783, 1019, 783, 1023, 1023, 1019, 1019, 1023, 783, 1023, 783, 1023, 1023, 1023, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_3_11_5_b15_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.r suffix1084 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.r ([0, 783, 8143759570675090, 783, 7584941661496722, 783, 7770583048717642, 783, 7163296416957786, 783, 7959213323699626, 783, 7347567375533490, 783, 7480552438506842, 783, 6820424882865522, 783, 8582877262553894, 783, 7922912898687870, 1023, 8170174190174854, 1019, 7470532893385470, 783, 8459834964108014, 783, 7725078098486118, 1027, 7924072530706998, 783, 7154011008885462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_3_11_5_b15_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.l suffix1117 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.l ([0, 5, 5, 3627459182355029086, 5, 5, 3780748871039196278, 3055977452602923698, 3960329966444354854, 3028463411328457482, 3914845576050515046, 5, 21, 3173721580211542290, 4312278617670294506, 1027, 5, 21, 5, 21, 3493248691152623978, 4609067763745668174, 1027, 21, 3483555646240987418, 21, 3599972118122469674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_3_11_5_b15_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.r suffix1144 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.r ([0, 5, 5, 1939014952903776402, 5, 5, 1759833814030357826, 5, 2381339460823422538, 1027, 566371632907178478, 2425016873906165242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_3_11_5_b15_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.l suffix1156 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.l ([0, 3797883519288483118, 2694924249096788698, 4102786971871501990, 2495486344101370770, 5, 5, 3850585599199419574, 2891381130747976434, 4256569314376687190, 2991537679578962858, 3868599683723853158, 2738196929904704418, 4166084172244327742, 3180192056765061898, 3688455875041491982, 2936355287747680930, 1023, 1023, 1023, 1019, 4535844989292256226, 3351843002074011858, 4192858599733345098, 3188556592660977802, 1027, 1027, 1035, 1019, 4607471664757136354, 3832835865357326666, 3967678601009302226, 3161534796854929578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_3_11_5_b15_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.r suffix1189 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.l T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.r ([0, 1308308721620752378, 5, 681340967441561474, 9, 5, 1541977095734032474, 421134943122085250, 1068091983103064066, 105214260523910474, 5, 1774796484509390898, 1027, 124688441107751414, 1019, 349120174749541150, 1866209881359521034, 1595162226804659450, 9, 1027, 169320100570423718, 1019, 411783700353704726, 2126908486033388922, 907127879036322518, 1765542875062568194, 852512430857315198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_3_11_5_b15_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.l suffix1216 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.l ([0, 3593868994354981202, 3629897164577491242, 2580559019204298402, 4152315764575369650, 4404516618118936994, 2904818634848187962, 3755998580588128658, 3837062669758204266, 2652616595861194402, 4449553373863500282, 3093970385453758154, 4611453562311727570, 3021912242104960522, 13, 4134141735709861674, 3575484275625330554, 17, 21, 4296130584542856994, 3157019427977896950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_3_11_5_b15_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.r suffix1237 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.l T5_5.r.r ([2688645947945345798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_3_11_5_b15_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.l suffix1238 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.l ([0, 13, 2409421538100110834, 13, 13, 4205733137094011170, 2787724207731459362, 3619328402418329714, 2453577797267137738, 3476070832497903826, 2445450214709257682, 13, 2174337027601704394, 1023, 1023, 1023, 1023, 13, 13, 13, 3655977323592869626, 2868436727815898062, 13, 13, 13, 2607060823317472514, 13, 13, 3763887792630163186, 2922321593561162646, 13, 2615263180799153162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_3_11_5_b15_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.r suffix1270 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.l T4_11.r.r T5_5.r.r ([0, 13, 1008222183797342598, 1256500678476981046, 684410812264436150, 1161925606567420214, 917816068564410726, 332217021719404814, 17, 13, 1697738801116258310, 1444877137654312966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_3_11_5_b15_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.l suffix1282 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.l ([0, 4547665271380253090, 3399925121853429202, 21, 4610359578809686434, 3665576098780943698, 21, 5, 21, 21, 3846070677972304342, 21, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_11_5_b15_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.r suffix1295 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.l T5_5.r.r ([3462518404362555398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_11_5_b15_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.l suffix1296 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.l ([0, 4610130163941259610, 3647648623191135166, 4609249859693971690, 3101291894690718582, 5, 4608296819469539602, 9, 1023, 1023, 1023, 1023, 21, 3888562194983425226, 4607760455271819530, 3581019473702863914, 4610480985679201922, 3611636220039094502, 3988157379259991658, 3047441619942539830, 21, 21, 3618370532239483166, 4610076562809644674, 3764424355764011030, 4131903131353736778, 3101097787420357046, 21, 4231406112875077638, 4608278415620015682, 3644794176067272894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_3_11_5_b15_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.r suffix1327 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.l T3_3.r.r T4_11.r.r T5_5.r.r ([0, 9, 1390897795469516806, 1353729475009036774, 9, 1912177336334864558, 9, 1931144078790393862, 1696292420052856838, 1, 1992739244793667670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_3_11_5_b15_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.l suffix1338 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.l ([0, 3935984321564133842, 2958861898094257986, 4233379316137503202, 2832760537670969010, 4313882675574053354, 3355179240735512274, 1023, 1023, 3872432828651809226, 3265106689448904578, 4151664092972599778, 3202055637880178394, 4205295104783772122, 3837064494682429178, 1031, 1027, 3755531503432837018, 3003896662338438386, 21, 4584176242355480370, 3427235302222406542, 4016617136149088202, 3310132537441740002, 21, 1, 4610731982004250490, 3954156286310499086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_3_11_5_b15_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.r suffix1366 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.l T5_5.r.r ([0, 1733882792214930458, 1, 1760905025927406230, 1, 1923033967681127414, 1, 1, 1027, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_3_11_5_b15_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.l suffix1379 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.l ([0, 3683034104919861530, 1023, 3263500050955528322, 1023, 1023, 1023, 1023, 1023, 4025065783614318978, 1023, 3519923754462324946, 1023, 1023, 1023, 1023, 1023, 3399148999195477850, 2724031268167574786, 13, 13, 3961830671729157890, 3102245676137759606, 3528851789467059930, 2723112077252408310, 3601665846640789378, 2931047317202138386, 13, 2651221608495420722, 4276818762527516450, 3417216174775276390, 3771764694167246586, 2957000190537004014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_3_11_5_b15_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.r suffix1412 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.l.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.l T4_11.r.r T5_5.r.r ([0, 1256500609673880270, 198155380942848134, 702196512296923526, 8396991767097526, 1023, 323711551702302726, 1023, 322976803309158646, 1391608478034915902, 243112220894015494, 900029440283554166, 26235468424769614, 1027, 503574156150480902, 1023, 376764980859637934, 1733855077530423678, 1588974629760348742, 665930719074922502, 1805561395122663430, 1, 1525651745676152838, 845525639895568390, 1940853534404137326, 1, 1741912299011822134, 809861223448121350, 2048456767745372166, 1, 1732487535017234438, 971397782490828806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_3_11_5_b15_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.l suffix1444 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.l ([0, 21, 3845650315458123362, 4609911149671733674, 4250859589588751586, 21, 21, 3970058420827985378, 21, 4494001827368408674, 21, 1027, 21, 21, 21, 4608945465797440946, 21, 21, 4467567331649396838, 21, 1, 21, 1, 21, 4610882405562098038, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_3_11_5_b15_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.r suffix1471 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.l.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.l T5_5.r.r ([0, 1931867075879055366, 2399024273764126806, 1, 1027, 1, 2722667866104418470, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_3_11_5_b15_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.l suffix1482 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.l.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.l ([0, 1023, 1023, 1023, 1023, 21, 4590108333570003958, 4607285655051430170, 1035, 1031, 1027, 1035, 1023, 21, 1035, 4373001888969107738, 1035, 4609637032835409578, 1039, 4392663308838053442, 1023, 21, 4419880221140672518, 4607856430603978346, 3914249416217624630, 4609232712986224370, 1039, 4608370086748812922, 1023, 21, 1039, 4607522419352659626, 1035] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_3_11_5_b15_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.r suffix1515 = some suffix1547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_3.r.r.v).add T4_11.r.r.v).add T5_5.r.r.v) T1_4.l.r T2_2.r.r T3_3.r.r T4_11.r.r T5_5.r.r ([0, 1027, 611260986692788230, 1023, 655610518461522246, 2010685082738577454, 943841938289319974, 1820794240597181014, 9, 1027, 782054827850178566, 1023, 736349959391764758, 1027, 1096577443480518662, 1027, 1087006800427164030, 2038918311490224134, 1, 1768007073761832966, 1034114527185113094, 2290311543602167814, 2046395532488482838, 1245230174369972230, 1039, 1, 1023, 1159960298706341894, 1039, 1, 1039, 1362033570862702598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1547
  | decide +kernel

theorem ok_root_3_11_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_4.l T2_2.r T3_3.r T4_11.r T5_5.r suffix876 = some suffix1547 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.l T2_2.r T3_3.r T4_11.r T5_5.r suffix877 = some suffix1547
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1216)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix958)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix905)
            · exact ok_root_3_11_5_b15_b0
            · exact ok_root_3_11_5_b15_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix939)
            · exact ok_root_3_11_5_b15_b2
            · exact ok_root_3_11_5_b15_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix967)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix966)
            · exact ok_root_3_11_5_b15_b4
            · exact ok_root_3_11_5_b15_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix986)
            · exact ok_root_3_11_5_b15_b6
            · exact ok_root_3_11_5_b15_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1117)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1024)
            · exact ok_root_3_11_5_b15_b8
            · exact ok_root_3_11_5_b15_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1084)
            · exact ok_root_3_11_5_b15_b10
            · exact ok_root_3_11_5_b15_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1156)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1144)
            · exact ok_root_3_11_5_b15_b12
            · exact ok_root_3_11_5_b15_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1189)
            · exact ok_root_3_11_5_b15_b14
            · exact ok_root_3_11_5_b15_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1338)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1282)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1238)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1237)
            · exact ok_root_3_11_5_b15_b16
            · exact ok_root_3_11_5_b15_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
            · exact ok_root_3_11_5_b15_b18
            · exact ok_root_3_11_5_b15_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1296)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1295)
            · exact ok_root_3_11_5_b15_b20
            · exact ok_root_3_11_5_b15_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1327)
            · exact ok_root_3_11_5_b15_b22
            · exact ok_root_3_11_5_b15_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1366)
            · exact ok_root_3_11_5_b15_b24
            · exact ok_root_3_11_5_b15_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1412)
            · exact ok_root_3_11_5_b15_b26
            · exact ok_root_3_11_5_b15_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1482)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1471)
            · exact ok_root_3_11_5_b15_b28
            · exact ok_root_3_11_5_b15_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1515)
            · exact ok_root_3_11_5_b15_b30
            · exact ok_root_3_11_5_b15_b31

theorem ok_root_3_11_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_11.l T5_5.l suffix1547 = some suffix1547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1547
  | decide +kernel

theorem ok_root_3_11_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_11.l T5_5.r suffix1547 = some suffix1547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1547
  | decide +kernel

theorem ok_root_3_11_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_11.r T5_5.l suffix1547 = some suffix1548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.l T4_11.r T5_5.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1548
  | decide +kernel

theorem ok_root_3_11_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_11.r T5_5.r suffix1548 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_4.r T2_2.l T3_3.l T4_11.r T5_5.r ([3299871896348362386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_3_11_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.r T4_11.l T5_5.l suffix1549 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_4.r T2_2.l T3_3.r T4_11.l T5_5.l ([4610499170369144330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_02
