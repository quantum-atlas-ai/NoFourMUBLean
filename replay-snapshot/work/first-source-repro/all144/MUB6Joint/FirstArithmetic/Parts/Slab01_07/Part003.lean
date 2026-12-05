import MUB6Joint.FirstArithmetic.Parts.Slab01_07.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.l T3_1.r T4_0.r T5_4.l suffix2598 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.l T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_1_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.l T3_1.r T4_0.r T5_4.r suffix2598 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.l T3_1.r T4_0.r T5_4.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_1_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.l T4_0.l T5_4.l suffix2599 = some suffix2608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.l T4_0.l T5_4.l ([0, 3535332384131427670, 3269620289903716858, 4066897225383665662, 3589375494821174130, 3832570406056109930, 0, 4156828789908621162, 4436051589438974218] ++ tail) = some tail from by
      intro tail
      rfl) suffix2608
  | decide +kernel

theorem ok_root_1_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.l T4_0.l T5_4.r suffix2608 = some suffix2637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.l T4_0.l T5_4.r ([0, 17, 17, 17, 3909131210514416978, 2747203233019068798, 17, 17, 3598383474969416510, 17, 0, 3823563010411439078, 3490297239516823566, 17, 17, 3787534119774504266, 3472353012953571926, 4003706755616400626, 3589376328926838934, 4030727751758423770, 3742497908359193550, 4174843849684762990, 1, 4427045180300050982, 1, 4012713937306608078, 3108432186654351366, 3823562271530763578, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2637
  | decide +kernel

theorem ok_root_1_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.l T4_0.r T5_4.l suffix2637 = some suffix2852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.l T4_0.r T5_4.l ([0, 3607961087122722814, 0, 17, 17, 4138830808003338238, 3351018533961071178, 17, 17, 4012712772182535710, 419, 3806329584856199166, 419, 17, 17, 4319141190066573310, 3994697934824610958, 17, 17, 3941411781544213558, 3423595269093062722, 17, 17, 4382007971172093118, 439, 4337780693950299838, 439, 17, 17, 4607450790677921486, 4391014710090980154, 2974356275161009742, 0, 9, 2631880771341646330, 9, 9, 1, 3252712771027991322, 5, 2974461360126197318, 1856166951332360190, 1, 2182444295250360922, 1, 3482378162736725214, 1, 2767375010824592274, 9, 9, 9, 9, 9, 9, 9, 2830408470551615850, 9, 9, 3807054978208030174, 3545723570090932970, 9, 9, 3544338517808388970, 3369630031708945386, 3545838032203935742, 0, 4103030634896670718, 419, 3518692885511565310, 419, 4318956722679533358, 3931647816327187458, 4040507326084558838, 4255941236578045630, 3770459111146594302, 4512611790706470542, 3289466676068896766, 419, 4229306719560290302, 4165834473488002542, 3788793930474672118, 3887384939416383254, 4607354567684165366, 439, 4158159776446181374, 419, 4598179899241270870, 4201863819437542122, 4328790478358540054, 4607345238161423622, 4328773291281588222, 435, 3735366795760414718, 419, 4517528247777619806, 4490093629164539094, 4023042683397033790, 4238736078651231718, 3110043994514911230, 0, 2983767231691280382, 419, 1, 2101651888783342514, 1, 3554685913142894254, 1, 2794633647833677078, 2830891118464167934, 419, 1, 1984962476368694742, 1, 3316452530386980606, 1, 2794932173972733702, 3164017027315518934, 419, 9, 2344820069360876074, 3825341695125405454, 3924104261637438790, 9, 2920805141151636314, 3209386794321932286, 419, 2588295249905003910, 2291101994266467242, 3600495965861457710, 3627324049487490542, 1, 2975138083763518742, 4030726071106182502, 3361215847593458854, 4085835365450681582, 0, 17, 17, 9, 3450990812379215570, 17, 4607381569104882370, 4354987154791118474, 4077095785609001778, 3770737289039181650, 17, 4607785333918530734, 4391437205688547634, 9, 4571432692540765274, 9, 3690033290154079706, 4193754115915904898, 9, 3100598257483020514, 4165835248543529362, 3563799678841518482, 4609012723515010806, 0, 4607741852871904310, 439, 4482603787125468582, 435, 4517115801566366082, 4608110437549895118, 4607759014862281362, 4608128469116866070, 435, 4410994364921114534, 435, 4607424876718852866, 4275332223032561206, 4608128004565740606, 4607760230736237970, 4167686597320661594, 4122483994971305578, 4608102336990918762, 455, 4564301710136921286, 435, 4608422999659567586, 3326428312215637086, 0, 9, 435, 9, 9, 9, 3825333491436780194, 9, 9, 3335523094443453822, 435, 9, 2507187021608589826, 3843787102310092358, 3978736761222642814, 9, 3074226441025936178, 9, 9, 9, 9, 9, 9, 9, 3182375036094077090, 9, 9, 9, 3978895494439672370, 9, 9, 4607661871816227450, 3843505627309480586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2852
  | decide +kernel

theorem ok_root_1_0_4_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.l suffix2853 = some suffix2882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.l ([0, 17, 17, 2729962260616181330, 17, 17, 17, 439, 17, 439, 2225770673068831566, 17, 17, 3535331507532765338, 17, 17, 17, 2901433332128544066, 2541343609404257078, 17, 17, 439, 3071462584948256814, 439, 2514313267254391430, 17, 17, 3715748317162895114, 3126155651147887658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2882
  | decide +kernel

theorem ok_root_1_0_4_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.r suffix2882 = some suffix2883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.r ([2486583490351460958] ++ tail) = some tail from by
      intro tail
      rfl) suffix2883
  | decide +kernel

theorem ok_root_1_0_4_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.l suffix2883 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.l ([0, 2280653275734734618, 5, 5, 5, 5, 5, 451, 1866498358764369138, 1876173527556552722, 5, 2910593414930102498, 5, 5, 5, 2496958033486149170, 5, 5, 5, 5, 5, 2470085857567045226, 2154843083957597226, 2146424749624915738, 5, 3054928676954044330, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_1_0_4_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.r suffix2912 = some suffix2913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.r ([2091396625086805090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2913
  | decide +kernel

theorem ok_root_1_0_4_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.l suffix2913 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_1_0_4_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.r suffix2914 = some suffix2915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2915
  | decide +kernel

theorem ok_root_1_0_4_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.l suffix2915 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.l ([2946433070577743882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_1_0_4_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.r suffix2916 = some suffix2917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2917
  | decide +kernel

theorem ok_root_1_0_4_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.l suffix2917 = some suffix2950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.l ([0, 439, 439, 419, 439, 3571360443306174698, 17, 451, 451, 427, 427, 419, 427, 3706468054702180954, 3278626777490163402, 451, 451, 439, 439, 419, 439, 3832569272965154714, 3481289094937515058, 439, 439, 439, 439, 419, 439, 4021720062709737714, 3580368029607249162, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix2950
  | decide +kernel

theorem ok_root_1_0_4_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.r suffix2950 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.r ([0, 2135136363726647302, 1559489171691606022, 1478828990079348742, 17, 2504483333845545502, 5, 1973208976231563590, 1667487723288199174, 1131761668803883014, 1172716251805659142, 2837274684249760542, 2378145583730864134, 2431950614331068694, 1919438016267112454, 2423859105714376710, 1, 2019190391483248646, 1830285532248805382, 17, 17, 2730023989001843038, 2343044626849411078, 2315799146527367174, 2001044177268047878, 443, 1632259146243149830, 3143519570379149550, 2567771662035562502, 1748283212456521834, 2226038963502182406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_1_0_4_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.l suffix2981 = some suffix3014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.l ([0, 419, 443, 1669341972784920874, 1389978591520880210, 451, 451, 2425251114770233874, 5, 419, 423, 1381573022149335842, 872574653040686922, 423, 451, 2362551829083978854, 1912043351369054266, 419, 439, 2029594870271563730, 1750275383455905122, 451, 451, 2632513643505252554, 5, 419, 443, 1867834453304891682, 1426455903132972514, 451, 443, 2650844138538261082, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix3014
  | decide +kernel

theorem ok_root_1_0_4_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.r suffix3014 = some suffix3042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.r ([0, 1326277913980433054, 5, 5, 5, 5, 637535214981083638, 21, 21, 451, 5, 5, 5, 1722691386437792246, 5, 5, 5, 5, 5, 5, 443, 1200494097639256070, 1201074084658541430, 21, 443, 1875417744128602350, 1903028095045071994, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3042
  | decide +kernel

theorem ok_root_1_0_4_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.l suffix3042 = some suffix3043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.l ([3499302174565374026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3043
  | decide +kernel

theorem ok_root_1_0_4_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.r suffix3043 = some suffix3044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.r ([3044571236890833830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3044
  | decide +kernel

theorem ok_root_1_0_4_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.l suffix3044 = some suffix3077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.l ([0, 3797022769217010586, 3171296096680933338, 3064110737170365186, 5, 17, 17, 5, 5, 3599348076691823686, 3387301031808334106, 3118338126833785966, 2694947741531896114, 3761248965152037890, 3850766804057872922, 13, 5, 3842384564269873658, 3279628954201224906, 3181354084250679762, 5, 4193172316361685770, 17, 3671656547408149226, 5, 3887648821218925370, 3500225600109410186, 3361646915673389922, 2866225470830016514, 3950444129748777818, 4094022790678575354, 3599845055293651834, 3415057119764805914] ++ tail) = some tail from by
      intro tail
      rfl) suffix3077
  | decide +kernel

theorem ok_root_1_0_4_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.r suffix3077 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.r ([0, 5, 5, 5, 5, 2739091592643081594, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2919486429320967282, 5, 5, 5, 3481824448930117098, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_1_0_4_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.l suffix3103 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.l ([0, 17, 17, 3027802402372711538, 5, 17, 17, 3922642329617273342, 3180146946635378694, 3153929494343971874, 2721733867856720382, 17, 17, 3707189898789254602, 3225542757502153590, 9, 3797209982613582222, 3243619416109133830, 3226242183543649134, 2875049708936491430, 17, 17, 3680511477329949914, 3279845471949943526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

theorem ok_root_1_0_4_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.r suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.l T5_4.r.r ([2928485949081907382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_1_0_4_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.l suffix3128 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.l ([2577254083031201522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_1_0_4_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.r suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.l T4_0.r.r T5_4.r.r ([2542011657081582326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_1_0_4_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.l suffix3130 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.l ([3652689332730328450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_1_0_4_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.r suffix3131 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.l T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_1_0_4_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.l suffix3132 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.l ([3171995836338927202] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_1_0_4_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.r suffix3133 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.l T3_1.l.r T4_0.r.r T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_0_4_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.l suffix3134 = some suffix3167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.l ([0, 439, 3207247649551380486, 439, 439, 4138814090240923114, 3787533946606596670, 4148348684511213090, 3405598610086163190, 439, 439, 435, 439, 4391015248986343186, 3940656059616559822, 455, 439, 4373380343839846430, 3252745294210224134, 3433504368781947662, 2929180865487433934, 4508109293634581470, 4075861148115660838, 3995727940519195858, 3432958925891170902, 447, 447, 447, 439, 4607390426644612346, 4346006474082324486, 4608120075805734202, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix3167
  | decide +kernel

theorem ok_root_1_0_4_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.r suffix3167 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.l T5_4.r.r ([0, 2622355979541745670, 2334662104205570054, 1, 3234005107103920134, 2901455443647787238, 2532433236730966022, 2568391949277880326, 1, 2208728440758554630, 1, 3279049788291796998, 1, 2955467767353856006, 2451473962496528390, 1, 1, 1, 1, 3018795315722449038, 1, 1, 1, 2470086606371459078, 1, 1, 1, 3063892799024640006, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_1_0_4_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.l suffix3196 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.l ([0, 439, 2317254102452532030, 2299775740851107522, 2047504171283772570, 3307411524737300250, 2866103352083608706, 2803712165138134946, 5, 435, 439, 2210002609307785122, 1858713532133012682, 455, 439, 2840022028994418850, 2470613150819415514, 2875814366765118642, 2551502821266551478, 9, 9, 3361630822430930426, 2992353743825007566, 9, 5, 447, 439, 2462125109502744194, 2191900748285998086, 455, 4176457560854884946, 2984146240796555090, 2659790826451760378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_1_0_4_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.r suffix3229 = some suffix3260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.l T4_0.r.r T5_4.r.r ([0, 2047020859457007998, 5, 5, 5, 5, 5, 5, 1813097647624417446, 1650880298104967174, 1615361226836013774, 5, 439, 2154764048913133686, 2164289701391889350, 5, 2299275146298388782, 5, 5, 5, 5, 5, 5, 2173403106744725606, 1, 1957590766427566670, 5, 2686258786645045662, 1, 2389496096700232486, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3260
  | decide +kernel

theorem ok_root_1_0_4_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.l suffix3260 = some suffix3261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.l ([4067160416042611938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3261
  | decide +kernel

theorem ok_root_1_0_4_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.r suffix3261 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.l T5_4.r.r ([3342503874907861374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_1_0_4_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.l suffix3262 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.l ([0, 3842683931891595402, 3360927006974801362, 3271558224234412218, 5, 4310424373518399986, 3806206698004150058, 3707861498073184738, 5, 4202988755633486298, 3563579743301269042, 3442852789925968338, 3001465594177386226, 4157662488897755786, 4094348555089606578, 3807081006607702714, 3482787250616399898, 3815913280333936466, 3406156654582953218, 9, 5, 3806444372736603722, 9, 5, 4167237421865367586, 3590856663776621850, 3483508623856892026, 3109648905357227530, 4382904042615748994, 4058619108483135122, 3933296256801044914, 3527972986499888938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_1_0_4_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.r suffix3294 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_7.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_7.r.r T3_1.l.r T4_0.r.r T5_4.r.r ([0, 5, 5, 5, 5, 5, 5, 3054814457663320982, 5, 5, 5, 3545130106278114562, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3154096071072805606, 5, 5, 5, 3581396560816108594, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_1_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.l T4_0.r T5_4.r suffix2852 = some suffix3323 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.r T2_7.r T3_1.l T4_0.r T5_4.r suffix2853 = some suffix3323
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3103)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2917)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2913)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2883)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2882)
            · exact ok_root_1_0_4_b27_b0
            · exact ok_root_1_0_4_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2912)
            · exact ok_root_1_0_4_b27_b2
            · exact ok_root_1_0_4_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2915)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2914)
            · exact ok_root_1_0_4_b27_b4
            · exact ok_root_1_0_4_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2916)
            · exact ok_root_1_0_4_b27_b6
            · exact ok_root_1_0_4_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3042)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2950)
            · exact ok_root_1_0_4_b27_b8
            · exact ok_root_1_0_4_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3014)
            · exact ok_root_1_0_4_b27_b10
            · exact ok_root_1_0_4_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3044)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3043)
            · exact ok_root_1_0_4_b27_b12
            · exact ok_root_1_0_4_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3077)
            · exact ok_root_1_0_4_b27_b14
            · exact ok_root_1_0_4_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3134)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3130)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3127)
            · exact ok_root_1_0_4_b27_b16
            · exact ok_root_1_0_4_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3129)
            · exact ok_root_1_0_4_b27_b18
            · exact ok_root_1_0_4_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3132)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3131)
            · exact ok_root_1_0_4_b27_b20
            · exact ok_root_1_0_4_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3133)
            · exact ok_root_1_0_4_b27_b22
            · exact ok_root_1_0_4_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3260)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3196)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3167)
            · exact ok_root_1_0_4_b27_b24
            · exact ok_root_1_0_4_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3229)
            · exact ok_root_1_0_4_b27_b26
            · exact ok_root_1_0_4_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3262)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3261)
            · exact ok_root_1_0_4_b27_b28
            · exact ok_root_1_0_4_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3294)
            · exact ok_root_1_0_4_b27_b30
            · exact ok_root_1_0_4_b27_b31

theorem ok_root_1_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.r T4_0.l T5_4.l suffix3323 = some suffix3323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3323
  | decide +kernel

theorem ok_root_1_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.r T4_0.l T5_4.r suffix3323 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.r T4_0.l T5_4.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_1_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.r T4_0.r T5_4.l suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_7.r T3_1.r T4_0.r T5_4.l ([3351482971578997474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_1_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.r T4_0.r T5_4.r suffix3325 = some suffix3338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_7.r T3_1.r T4_0.r T5_4.r ([0, 17, 5, 17, 17, 3369532717677934906, 3027374208440071786, 3369683135494092658, 5, 17, 17, 3482558363764520842, 3162847406668641530] ++ tail) = some tail from by
      intro tail
      rfl) suffix3338
  | decide +kernel

theorem ok_root_1_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_1.v).add T4_0.v).add T5_4.v) T1_1 T2_7 T3_1 T4_0 T5_4 suffix2286 = some suffix3338 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_7 T3_1 T4_0 T5_4 suffix2287 = some suffix3338
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2583)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2302)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2300)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2288)
            · exact ok_root_1_0_4_b0
            · exact ok_root_1_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2297)
            · exact ok_root_1_0_4_b2
            · exact ok_root_1_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2300)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2300)
            · exact ok_root_1_0_4_b4
            · exact ok_root_1_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2301)
            · exact ok_root_1_0_4_b6
            · exact ok_root_1_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2580)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2310)
            · exact ok_root_1_0_4_b8
            · exact ok_root_1_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2453)
            · exact ok_root_1_0_4_b10
            · exact ok_root_1_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2580)
            · exact ok_root_1_0_4_b12
            · exact ok_root_1_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2582)
            · exact ok_root_1_0_4_b14
            · exact ok_root_1_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2599)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2585)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2584)
            · exact ok_root_1_0_4_b16
            · exact ok_root_1_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2592)
            · exact ok_root_1_0_4_b18
            · exact ok_root_1_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
            · exact ok_root_1_0_4_b20
            · exact ok_root_1_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2598)
            · exact ok_root_1_0_4_b22
            · exact ok_root_1_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3323)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2637)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2608)
            · exact ok_root_1_0_4_b24
            · exact ok_root_1_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2852)
            · exact ok_root_1_0_4_b26
            · exact ok_root_1_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3324)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3323)
            · exact ok_root_1_0_4_b28
            · exact ok_root_1_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3325)
            · exact ok_root_1_0_4_b30
            · exact ok_root_1_0_4_b31

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix3338 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([0, 1936554904754463986, 671825866363237490, 2558050295271577274, 2676284053509246982, 0, 1874986728141918214, 1452307811663868206, 2576760375441617126, 5, 1, 2119051576470351878, 2856533359243145222, 5, 2865583731291190022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix3353 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix3353 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix3353 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix3353 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix3353 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix3353 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix2280 = some suffix3353 := by
  have h12 : allH [] run_root_1_0 suffix3353 = some suffix3353 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

theorem ok_root_1_1 : run_root_1 T4_1 suffix3353 = some suffix3423 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 1, 9, 0, 1631826971052081022, 1199349663719750554, 0, 1722769089614167454, 1444090458785947646, 1, 0, 1317322364899293858, 5, 700847584301808782, 21, 2064628314126940994, 5, 2784526397450206606, 2496054498460433090, 9, 2460999373350237866, 5, 0, 9, 9, 9, 1, 2254791610601946118, 2947817066800864382, 9, 9, 9, 9, 3191258140859341362, 0, 2047090265193183290, 5, 5, 5, 1759351989231155498, 1461903823856465370, 2542291589791742194, 5, 2263578774782081346, 9, 5, 5, 5, 2425990390076143322, 2110518918392050722, 2866788437636151098, 5, 9, 5, 1903590502771456114, 3190685992142911962, 0, 3010111316640659762, 5, 5, 3154525760622950346, 5, 5, 5, 2785873066423482042, 0, 0, 5, 5, 2740204143430857590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3423
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix3423 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([1489251322592906154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix3424 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix3424 = some suffix3426 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 3026426228780958590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3426
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2280 = some suffix3426 := by
  have h12 : allH [] run_root_1 suffix3426 = some suffix3426 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix3426 = some suffix3434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3089474196266957418, 3179547051959990330, 0, 3234816103666415538, 0, 5, 4609091675597959454, 4609012408074830854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3434
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix3434 = some suffix3445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3607916583466301322, 3670439625328564194, 3869496007888729298, 3995542222207449026, 4246899720409782362, 4608539088154751646, 4266740676449465294, 4608046403187136026, 4608379096994911922, 4607873725482513690, 4607547961607366706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3445
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix3445 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 3933008137417650990, 3672705348604186630, 3582607241636737526, 3681431037385766298, 4356425675263710322, 0, 4006147883319521286, 4186415218826997822, 4610184042626662782, 0, 4087837894153740294, 3473817205969655698, 3825634495628789322, 4266345041241969850, 3916647936417243870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3461 = some suffix3472 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3583679721976594438, 0, 0, 3416677503818629126, 4115016122274275334, 0, 3790388578054864902, 0, 9, 2938601754753681210, 3290084706978948658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3472
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3472 = some suffix3480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 9, 2976025492724466882, 9, 3409215481881584246, 0, 2894304733372532330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3480
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3480 = some suffix3485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 3584512452010250246, 3030860800480797254, 2597670192848897242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3485
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3485 = some suffix3496 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1, 3790204511539815214, 4006632355009265670, 3407548017927520262, 3424831259567730694, 3601981430968238086, 4238905170718618102, 4382545615573889030, 4607511113057457274, 4608584047040456618, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3496
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3496 = some suffix3511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1, 3451924305962485074, 4141124170685001734, 3880196266855092230, 4248310626385221010, 3380174386201773354, 4203804965882696614, 4608564858176787294, 0, 21, 0, 3607389359469226458, 0, 0, 3772048484329331066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3511
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3511 = some suffix3525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1, 2974155657238710394, 3618266800921243678, 3371227533045985286, 2335718566012448774, 3019464255086925506, 3635551011394811266, 0, 0, 0, 5, 5, 3127823533569218634, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3525
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3525 = some suffix3552 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2637934253165255894, 0, 2181487872413015102, 1965341444235336958, 1033413383682146294, 5, 2757957789480524554, 2757975381591030626, 2722359468972055058, 0, 13, 1533488152541404114, 2533428204287301970, 1150884423099428438, 4611604654839690962, 3989923471509922866, 0, 0, 3172674996396890306, 0, 0, 5, 2505588475718277978, 3000940917776456050, 3118025651790027146, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3552
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_7.v) T1_1 T2_7 L3 L4 L5 suffix0 = some suffix3552 := by
  have h12 : allH [] run_root suffix3552 = some suffix3552 := rfl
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


end MUB6Joint.Seed0Native.Slab01_07
