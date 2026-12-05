import MUB6Joint.FirstArithmetic.Parts.Slab09_11.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_3_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_9.l T2_11.r T3_6.r T4_3.r T5_2.l suffix3570 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_9.l T2_11.r T3_6.r T4_3.r T5_2.l ([3589376346122024450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_6_3_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_9.l T2_11.r T3_6.r T4_3.r T5_2.r suffix3571 = some suffix3572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_9.l T2_11.r T3_6.r T4_3.r T5_2.r ([4603399316487279282] ++ tail) = some tail from by
      intro tail
      rfl) suffix3572
  | decide +kernel

theorem ok_root_6_3_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_9.r T2_11.l T3_6.l T4_3.l T5_2.l suffix3572 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_9.r T2_11.l T3_6.l T4_3.l T5_2.l ([0, 3959046708624104470, 4310309886810987718, 3994715046235077266, 4229060865166408274, 3806504863633914706, 4112828802712812482, 0, 3914520886156253874, 4013644058289314466, 3986376170155792666, 4130535338537425106, 3878685603267504770, 3968801576170965618, 3950567275571198186, 4085728040824641698, 4031280225092176866, 4157407402820144106, 4130025165527685738, 4310177946572929610, 3986472927312366498, 4103601701903756202, 4085288236517157410, 4256451410527209978, 3689714738338601810, 3788873094785039202, 3671594786704955882, 3806808328390752714, 13, 3753002627582888738, 3653765106308078002, 3779971448781044106, 3779500857996749966, 3896656020774964414, 3761292945483184994, 3923492900552678258, 3743669973179657278, 3851826732821285990, 3743524837720677130, 3887727986525403914, 0, 21, 4301733696819042418, 21, 4238929592816334914, 21, 4292550575853956074, 4526377116772874762, 4607626790967720322, 21, 4463652177607338410, 21, 9, 3969061059934599562, 9, 3852178576206981914, 3924218577975490890, 4104529688477153514, 4031851970274634982, 9, 4130764036175731562, 4392122347653995338, 3978015483116530822, 21, 4086005117100301050, 4320359423096789698, 3841575264462085534, 4129805820540849782, 0, 17, 17, 17, 4201863054623337854, 17, 17, 17, 1, 4129805262321020846, 17, 3760510582528368110, 3931954742333025942, 4076096318486556422, 3832567816191647150, 4012711826787802654, 17, 1, 1, 17, 17, 0, 17, 4345978251138092454, 4093777161732492170, 4282928406001896306, 17, 17, 17, 9, 3949661826613239406, 4256266691575189382, 9, 4264913431287701158, 4607213425015340838, 17, 4021948059568107518, 4076132138378817534, 3841575779823767326, 4057748690434109366, 3977017127019998702, 4526412300615552886, 0, 4183954011888037214, 4337076399126261134, 4021719207353510802, 4174841646131342226, 4139208286759357702, 4292330674022714678, 4246898879677180866, 4445057306163899322, 17, 17, 17, 17, 4228884567024356990, 4382006997262470854, 3958669061979696254, 4102784335937891486, 3887200221144878622, 4031359389517975166, 3895864372889611606, 4103038751606713790, 3851435307017047478, 3986587276168924694, 3860169827539430606, 4067370594594270494, 1, 4058011749211672574, 3751503306802196102, 3913632979144052494, 1, 4112265930847531006, 3994697343283916566, 4210870185409482686, 0, 4517220384086789558, 4363992873296292738, 4607196100605578058, 4463485051948068182, 4607274956632705922, 4607530300810169058, 4282928123036372590, 4021719860196084838, 4192856740416261206, 4553143817403363078, 4291935614734560422, 4517115690516663446, 4202548951681224422, 4409793699067047742, 4391295515693501998, 4607653161328201254, 4157794430560128622, 4347042371672796854, 4328658537558773102, 4608040112463637886, 4103206246782136318, 4166406320957353982, 4138813054775119790, 4337085976239886334, 4166467627689471998, 4247690896483938302, 4373149502934634494, 4544506439914467326, 3689420068551646582, 3500119608122145902, 9, 3545775471787629702, 3861247347295075726, 2520643648068509182, 4014378530031639670, 1, 3653383256623714302, 3287720633503907838, 3351449189768790014, 3572379255183150990, 3680910372289835006, 0, 1, 3698642772268986302, 3414647715117760198, 3572405643018010542, 1, 3671849873116049206, 3414924792257375766, 3563701909282557646, 1, 1, 1, 3270515647920140286, 1, 1, 3387529584179384318, 3378804160313864190, 1, 1, 1, 2713269804901289982, 1, 1, 2875187727529111510, 2857525472976957438, 1, 1, 1, 1, 1, 1, 2650105456871059454, 0, 3761886826812854270, 9, 3653782920426835966, 9, 3825121793700736990, 3897408240427823102, 3789119384621477822, 3933639424258510846, 3500537861157769214, 3518763563208093694, 3261803426708647934, 3280143585203949566, 3554756867019878398, 3581989768341696510, 3388106346218524670, 3415462500090900478, 9, 9, 3199834375133040638, 9, 2821901656544276478, 9, 1, 9, 2488178691018788862, 9, 1, 3001720680872415230, 2605412847204388862, 2569753837876768766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_6_3_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_9.r T2_11.l T3_6.l T4_3.l T5_2.r suffix3820 = some suffix3840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_9.r T2_11.l T3_6.l T4_3.l T5_2.r ([0, 9, 4608511449905838178, 4327965504610028694, 0, 21, 4608058141927247182, 4608414298201681054, 4553443707782238206, 4607900225545252694, 9, 9, 0, 9, 9, 3636253037683896318, 3483377443062067198, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3840
  | decide +kernel

theorem ok_root_6_3_2_b18_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.l suffix3841 = some suffix3867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.l ([0, 5, 3544962718391858954, 3652969609973200586, 3698164081748866634, 5, 5, 17, 17, 17, 3751503504405731330, 3913633159534475138, 3107850217970463906, 3153053545985471462, 5, 5, 5, 3207953582162704202, 5, 5, 3180259246449097058, 5, 3306245257787603226, 3360482156022331578, 5, 2523372203936838946] ++ tail) = some tail from by
      intro tail
      rfl) suffix3867
  | decide +kernel

theorem ok_root_6_3_2_b18_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.r suffix3867 = some suffix3888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.r ([0, 3572169188493489818, 3734377759695173058, 3752612249248724282, 3090799248648696574, 3118032124200874598, 3841575900017588178, 4102819631075423946, 4157126949577160202, 3189284884837298958, 3216570614206689838, 9, 9, 9, 5, 9, 9, 3405782275218995250, 9, 2523653953455912034, 2523962116981912478] ++ tail) = some tail from by
      intro tail
      rfl) suffix3888
  | decide +kernel

theorem ok_root_6_3_2_b18_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.l suffix3888 = some suffix3889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.l ([2757000918955193474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3889
  | decide +kernel

theorem ok_root_6_3_2_b18_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.r suffix3889 = some suffix3890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.r ([2856370819477533478] ++ tail) = some tail from by
      intro tail
      rfl) suffix3890
  | decide +kernel

theorem ok_root_6_3_2_b18_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.l suffix3890 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.l ([0, 3842164508676060738, 3905373378969597354, 3189574460407542646, 3225774952871359166, 4031376982393419258, 4184604991400441138, 3369735801658143470, 3423950696934797838, 3985690393197705082, 4201863226700183242, 3288029198693692350, 3351246942423216822, 4219930032777910058, 4517150015906109010, 3535709307116974830, 3643954255355703702, 3342929209084344146, 3388158882361636570, 5, 2731012449401566198, 3545634837933061914, 3599880497968182922, 2874951290792703026, 2902192983937905526, 3517966890590795954, 2511, 2676335823959356690, 2685589571256710202, 2511, 2511, 2511, 2511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_6_3_2_b18_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.r suffix3923 = some suffix3956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.r ([0, 3959610268706665730, 3986856372732949594, 3252990262049239550, 3280240755557265734, 4265863478901732450, 4311150386896434062, 3464694414369091870, 1, 4490102458848114122, 4580456192316273866, 3414517497003504022, 3459844056119505014, 4607468556512818530, 4607829539613635698, 3752278432789032974, 3581647817073668102, 3415409375810942538, 9, 2740248561554813774, 2758518269815026334, 3654161385274734050, 3690471897461421354, 2920453896130261662, 2938741222346322382, 2511, 3752977226304321194, 2694896137994761030, 2704255515583574582, 2511, 2511, 2511, 2511] ++ tail) = some tail from by
      intro tail
      rfl) suffix3956
  | decide +kernel

theorem ok_root_6_3_2_b18_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.l suffix3956 = some suffix3978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.l ([0, 5, 5, 2739650505830559838, 1, 1, 2523025111632572598, 2514268849960792070, 2676208925786689542, 2640527840486494214, 2082407311518175238, 1, 5, 5, 5, 5, 5, 1911481536633368838, 2100412363801882958, 2055658160139530246, 5, 1614701762058907654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3978
  | decide +kernel

theorem ok_root_6_3_2_b18_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.r suffix3978 = some suffix4001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.r ([0, 1, 1, 1, 1, 2496580112808038406, 2487854560102010886, 2604807129834868742, 1, 1, 1, 5, 5, 2272279439431651334, 1, 5, 1875769716522307590, 1912088990517522438, 5, 2064999894136582150, 2074279986788241414, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4001
  | decide +kernel

theorem ok_root_6_3_2_b18_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.l suffix4001 = some suffix4016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.l ([0, 17, 17, 17, 17, 17, 17, 3314654469064080130, 3458769794268551938, 2450316159472367346, 2423488444819830314, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4016
  | decide +kernel

theorem ok_root_6_3_2_b18_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.r suffix4016 = some suffix4036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.r ([0, 17, 3742497013719185570, 3940655551715874826, 17, 3377706715213247086, 17, 17, 13, 3368698277774809994, 9, 3679446364485081842, 3976772196373625498, 2396766377647011098, 2379170316980057046, 17, 2558052737109887830, 3431749411701951662, 17, 2089678900378596930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4036
  | decide +kernel

theorem ok_root_6_3_2_b18_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.l suffix4036 = some suffix4037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.l ([2422943379529496098] ++ tail) = some tail from by
      intro tail
      rfl) suffix4037
  | decide +kernel

theorem ok_root_6_3_2_b18_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.r suffix4037 = some suffix4038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.r ([2567059383171118062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4038
  | decide +kernel

theorem ok_root_6_3_2_b18_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.l suffix4038 = some suffix4071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.l ([0, 3670438977777727730, 3823561476693526674, 3197561700093498682, 3314655530885551122, 3904625892339386562, 2511, 3422741467007153290, 3589374910943023894, 17, 17, 17, 17, 3616396027392969226, 3751504179431000530, 17, 3251605454402749898, 2511, 2511, 2630486318374712834, 2511, 2511, 2511, 2511, 2511, 3251604384029256710, 2515, 2467978946851002434, 2515, 2515, 2511, 2515, 2511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4071
  | decide +kernel

theorem ok_root_6_3_2_b18_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.r suffix4071 = some suffix4104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.r ([0, 2515, 4282928934719276834, 3481289052013490798, 3706522256423948294, 2511, 2519, 3841576850869801182, 3743078647493365766, 17, 3832569539260844338, 17, 3269620754469446666, 3931648362094070130, 4165835783193323722, 3395721054879097978, 3607390787196559982, 2511, 2519, 2511, 2519, 2511, 2511, 2511, 2511, 2515, 2515, 2515, 2515, 2511, 2515, 2511, 2515] ++ tail) = some tail from by
      intro tail
      rfl) suffix4104
  | decide +kernel

theorem ok_root_6_3_2_b18_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.l suffix4104 = some suffix4124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.l ([0, 17, 2405633115872194566, 2594563951655858182, 2541013637665206278, 1947308565575307270, 17, 17, 2423155397900476422, 1658514792534503918, 1532713559547441230, 1793657828590743734, 1767085252200288262, 1317033358961168390, 1362359810778198022, 17, 896779068802543622, 1225092399798022150, 1298038862508077062, 1024361664686751750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4124
  | decide +kernel

theorem ok_root_6_3_2_b18_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.r suffix4124 = some suffix4150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.r ([0, 2379064748528726022, 2370444748888600582, 2505394099208613894, 2478724525293649926, 1, 1, 17, 13, 2378735381138358278, 2352210925477683206, 13, 1551212073549705222, 1605660103786434566, 1218447250325475334, 13, 1785548568945520646, 1812948617459130374, 1407651056756731910, 1461923079359660038, 1077780878558531686, 13, 1361788872621146118, 1434392030165090310, 1096753681814650886, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4150
  | decide +kernel

theorem ok_root_6_3_2_b18_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.l suffix4150 = some suffix4151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.l ([2712390913652423010] ++ tail) = some tail from by
      intro tail
      rfl) suffix4151
  | decide +kernel

theorem ok_root_6_3_2_b18_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.r suffix4151 = some suffix4152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.l T5_2.l.r ([2811919289387317434] ++ tail) = some tail from by
      intro tail
      rfl) suffix4152
  | decide +kernel

theorem ok_root_6_3_2_b18_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.l suffix4152 = some suffix4153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4153
  | decide +kernel

theorem ok_root_6_3_2_b18_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.r suffix4153 = some suffix4154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.l T4_3.r.r T5_2.l.r ([1839714572903118002] ++ tail) = some tail from by
      intro tail
      rfl) suffix4154
  | decide +kernel

theorem ok_root_6_3_2_b18_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.l suffix4154 = some suffix4182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.l ([0, 5, 2839414841842595834, 5, 3001350399434160194, 3019620073292691410, 5, 2362385731009115338, 2820793204033452530, 2839106892611975594, 5, 1974883086969599418, 3046034328707398130, 2511, 2190791402705647114, 2511, 5, 5, 2425813708325255434, 5, 5, 2029418115187571474, 5, 5, 2281293539461561170, 2227707997855939386, 5, 1363343540771354354] ++ tail) = some tail from by
      intro tail
      rfl) suffix4182
  | decide +kernel

theorem ok_root_6_3_2_b18_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.r suffix4182 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.l T5_2.l.r ([0, 9, 5, 9, 3037924965836912458, 9, 2344661860944442386, 2335971595555697502, 2848501411463821626, 9, 1912228868110939370, 9, 2511, 3074288383044638778, 2511, 2038989570384589566, 9, 5, 9, 9, 9, 2191943740706765378, 9, 1264744182212073034, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_6_3_2_b18_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.l suffix4207 = some suffix4214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.l ([0, 5, 5, 5, 1371885261205533118, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4214
  | decide +kernel

theorem ok_root_6_3_2_b18_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.r suffix4214 = some suffix4215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.l.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.l T3_6.l.r T4_3.r.r T5_2.l.r ([1741312689105269158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4215
  | decide +kernel

theorem ok_root_6_3_2_b18_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.l suffix4215 = some suffix4216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.l ([2134958605370129750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4216
  | decide +kernel

theorem ok_root_6_3_2_b18_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.r suffix4216 = some suffix4217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.l T5_2.l.r ([2198889733616467070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4217
  | decide +kernel

theorem ok_root_6_3_2_b18_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.l suffix4217 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.l ([591170999693604930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_6_3_2_b18_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.r suffix4218 = some suffix4219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.l T4_3.r.r T5_2.l.r ([555935065402177186] ++ tail) = some tail from by
      intro tail
      rfl) suffix4219
  | decide +kernel

theorem ok_root_6_3_2_b18_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.l suffix4219 = some suffix4252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.l ([0, 2515, 2511, 1712882540521453498, 2511, 2511, 2511, 2511, 2511, 2684291198322049022, 2515, 1004652329510632202, 2515, 2515, 2511, 2515, 2511, 1767470022948552398, 1731969656886410710, 754715674181368178, 368066405146294554, 1974784529579114382, 1903308250354777742, 862933671751973202, 422359980155336922, 1649990002247929854, 1524408714258878462, 6757986067881062, 7409549358140314, 1830309621645651966, 2515, 6951182458641574, 2515] ++ tail) = some tail from by
      intro tail
      rfl) suffix4252
  | decide +kernel

theorem ok_root_6_3_2_b18_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.r suffix4252 = some suffix4285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.l T5_2.l.r ([0, 2511, 2519, 2511, 2519, 2511, 2511, 2511, 2511, 2515, 2515, 2515, 2515, 2511, 2515, 2511, 2515, 1777375707541769286, 9, 665607866601003098, 9, 1912694493357649070, 1930942512317852498, 674905182306605058, 945262223854192482, 1380883465148493782, 1498346929453395398, 8012678293899986, 269591193051064778, 2515, 2519, 2515, 2519] ++ tail) = some tail from by
      intro tail
      rfl) suffix4285
  | decide +kernel

theorem ok_root_6_3_2_b18_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.l suffix4285 = some suffix4304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.l ([0, 5, 556549822446826038, 925457238544347838, 619749665146925294, 493886748342349830, 6143270337737826, 6750724355879870, 6257542589862718, 6935459807810174, 7375427768201342, 5, 5, 8126624633091106, 5, 7629929209251498, 21, 7770632480368178, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4304
  | decide +kernel

theorem ok_root_6_3_2_b18_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.r suffix4304 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_11.l.r.v).add T3_6.l.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.r T2_11.l.r T3_6.l.r T4_3.r.r T5_2.l.r ([0, 223908719413424246, 440464354605297806, 305035068797538310, 422379502135595014, 557253973576945670, 710750486591164422, 593238824951427078, 701558475463811078, 214453143405937550, 548053767105741750, 13, 304709854174986886, 2519, 250868969021014230, 503272858058096966, 8364599719343218, 8760792903193598, 8558079515104166, 8989508602213142, 8382355864695262, 8699315596763502, 8012919747438154, 35386678770460130, 8180062828799410, 89579408039470410, 8127381196260230, 80431471787295566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_6_3_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_9.r T2_11.l T3_6.l T4_3.r T5_2.l suffix3840 = some suffix4332 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_11.l T3_6.l T4_3.r T5_2.l suffix3841 = some suffix4332
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4150)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4001)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3890)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3888)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3867)
            · exact ok_root_6_3_2_b18_b0
            · exact ok_root_6_3_2_b18_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3889)
            · exact ok_root_6_3_2_b18_b2
            · exact ok_root_6_3_2_b18_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3956)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3923)
            · exact ok_root_6_3_2_b18_b4
            · exact ok_root_6_3_2_b18_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3978)
            · exact ok_root_6_3_2_b18_b6
            · exact ok_root_6_3_2_b18_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4038)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4036)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4016)
            · exact ok_root_6_3_2_b18_b8
            · exact ok_root_6_3_2_b18_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4037)
            · exact ok_root_6_3_2_b18_b10
            · exact ok_root_6_3_2_b18_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4104)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4071)
            · exact ok_root_6_3_2_b18_b12
            · exact ok_root_6_3_2_b18_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4124)
            · exact ok_root_6_3_2_b18_b14
            · exact ok_root_6_3_2_b18_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4215)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4154)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4152)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4151)
            · exact ok_root_6_3_2_b18_b16
            · exact ok_root_6_3_2_b18_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4153)
            · exact ok_root_6_3_2_b18_b18
            · exact ok_root_6_3_2_b18_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4207)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4182)
            · exact ok_root_6_3_2_b18_b20
            · exact ok_root_6_3_2_b18_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4214)
            · exact ok_root_6_3_2_b18_b22
            · exact ok_root_6_3_2_b18_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4219)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4217)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4216)
            · exact ok_root_6_3_2_b18_b24
            · exact ok_root_6_3_2_b18_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4218)
            · exact ok_root_6_3_2_b18_b26
            · exact ok_root_6_3_2_b18_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4285)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4252)
            · exact ok_root_6_3_2_b18_b28
            · exact ok_root_6_3_2_b18_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4304)
            · exact ok_root_6_3_2_b18_b30
            · exact ok_root_6_3_2_b18_b31

theorem ok_root_6_3_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_9.r T2_11.l T3_6.l T4_3.r T5_2.r suffix4332 = some suffix4441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_9.r T2_11.l T3_6.l T4_3.r T5_2.r ([0, 3806524597596058946, 3000913278827229494, 0, 21, 1, 4589833144911262662, 3406183756598202374, 21, 3451448339906121734, 9, 2957028548537217286, 9, 2722639675993878846, 4275957646739109018, 2938988234194923526, 9, 2893592045336956934, 3823563574764386258, 2792759531400876334, 0, 4607241081689544162, 3518110235459178502, 4607689605459289426, 3536542285471514630, 3397379469179895814, 4057749760979683442, 3472283325989945814, 4490095231145240514, 3778765672995831814, 3527355793133035526, 4608068032524949490, 9, 2623209675515793414, 9, 2519, 4609277847594272034, 2519, 2759038789613445126, 4607516657569040438, 4607761900205959850, 3360446180640233006, 13, 2519, 4608531262897740042, 2519, 2524509481092096438, 4060043438406124238, 0, 13, 1, 13, 1678043290419712006, 1867273433732931590, 1930535003224768518, 1, 13, 1542874296586682414, 13, 13, 2713889286173843462, 2867220970252301922, 1940276829167759430, 2335128574440655370, 1362879842913773066, 0, 9, 9, 2519, 9, 2519, 9, 3446590025299368434, 9, 2797944827258775494, 9, 2519, 2579299196088814338, 2519, 3735410246489572742, 9, 9, 9, 9, 9, 576311111353739402, 9, 9, 0, 737895443873304838, 873152923577573382, 1062462480332939286, 809829687351885830, 13, 13, 881702769577157366, 1062005084136596182, 13, 13, 9, 9, 9, 260971280510722478, 9, 386904944250119466, 9, 305699413943255918, 13, 1796135803044946978] ++ tail) = some tail from by
      intro tail
      rfl) suffix4441
  | decide +kernel

theorem ok_root_6_3_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_9.r T2_11.l T3_6.r T4_3.l T5_2.l suffix4441 = some suffix4629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_9.r T2_11.l T3_6.r T4_3.l T5_2.l ([0, 13, 0, 13, 13, 3896726390265919730, 4031891553591007402, 13, 13, 13, 4058785608047676290, 4031500127761598986, 4202680893991225826, 13, 13, 13, 4130860794548505090, 13, 13, 3744100981603981698, 13, 13, 3806975454626679862, 3707711545097947874, 3851914693944584922, 13, 13, 3807072211851315938, 0, 4176077110285236298, 21, 4391884854789810586, 4311075148311914946, 13, 3879332115500947778, 4041628827568576738, 13, 3933164204955446350, 4032190620216593098, 4248530527795800714, 13, 3969324943571102418, 4167659248800909986, 3600126531678742706, 3951723961769191490, 3815591228094049550, 4320148317659655766, 0, 4085428974080093390, 4238568953554636030, 4220193915567180690, 4445365100817337242, 13, 4175764849442958566, 4148435388733696906, 4364625763041684378, 4283129961123589766, 4481261956448554742, 4183848760085638390, 4373000021761084694, 4400082814412262790, 4607274880081202614, 3806628009254006134, 3941784376477535686, 3824431301698989182, 4022651257828428998, 13, 13, 3788657591461301342, 3968876343262702758, 3950356169471291198, 4130526542769401822, 3995022730123415246, 4274237110868250526, 3896576856800423678, 4076764822309703582, 3950338577637437054, 4202575341125062462, 0, 21, 4607582751328045922, 21, 4607864140539276170, 21, 4607433209189429006, 4607196092966325550, 4607460250479520910, 4607530267317222718, 21, 4103993127740534302, 21, 4265951190629575942, 4590355499032948006, 4050169834680004078, 4194170673697664222, 4491575374661577982, 4211741015537864702, 4292964292955779070, 4490541988844769278, 4607917345947271110, 4220985640718663678, 4517897718085664766, 4608277882924793766, 3689952233973041938, 4501127932437773226, 13, 0, 13, 3433818799675316858, 13, 13, 13, 3370416561556777938, 3483173677731597318, 13, 13, 13, 3046966627874733446, 13, 3762775086154701554, 13, 3564977343030602290, 3433343811145944710, 3735489803405905918, 0, 13, 3636023386412543694, 3415162286944865702, 3563948200138509886, 13, 13, 13, 3546127315884944870, 1, 1, 3464301712429256702, 3473577492958818302, 1, 1, 3482566748184219566, 3545846055966191614, 1, 1, 2938396452275810070, 2992756375415164926, 13, 13, 3073917857325887382, 1, 1, 1, 2758332405212000254, 1, 1, 1, 2857534587881951230, 0, 3780288107801169766, 3960634411260383230, 3762352873944575734, 4059951088531386326, 3744426436750724886, 3735515994443853454, 3997076616090570558, 3599968673627238398, 3636208774228930558, 3491891267616698366, 3537261824335421438, 3636173306758049790, 3663397403447197694, 3564151034564575230, 3618519977323823102, 3272006155364225022, 9, 2975129356757897214, 2921473644219633518, 3101309105321504766, 3101731652332384254, 1, 3073892499741519870, 2722629402639167486, 2695968787925241854, 1, 3128032340804202494, 2830821179530645502, 2813150159046631422, 3082643582828326198, 3637668255747219430] ++ tail) = some tail from by
      intro tail
      rfl) suffix4629
  | decide +kernel

theorem ok_root_6_3_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_9.r T2_11.l T3_6.r T4_3.l T5_2.r suffix4629 = some suffix4654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_9.r T2_11.l T3_6.r T4_3.l T5_2.r ([0, 4609258817764075354, 0, 21, 21, 4608295955577028310, 21, 4150719490130188682, 3925688383013702202, 0, 4150507217761423206, 4366881958212726766, 3690463247511629822, 3627712344794841086, 3790290823544324094, 3717968888131305470, 21, 9, 9, 2678376953589751806, 9, 2813546309238816766, 9, 3237171912480832146, 3318429104214121534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4654
  | decide +kernel

theorem ok_root_6_3_2_b22_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.l T5_2.l.l suffix4655 = some suffix4688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.l T5_2.l.l ([0, 3986596072917661250, 4175817625910801786, 3608408654933389966, 3689653956977357182, 3923769978564916938, 4103984332336813594, 3932605783262360174, 4058887055856365846, 4166256273231484754, 4427482643763066506, 3895900082553221702, 4085201023763738758, 4085508139320805306, 4328746499655452434, 4283156350323511870, 4607512418031865862, 3590811468775003978, 3753090588723713698, 3073126948923241478, 3109384641719563038, 13, 3717211325470258986, 3325319294060852242, 3388616159644349190, 2511, 2511, 2511, 2511, 2527, 2511, 2527, 2511] ++ tail) = some tail from by
      intro tail
      rfl) suffix4688
  | decide +kernel

theorem ok_root_6_3_2_b22_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.l T5_2.l.r suffix4688 = some suffix4721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.l T5_2.l.r ([0, 4419108762652783722, 4608449165846754110, 3761940464006066254, 1, 4320262667466241330, 21, 4077192043061710854, 1, 2511, 4608128495366804642, 3941596511245856774, 3725921154694983686, 4608066467884992042, 4608370259293529402, 4256909693080137734, 3978210428763246598, 3960458481412052418, 4041822564845089994, 3145677557500736030, 3173007284515107086, 3897540028283737706, 4140998290633782618, 3451965861856801222, 3501857601824485478, 2511, 2511, 2511, 2511, 2511, 2523, 2511, 2523] ++ tail) = some tail from by
      intro tail
      rfl) suffix4721
  | decide +kernel

theorem ok_root_6_3_2_b22_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.r T5_2.l.l suffix4721 = some suffix4754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.r T5_2.l.l ([0, 2901779886433579014, 1, 1, 1, 3090930804679634950, 1, 1, 1, 2838413098929074182, 2775714839685165062, 1, 1, 3036580021146316806, 2946877816424378374, 1, 1, 2433950942547145046, 2434188677400752198, 5, 1, 2614085831077392686, 2623348374560018438, 1, 1, 2271566501527941302, 2244870711174533126, 1731583920022581254, 1758834405007544326, 2487721348126732358, 2443064013080883206, 1857684537932779526, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4754
  | decide +kernel

theorem ok_root_6_3_2_b22_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.r T5_2.l.r suffix4754 = some suffix4778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.l T4_3.r.r T5_2.l.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2236189276347265030, 2227446200166223878, 1, 1, 2407361040602132486, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4778
  | decide +kernel

theorem ok_root_6_3_2_b22_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.l T5_2.l.l suffix4778 = some suffix4804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.l T5_2.l.l ([0, 13, 13, 3941793173624927158, 4194100305890783782, 13, 13, 4013723224182999122, 4229957578964576210, 4157486569205511178, 4544831321715946014, 13, 13, 4031720031056012738, 4347051169976730746, 13, 3464992154655126754, 3654354445111497614, 13, 13, 3789180958954621178, 3536733089738184074, 2527, 13, 13, 2719589242544764138] ++ tail) = some tail from by
      intro tail
      rfl) suffix4804
  | decide +kernel

theorem ok_root_6_3_2_b22_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.l T5_2.l.r suffix4804 = some suffix4829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.l T5_2.l.r ([0, 4203362591301338666, 4518526630590394374, 1, 4338584929889759878, 4500257119481980698, 21, 4608251573161590958, 4401583553296080902, 4356388222052280362, 4608475633090347750, 4608863107666739614, 3834603982910715714, 4041998263953503850, 3897865509906936222, 3970336872185401350, 3816853467578029038, 4023561653490034810, 4330087902901331882, 2523, 4105401276164018182, 13, 4186095860337010898, 4068931901936206946, 4609953221130469758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4829
  | decide +kernel

theorem ok_root_6_3_2_b22_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.r T5_2.l.l suffix4829 = some suffix4860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.r T5_2.l.l ([0, 3343079216659640326, 1, 1, 1, 3707764615254175750, 1, 1, 3306738437947092998, 3181047121662005254, 9, 1, 9, 3527744681874939910, 9, 9, 2839256608532328766, 2848536765684174854, 1, 1, 3118452796114858374, 3154798535824543750, 1, 2766900025215676430, 2686266819953012742, 1983776325423779846, 1, 3181151167639973894, 3019550196569026566, 2118875226333106182, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4860
  | decide +kernel

theorem ok_root_6_3_2_b22_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.r T5_2.l.r suffix4860 = some suffix4883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.l.v).add T3_6.r.r.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.l T3_6.r.r T4_3.r.r T5_2.l.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2614570329283055622, 1, 1, 1, 2893863471524184070, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4883
  | decide +kernel

theorem ok_root_6_3_2_b22_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.l T5_2.l.l suffix4883 = some suffix4916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.l T5_2.l.l ([0, 4165834335975082194, 2511, 3688453557569393722, 3922640991713047174, 4337111584609855802, 4607362832573573298, 3985690755353986146, 4210985378098348750, 3832568582108121650, 4012712739068422642, 3359691364641384050, 3499303279666447722, 4084769860861266602, 4327964395483482746, 9, 3697628574524245434, 2511, 2511, 2511, 2511, 2527, 2511, 2527, 2511, 2531, 2511, 2531, 2511, 3994838012861910342, 2531, 2531, 2531] ++ tail) = some tail from by
      intro tail
      rfl) suffix4916
  | decide +kernel

theorem ok_root_6_3_2_b22_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.l T5_2.l.r suffix4916 = some suffix4949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.l.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.l T5_2.l.r ([0, 2511, 2523, 4228956513167679494, 3905498307868835846, 4607697461905860578, 4608032074016425706, 4400418462626054374, 4220890761968795654, 4255907312286697858, 4589173933870160066, 3715476508657755086, 3895832166953943494, 4607231776300808706, 4607601611471616258, 3778966484786824330, 3887352432632328942, 2511, 2511, 2511, 2511, 2511, 2523, 2511, 2523, 2511, 2519, 2511, 2519, 2531, 2523, 2531, 2523] ++ tail) = some tail from by
      intro tail
      rfl) suffix4949
  | decide +kernel

theorem ok_root_6_3_2_b22_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.r T5_2.l.l suffix4949 = some suffix4981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.l.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.r T5_2.l.l ([0, 2765850082257850374, 2694276608032821254, 2064199579740540934, 2064472430242332678, 2982049003810787334, 2892483181404798982, 9, 1, 2621304332719260030, 2603571881632563222, 1911086559925952518, 9, 2766000269092249878, 9, 9, 2000849559516753926, 2511, 1479206771518451718, 1524533253400244230, 2253085988324282374, 2527, 1623339397320765446, 1650651506454470662, 1612815001955119262, 2531, 1159179004862820358, 1209088259757105158, 1964429629287293414, 2531, 1298825640437161990, 1362254516059586566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4981
  | decide +kernel

theorem ok_root_6_3_2_b22_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.r T5_2.l.r suffix4981 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_11.l.r.v).add T3_6.r.l.v).add T4_3.r.r.v).add T5_2.l.r.v) T1_9.r.l T2_11.l.r T3_6.r.l T4_3.r.r T5_2.l.r ([0, 2640633900730957830, 2604948348652298246, 1, 1, 2811840909504143366, 1, 1, 1, 2541093511682457606, 2496528295003062278, 1920401768263802886, 1, 2739352934660415494, 2667779335797637126, 1, 1, 2511, 2535, 1560808508334374918, 1, 2527, 2523, 1686935587537985542, 1, 2535, 2535, 1272464298729693190, 1335778704925859846, 2535, 2535, 1416623372948905990, 1470939393154826246] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_11
