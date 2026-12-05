import MUB6Joint.FirstArithmetic.Parts.Slab11_04.Part006

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_4_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.l T4_4.r T5_5.r suffix6742 = some suffix6809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.l.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.l T4_4.r T5_5.r ([0, 1, 0, 1, 4121917688386924550, 1, 3843094888558903302, 3572606120465002502, 3461177917929848838, 1, 1, 4167776316355829766, 4374924495646679046, 3888817117124231174, 1, 1, 3546270780745490438, 1, 1, 1, 3529117910203277318, 2686821926590775302, 2786847376501587974, 0, 3466429464166694918, 3862394267093712902, 3362872984067342342, 4285872969766649862, 4510692397027909638, 3979716156643459078, 4231565943297466374, 3020405846843531270, 1, 3547062677688270854, 3979170815775694854, 3425571049840984070, 1, 3530417045949648902, 3971101048480325638, 3417686146519281670, 3799928958470291462, 4232854806115926294, 4502362668205621438, 4151869204050657286, 4403362650308501510, 3003117434792525830, 1, 2994030950802055174, 3611076591848693766, 4087881960811397126, 3475898153261727750, 3898748291824762886, 3673778969937166342, 3557067478114525190, 1, 1, 0, 3029069513215311878, 1, 1, 2624586196287496198, 3002791459677224966, 3610368356347428870, 3002769409692327942, 2579299069040394246, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6809
  | decide +kernel

theorem ok_root_11_4_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_4.l T5_5.l suffix6809 = some suffix6958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_4.l T5_5.l ([0, 6448707313728910, 0, 1738798859481513206, 1369970217102343838, 5, 1243930519561830150, 3009324860577937986, 708028913531485542, 5, 105922560049307102, 0, 1693762520029854926, 3143940032960657578, 1711996786853002202, 3333082266917140338, 13, 13, 3463791642014644650, 1207453277663263634, 1103861458732579562, 2783731348588721794, 13, 1244198568915066478, 2775, 2779, 2779, 2108986453931892102, 3414700757671213834, 13, 3572458419996498530, 500933296222371158, 2541038439696955458, 411094211698113654, 2799, 1586344597263277382, 13, 3036415990528211298, 13, 3019452450113559122, 21, 492688551377369314, 6888469539285722, 0, 14646061314341826, 5867492169489066, 2081851688653682098, 13, 21, 7372725914586398, 728282803933732086, 0, 21, 7037663511359342, 13, 7275115320422142, 13, 13, 13, 21, 21, 13, 7029198503996734, 13, 13, 13, 21, 7627409345802054, 7522105895177694, 7873631490666230, 619781980990828542, 13, 13, 21, 21, 21, 7504487843155262, 21, 13, 13, 0, 2779, 2775, 2779, 2779, 1929493379200368310, 3627033889542765654, 2001814856355753406, 3681376041025796930, 2779, 2775, 2779, 2779, 1280737538909789814, 2910821181491772146, 1407102211560045934, 3109137474094365258, 2779, 2779, 2779, 2779, 1768217158957813758, 3299195513730063306, 1858570480859492142, 3592280869373447082, 8062766547570382, 2779, 2779, 2779, 952828063789662206, 2947729698424921094, 1106231849198161630, 3227348106911407002, 13, 2840240850115640026, 21, 7566574072175066, 7557255526959882, 0, 6571771271863266, 2795, 2799, 2799, 546483674476903958, 726900338715065598, 2451559530551572738, 21, 5, 21, 1105503264671003762, 21, 21, 1142473421813184666, 8009919695633082, 2795, 6896212304928686, 2226986804848884426, 250380794910211694, 2371418171488860666, 21, 466775372415891138, 21, 224200963005608958, 21, 5, 21, 1659735477093136490, 13, 2002712057265904130] ++ tail) = some tail from by
      intro tail
      rfl) suffix6958
  | decide +kernel

theorem ok_root_11_4_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_4.l T5_5.r suffix6958 = some suffix7027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.l.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_4.l T5_5.r ([0, 3189931524715706114, 0, 5, 4364460108898366498, 4607989341178499766, 4410024015695967658, 4608460068751004678, 4608353880457942042, 4608627186263814926, 5, 4599209547142264578, 4608485856011433274, 3788544997381371106, 4076845690951561982, 4608433749711663446, 4609005374886769038, 4365703282136397850, 2821278230722376326, 2776893590359775186, 0, 4086728349281736314, 4302919153078097130, 4537290519079032010, 4609278268400530310, 4212582178228869210, 4609021811575322482, 4609066560864425362, 4068458881255191730, 4374818494751445846, 4564065860699812390, 4609146413039129030, 5, 4383586735255189066, 4608881851635455074, 3637054773857486674, 3925540176577144378, 4168470991492146386, 9, 4060286846979909618, 3528906870279374378, 9, 2779, 4213463101790323542, 3735719956582799338, 4060163624368633594, 4267215442133742922, 3754368266495161402, 3907506506550466658, 2047609655353406898, 0, 3388433033542497222, 3690358892388151646, 4428949737571045382, 5, 3046441023573061766, 3335260985475241042, 3907042491168420662, 3736459575721234838, 4258516827689406766, 3618511948342941418, 4015030759403181418, 4321188286098256862, 2857941109647077942, 3056389747518492678, 3880223298469343238, 3407000975934747722, 3583539455580590366, 3353730912771634842] ++ tail) = some tail from by
      intro tail
      rfl) suffix7027
  | decide +kernel

theorem ok_root_11_4_5_b30_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l suffix7028 = some suffix7048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7048
  | decide +kernel

theorem ok_root_11_4_5_b30_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r suffix7048 = some suffix7081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r ([0, 1703147917725391514, 3616764986061223274, 1748474537591232674, 4094032249467433430, 13, 13, 13, 13, 1180704342374226266, 2954850542637020298, 1370247459668883330, 3225013885970936142, 13, 13, 13, 13, 2783, 2783, 2783, 2783, 13, 3653756310055958842, 13, 2783, 2799, 2799, 862220190818674794, 2326189218180026374, 13, 3234635706559100994, 13, 3441946390937056882] ++ tail) = some tail from by
      intro tail
      rfl) suffix7081
  | decide +kernel

theorem ok_root_11_4_5_b30_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l suffix7081 = some suffix7082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l ([2020568128376654082] ++ tail) = some tail from by
      intro tail
      rfl) suffix7082
  | decide +kernel

theorem ok_root_11_4_5_b30_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r suffix7082 = some suffix7109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r ([0, 1874976270944036450, 3905541583951548422, 3545848054238658566, 13, 4301417038611354706, 13, 4607750315791937702, 3198555882379325446, 13, 13, 2783, 2783, 1714289866383213778, 3609883611125096454, 13, 2783, 13, 4609161967778406870, 1141751810791474762, 3118498249991536646, 9, 3046722671965593606, 13, 3815859509679371102, 13, 3996312019794120710] ++ tail) = some tail from by
      intro tail
      rfl) suffix7109
  | decide +kernel

theorem ok_root_11_4_5_b30_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l suffix7109 = some suffix7110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7110
  | decide +kernel

theorem ok_root_11_4_5_b30_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r suffix7110 = some suffix7111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7111
  | decide +kernel

theorem ok_root_11_4_5_b30_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l suffix7111 = some suffix7112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7112
  | decide +kernel

theorem ok_root_11_4_5_b30_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r suffix7112 = some suffix7135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7135
  | decide +kernel

theorem ok_root_11_4_5_b30_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l suffix7135 = some suffix7136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l ([7336070344534554] ++ tail) = some tail from by
      intro tail
      rfl) suffix7136
  | decide +kernel

theorem ok_root_11_4_5_b30_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r suffix7136 = some suffix7137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r ([1885187460447474494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7137
  | decide +kernel

theorem ok_root_11_4_5_b30_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l suffix7137 = some suffix7138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l ([1052443776962160546] ++ tail) = some tail from by
      intro tail
      rfl) suffix7138
  | decide +kernel

theorem ok_root_11_4_5_b30_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r suffix7138 = some suffix7139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r ([2975480782961848406] ++ tail) = some tail from by
      intro tail
      rfl) suffix7139
  | decide +kernel

theorem ok_root_11_4_5_b30_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l suffix7139 = some suffix7139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7139
  | decide +kernel

theorem ok_root_11_4_5_b30_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r suffix7139 = some suffix7140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7140
  | decide +kernel

theorem ok_root_11_4_5_b30_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l suffix7140 = some suffix7141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7141
  | decide +kernel

theorem ok_root_11_4_5_b30_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r suffix7141 = some suffix7142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.l T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7142
  | decide +kernel

theorem ok_root_11_4_5_b30_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l suffix7142 = some suffix7143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.l ([765018207825038398] ++ tail) = some tail from by
      intro tail
      rfl) suffix7143
  | decide +kernel

theorem ok_root_11_4_5_b30_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r suffix7143 = some suffix7176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.l T5_5.l.r ([0, 2779, 2779, 2783, 2783, 2056104342756920558, 2787, 13, 2787, 2799, 2799, 2799, 2799, 1479414892563729542, 2799, 13, 2787, 2779, 2779, 2787, 2787, 2787, 2779, 2787, 2787, 2799, 2779, 2799, 2799, 1246133709059886526, 2779, 2787, 2787] ++ tail) = some tail from by
      intro tail
      rfl) suffix7176
  | decide +kernel

theorem ok_root_11_4_5_b30_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l suffix7176 = some suffix7177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.l ([1778407289008769506] ++ tail) = some tail from by
      intro tail
      rfl) suffix7177
  | decide +kernel

theorem ok_root_11_4_5_b30_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r suffix7177 = some suffix7210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.l T4_4.r.r T5_5.l.r ([0, 2783, 2783, 1463570463031563754, 3764303499015163910, 2787, 2783, 2183432188451793322, 4610573782877053750, 2799, 2783, 999066606305629370, 3047716707458678790, 13, 2783, 1444529623426312258, 4286063853133332486, 1481681462708459914, 2787, 17, 3494791302691033774, 2120909558188690510, 2787, 2247292286872861282, 4467567185242363114, 1990587560250631202, 2807, 17, 3102978316010467382, 1373092118416313210, 2787, 1508701819919726938, 4143307961144902190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7210
  | decide +kernel

theorem ok_root_11_4_5_b30_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l suffix7210 = some suffix7211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7211
  | decide +kernel

theorem ok_root_11_4_5_b30_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r suffix7211 = some suffix7243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.l T5_5.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3799190910863887186, 13, 3862452412164524666, 13, 13, 13, 13, 13, 3452193837625359050, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7243
  | decide +kernel

theorem ok_root_11_4_5_b30_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l suffix7243 = some suffix7244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7244
  | decide +kernel

theorem ok_root_11_4_5_b30_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r suffix7244 = some suffix7277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.l T3_11.r.r T4_4.r.r T5_5.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4006805094944614786, 13, 4295374120807335994, 13, 13, 13, 13, 13, 13, 13, 3979897846955910946, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7277
  | decide +kernel

theorem ok_root_11_4_5_b30_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l suffix7277 = some suffix7278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.l ([8185339200277146] ++ tail) = some tail from by
      intro tail
      rfl) suffix7278
  | decide +kernel

theorem ok_root_11_4_5_b30_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r suffix7278 = some suffix7311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.l T5_5.l.r ([0, 7108290721540546, 2799, 7451489083893770, 2799, 13, 2622871929349994402, 13, 2848333257257096546, 7020686290454642, 1087831897217691926, 7267106070972146, 1560982923571843078, 13, 2001401938930824810, 13, 2154744082998490118, 2799, 2799, 2799, 2799, 439822250656230702, 2811, 530254883365243882, 2799, 7610324717152498, 287990273239797766, 7896292522936242, 1255974274375180294, 7292355454442410, 1759201328006952610, 7617742553967234, 1957939945024672638] ++ tail) = some tail from by
      intro tail
      rfl) suffix7311
  | decide +kernel

theorem ok_root_11_4_5_b30_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l suffix7311 = some suffix7312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.l ([774315678824794274] ++ tail) = some tail from by
      intro tail
      rfl) suffix7312
  | decide +kernel

theorem ok_root_11_4_5_b30_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r suffix7312 = some suffix7341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.l T4_4.r.r T5_5.l.r ([0, 421994207710627338, 2398898985036546054, 782458580796630026, 1, 13, 3208999459966562742, 13, 3245310728473460742, 295700110256514362, 1, 13, 2398272723596800006, 2587644810679500806, 8793502935713506, 2292075038999420934, 17, 2525972266447339526, 512755056783575642, 3273716713487376958, 675360019332761546, 3399888791264051206, 8257138830427618, 1796204202979008518, 1, 13, 2327706049495470086, 13, 2597694346533175302] ++ tail) = some tail from by
      intro tail
      rfl) suffix7341
  | decide +kernel

theorem ok_root_11_4_5_b30_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l suffix7341 = some suffix7342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7342
  | decide +kernel

theorem ok_root_11_4_5_b30_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r suffix7342 = some suffix7364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.l T5_5.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 3037686750470740514, 13, 13, 13, 13, 13, 13, 13, 2560199637298092386, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7364
  | decide +kernel

theorem ok_root_11_4_5_b30_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l suffix7364 = some suffix7365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7365
  | decide +kernel

theorem ok_root_11_4_5_b30_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r suffix7365 = some suffix7393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_11.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_11.r.r T2_4.r.r T3_11.r.r T4_4.r.r T5_5.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7393
  | decide +kernel

theorem ok_root_11_4_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.l.v) T1_11.r T2_4.r T3_11.r T4_4.r T5_5.l suffix7027 = some suffix7393 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_4.r T3_11.r T4_4.r T5_5.l suffix7028 = some suffix7393
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix7142)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix7135)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix7109)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7081)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7048)
            · exact ok_root_11_4_5_b30_b0
            · exact ok_root_11_4_5_b30_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7082)
            · exact ok_root_11_4_5_b30_b2
            · exact ok_root_11_4_5_b30_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7111)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7110)
            · exact ok_root_11_4_5_b30_b4
            · exact ok_root_11_4_5_b30_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7112)
            · exact ok_root_11_4_5_b30_b6
            · exact ok_root_11_4_5_b30_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix7139)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7137)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7136)
            · exact ok_root_11_4_5_b30_b8
            · exact ok_root_11_4_5_b30_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7138)
            · exact ok_root_11_4_5_b30_b10
            · exact ok_root_11_4_5_b30_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7140)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7139)
            · exact ok_root_11_4_5_b30_b12
            · exact ok_root_11_4_5_b30_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7141)
            · exact ok_root_11_4_5_b30_b14
            · exact ok_root_11_4_5_b30_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix7277)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix7210)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7176)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7143)
            · exact ok_root_11_4_5_b30_b16
            · exact ok_root_11_4_5_b30_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7177)
            · exact ok_root_11_4_5_b30_b18
            · exact ok_root_11_4_5_b30_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7243)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7211)
            · exact ok_root_11_4_5_b30_b20
            · exact ok_root_11_4_5_b30_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7244)
            · exact ok_root_11_4_5_b30_b22
            · exact ok_root_11_4_5_b30_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix7341)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7311)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7278)
            · exact ok_root_11_4_5_b30_b24
            · exact ok_root_11_4_5_b30_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7312)
            · exact ok_root_11_4_5_b30_b26
            · exact ok_root_11_4_5_b30_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7364)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7342)
            · exact ok_root_11_4_5_b30_b28
            · exact ok_root_11_4_5_b30_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7365)
            · exact ok_root_11_4_5_b30_b30
            · exact ok_root_11_4_5_b30_b31

theorem ok_root_11_4_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_4.r T5_5.r suffix7393 = some suffix7605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_11.r.v).add T4_4.r.v).add T5_5.r.v) T1_11.r T2_4.r T3_11.r T4_4.r T5_5.r ([0, 0, 4607742535857484334, 4608174153872691614, 4608033082089959558, 4608354628633120870, 4517660969660315010, 4608059186079233022, 4607900260008498182, 4608217653402104558, 4121353931148226894, 4076643665411944454, 4319494082633134838, 4608653068286227110, 4608803168547164670, 4608925970860134662, 4608979210930700502, 4608449894736942554, 4608644211723875418, 4608678765251679362, 4608793840037598038, 4509274869845717030, 4608644924977975342, 4140437398296481798, 1, 4329002486594532530, 4608424326779835150, 4608344462513296054, 4608600369146597878, 4609418491466166326, 0, 4293199292177330182, 4608111697179693670, 4608362995288134070, 4608305632333983910, 4607742278838972518, 4429063778896314374, 1, 4077994406511370246, 4608898947018216198, 4608943537041433142, 4609092839256367454, 21, 3852523956614217734, 4608608684882800894, 4608767684118835390, 4383719455863107590, 4339501521515094022, 4321089499094595234, 4609267982868526178, 4483456580644111634, 4609514231047394070, 3443187992439156742, 3592061935877521414, 3996874306683171954, 4285368566052885182, 0, 4609542417701253530, 4609445411691520638, 4609867306806796734, 4609603827575390566, 4609250518986159706, 4609207281483084986, 4609461741543187738, 4609356866880685014, 2799, 4609331165729550502, 2799, 4456384777987899398, 4608968941140513986, 4609040181645161334, 4609241792225129294, 4609207385015358062, 4313201588251640986, 4483925309907198814, 4610795500115714726, 4610202090288144918, 4411813736720615162, 4492650424300193114, 4610218393959114170, 4609884752301335642, 4358308073529090534, 4601001445472067910, 4609942365114683534, 4610167034907967518, 4492781669911328130, 4609647274768782326, 4610121602735940606, 4609788046952186622, 4610566406360133798, 0, 4610096263296303142, 4609753507470622782, 4240854128527179782, 1, 4609664275326837686, 21, 4609849311384355382, 21, 3952324522088464390, 1, 1, 4609479557658997166, 4609357064885436750, 4600683842887122950, 1, 4610971619997245726, 4610334126499660030, 4502947042549743622, 21, 4610385683304047738, 4610007983787975526, 4610544271003296542, 21, 4115311881782935558, 4339995072610377734, 3872047279617187846, 1, 4610324119444521606, 4609928887821500910, 4610491554805711102, 4610052196609147086, 4466512611527729158, 4295070655108462306, 4610200393626154154, 0, 4609408436905428562, 21, 4609567041688134914, 21, 13, 13, 13, 21, 4609170865323873562, 4609154101818856398, 4609355901356250014, 4609277444894974638, 13, 13, 13, 4609144932176917714, 4610006716831606474, 21, 4610147669336475042, 21, 13, 21, 13, 21, 4609857106117322154, 4609655564642681930, 4610015693774644306, 4609770060115526470, 13, 4609487910560945698, 13, 4609584788044416322, 4610323402252460926, 0, 3735676458584535046, 4167960853463945222, 3564768543372156934, 1, 4077447591845950358, 4608925858373816774, 4536999420452925638, 4609110671135060134, 3082716197456138246, 1, 1, 5, 3825466126255517710, 1, 3808763495318614022, 4285696764111962118, 3628645967880265734, 4060587134835867654, 4582800718397666046, 4609576949092069958, 4610095145939317070, 4609735322084962614, 3065484891156230150, 3736196011713863686, 3065528923563122694, 3754041884188602878, 4600569801503191046, 3943465842284064774, 4312480240744312838, 3745809479811395590, 0, 1, 4294104550529658886, 1, 3970048134451339270, 1, 3502545281803763718, 1, 1, 4511209777936637958, 4609893772336947222, 4150931016642887686, 1, 1, 3736388564413317126, 1, 1, 1, 3889931406833964242, 4610481782704107966, 4142216549491569526, 4610565251961999542] ++ tail) = some tail from by
      intro tail
      rfl) suffix7605
  | decide +kernel

theorem ok_root_11_4_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add T4_4.v).add T5_5.v) T1_11 T2_4 T3_11 T4_4 T5_5 suffix2850 = some suffix7605 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_4 T3_11 T4_4 T5_5 suffix2851 = some suffix7605
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3920)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3884)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3697)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3489)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3436)
            · exact ok_root_11_4_5_b0
            · exact ok_root_11_4_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3653)
            · exact ok_root_11_4_5_b2
            · exact ok_root_11_4_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3718)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3710)
            · exact ok_root_11_4_5_b4
            · exact ok_root_11_4_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3833)
            · exact ok_root_11_4_5_b6
            · exact ok_root_11_4_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3906)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3900)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3895)
            · exact ok_root_11_4_5_b8
            · exact ok_root_11_4_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3904)
            · exact ok_root_11_4_5_b10
            · exact ok_root_11_4_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3911)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3909)
            · exact ok_root_11_4_5_b12
            · exact ok_root_11_4_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3916)
            · exact ok_root_11_4_5_b14
            · exact ok_root_11_4_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5869)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5162)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4776)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4606)
            · exact ok_root_11_4_5_b16
            · exact ok_root_11_4_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5052)
            · exact ok_root_11_4_5_b18
            · exact ok_root_11_4_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5347)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5292)
            · exact ok_root_11_4_5_b20
            · exact ok_root_11_4_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5681)
            · exact ok_root_11_4_5_b22
            · exact ok_root_11_4_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6809)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6556)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6415)
            · exact ok_root_11_4_5_b24
            · exact ok_root_11_4_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6742)
            · exact ok_root_11_4_5_b26
            · exact ok_root_11_4_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7027)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6958)
            · exact ok_root_11_4_5_b28
            · exact ok_root_11_4_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7393)
            · exact ok_root_11_4_5_b30
            · exact ok_root_11_4_5_b31

theorem ok_root_11_4_6 : run_root_11_4 T5_6 suffix7605 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_6 ([0, 4608531451560022022, 4609022135370449822, 3398945162811777766, 3538991763658686470, 3371650241918846466, 4421801769067164118, 3075121259276808198, 3003133562538573830, 3201089497092920150, 3584554494495748102] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_11_4_7 : run_root_11_4 T5_7 suffix7616 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_11_4_8 : run_root_11_4 T5_8 suffix7616 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_11_4_9 : run_root_11_4 T5_9 suffix7616 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_11_4_10 : run_root_11_4 T5_10 suffix7616 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_11_4_11 : run_root_11_4 T5_11 suffix7616 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix2798 = some suffix7616 := by
  have h12 : allH [] run_root_11_4 suffix7616 = some suffix7616 := rfl
  have h11 := prepend (f := run_root_11_4) ok_root_11_4_11 h12
  have h10 := prepend (f := run_root_11_4) ok_root_11_4_10 h11
  have h9 := prepend (f := run_root_11_4) ok_root_11_4_9 h10
  have h8 := prepend (f := run_root_11_4) ok_root_11_4_8 h9
  have h7 := prepend (f := run_root_11_4) ok_root_11_4_7 h8
  have h6 := prepend (f := run_root_11_4) ok_root_11_4_6 h7
  have h5 := prepend (f := run_root_11_4) ok_root_11_4_5 h6
  have h4 := prepend (f := run_root_11_4) ok_root_11_4_4 h5
  have h3 := prepend (f := run_root_11_4) ok_root_11_4_3 h4
  have h2 := prepend (f := run_root_11_4) ok_root_11_4_2 h3
  have h1 := prepend (f := run_root_11_4) ok_root_11_4_1 h2
  have h0 := prepend (f := run_root_11_4) ok_root_11_4_0 h1
  exact h0

theorem ok_root_11_5 : run_root_11 T4_5 suffix7616 = some suffix7756 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([0, 0, 3880642734617348186, 2903717857371686930, 0, 0, 4609506059513230142, 4610244394259783814, 0, 4608441100915221778, 13, 4554520217235113810, 4608528967314253090, 4078159004147939450, 4609355628011668930, 4609505750145782790, 3627728671967152514, 4339156675293186002, 4123124631535024258, 4609355507693954570, 4608968634710901654, 13, 4329762448231032530, 4608915789219447970, 0, 4608555986488238942, 4608625594855687562, 4608678985736512374, 21, 21, 21, 21, 21, 21, 4609004570002219486, 4608924601788302538, 21, 4608977949752967926, 4609215251266864546, 4609874700688302830, 0, 4609768795209425382, 2669361786372756434, 4611110706057625718, 0, 4060962641936595266, 4610094439343175306, 4610112590075925786, 3673239657012103610, 4330686037402126394, 4195806747795437826, 4609935972204873426, 3416930303414589474, 4610147018710664266, 4610165289618617022, 3344380127384070474, 4150427703282902866, 3826362044975704090, 4609830290474853730, 4610617935357441890, 3835747475353782786, 4484230636887083162, 4610279122609682298, 3435819912793209098, 4611048583398552914, 4610802937273635838, 3398915903853013386, 4168996255308548018, 3935020181713737874, 4610419593978136114, 0, 21, 21, 21, 21, 21, 21, 4609919139926803054, 21, 4610025045481718038, 4609733610015196482, 21, 21, 21, 21, 21, 21, 21, 4610618381640803150, 21, 4610322922083337682, 21, 21, 21, 4609672527685293570, 4610200001351607306, 0, 3548737046569422854, 3485299270844637190, 0, 4574346611489751110, 13, 3925186149490066978, 4609786129931928414, 3637008550140126362, 2616323110622369698, 4350358499999449622, 4611295286865391766, 2984611126590490874, 3853805854203504290, 3484664617183086490, 4502486928592430194, 1850895892284204498, 3530677349083086854, 13, 3547666632843478346, 4196374095494808230, 0, 4357770483591241734, 4609680799315813206, 21, 4609698950082134454, 4609786258211709046, 4574950155876114438, 1, 1, 4610489884768207846, 21, 4610420005993849494, 21, 3719037927874084870, 4556706045303112022, 4484464651981889542, 4592638626783051782, 4610226355170542462, 4611066150143000606, 0, 21, 21, 3485483734816866310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7756
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix7756 = some suffix7757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7757
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix7757 = some suffix7757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7757
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix7757 = some suffix7757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7757
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix7757 = some suffix7757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7757
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix7757 = some suffix7757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7757
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix7757 = some suffix7757 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7757
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2379 = some suffix7757 := by
  have h12 : allH [] run_root_11 suffix7757 = some suffix7757 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_11.v).add T2_4.v) T1_11 T2_4 L3 L4 L5 suffix0 = some suffix7757 := by
  have h12 : allH [] run_root suffix7757 = some suffix7757 := rfl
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


end MUB6Joint.Seed0Native.Slab11_04
