import MUB6Joint.FirstArithmetic.Parts.Slab11_06.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_5_4 : run_root_5_5 T5_4 suffix630 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_5 : run_root_5_5 T5_5 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_6 : run_root_5_5 T5_6 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_7 : run_root_5_5 T5_7 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_8 : run_root_5_5 T5_8 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_9 : run_root_5_5 T5_9 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_10 : run_root_5_5 T5_10 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5_11 : run_root_5_5 T5_11 suffix631 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix72 = some suffix631 := by
  have h12 : allH [] run_root_5_5 suffix631 = some suffix631 := rfl
  have h11 := prepend (f := run_root_5_5) ok_root_5_5_11 h12
  have h10 := prepend (f := run_root_5_5) ok_root_5_5_10 h11
  have h9 := prepend (f := run_root_5_5) ok_root_5_5_9 h10
  have h8 := prepend (f := run_root_5_5) ok_root_5_5_8 h9
  have h7 := prepend (f := run_root_5_5) ok_root_5_5_7 h8
  have h6 := prepend (f := run_root_5_5) ok_root_5_5_6 h7
  have h5 := prepend (f := run_root_5_5) ok_root_5_5_5 h6
  have h4 := prepend (f := run_root_5_5) ok_root_5_5_4 h5
  have h3 := prepend (f := run_root_5_5) ok_root_5_5_3 h4
  have h2 := prepend (f := run_root_5_5) ok_root_5_5_2 h3
  have h1 := prepend (f := run_root_5_5) ok_root_5_5_1 h2
  have h0 := prepend (f := run_root_5_5) ok_root_5_5_0 h1
  exact h0

theorem ok_root_5_6 : run_root_5 T4_6 suffix631 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([0, 0, 3517318183762916030, 3314656629549749238, 3545105306826567806, 3518720474423476230, 0, 3261527970924085254, 3108027952700317702, 2559877331445637126, 2983127296500789254, 3324762721605382342, 0, 0, 17, 17, 17, 17, 3351433385376477614, 3162300140631356094, 2927409624552306050, 0, 2765218613571129430, 2188758178533380798, 2073251674140844038, 1316357309742137542, 2811832635867213830, 2559429300151185414, 2353169075903766534, 1965771954806960134, 1595844367660724686, 3162858421913383406, 3145161124454503190, 2560484354697654278, 2299416970194718726, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix70 = some suffix667 := by
  have h12 : allH [] run_root_5 suffix667 = some suffix667 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix667 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 1246320829003218950, 0, 7783055865586334, 0, 0, 880339128663388166, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix678 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2621765581023473954, 0, 3260613997097427830, 0, 17, 17, 17, 17, 17, 17, 3886613593723832010, 3053448169374868866, 0, 0, 1675347684580107262, 1963577845078234186, 2585074379183334342, 17, 17, 0, 17, 17, 17, 17, 17, 17, 0, 0, 13, 3833644641558192134, 3580370300390589038, 4336992604682706950, 3527862219579835506, 4329643691293012502, 4609023931813957806, 4257955368648317042, 0, 13, 2900326421977105850, 3490297964849087586, 13, 3743582003975632250, 2440959131345913698, 2963376705468098186, 13, 13, 3197564022893552810, 3625406030719910726, 13, 13, 13, 3224585440662930842, 13, 13, 3280472049914482782, 2398492254307632794, 4086421407213296066, 3751507008694052266, 0, 0, 1974736058442842118, 13, 0, 13, 3635090991359242414, 2495002909531469314, 2990398800292111442, 13, 3262914559179213194, 1432153457987209466, 0, 13, 17, 2422944878404421338, 13, 13, 13, 17, 13, 13, 13, 0, 3125506660054083242, 2539260528376005862, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix763 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2891317552140453762, 0, 17, 17, 0, 17, 17, 0, 3161535088652462434, 4607787874341984562, 3752970660373076610, 3634412834576885866, 4607708812600981578, 13, 3170542038883182890, 0, 0, 1882512923404724570, 2855290064548620490, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix783 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 39753940623615654, 0, 0, 2380199040750723078, 0, 3681614636789633030, 1812297479504531462, 2323874336944943118, 2982864148632705354] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix793 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1200098090204273710, 0, 0, 788138257905494642, 0, 1974866742496729362, 0, 653030509838059202, 17, 5066300026635810, 365178597590074102, 761116797413271434, 1170944389240456522, 0, 392208991597045546, 1004839278298866802, 1157433478797265170, 806285070574549658, 1531232325153384234, 1351264605943183418, 5585192095999706, 6038139279378370, 239605573596079038, 141058545462977746, 283858717498107986, 104251294177470946, 0, 328771517148333754, 17, 157634722425308714, 4890472688895698, 175684365922944006, 17, 409836112495200226, 869203076994205154, 797145740712912250, 473027494352635354, 1022325550173251426, 1432153013327578354, 265817930651739466, 22957802509444586, 689059513033134686, 446181801370247862, 878210404720502442, 436857890723448618, 17, 959275275850998898, 0, 4696915843254506, 428536692737533666, 607994677049133146, 734904277692717546, 1279241749819819370, 5488538495518474, 518898733016957978, 67844265352087626, 95604357097962002, 752479026171372866, 1288037979919861898, 5, 1738398071589979538, 1901222687238346442, 5712830185522690, 528174599563813230, 519783126911861486, 0, 509988677054036418, 0, 770581729099228354, 1157433796826383970, 1657333269817098990, 329536828612977890, 1, 824880011409858774, 13, 734385805776291386, 1459174894249919102, 1216139024879043150, 1, 1928429036680413190, 0, 5, 986666550382524282, 5, 1721043122635752446, 122850633149941234, 924666910767481478, 527686416190457722, 519448609087871378, 1198784093103948662, 1451948200176383450, 5, 1, 1253526817840174690, 5, 2019244308221988958, 5, 0, 0, 0, 1298430228584759302, 1441503509478252550, 0, 1, 2100026784029843462, 0, 2136037817650847750, 1, 1920155382478827526, 2305851159320760758, 1964324851980169294, 2495001626754184298, 682008842157956558] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_11.v).add v.v) T1_11 T2_6 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix906 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([6204529621266254, 6661462854020318] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix908 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix908 = some suffix915 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([0, 2678217479670472494, 0, 1585274833029892890, 1261015917770599582, 1, 571965544300989830] ++ tail) = some tail from by
      intro tail
      rfl) suffix915
  | decide +kernel

noncomputable def run_root_11_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_11.v).add T4_3.v).add v.v) T1_11 T2_6 T3_11 T4_3 v

theorem ok_root_11_3_0 : run_root_11_3 T5_0 suffix915 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_0 ([0, 1450527587649462038, 1891519199618100902, 1086087694007672822, 0, 1396413469586276350, 681436465854422542, 1095182261495980030, 1829188857254772566, 1918944962201755646, 1, 0, 1828468366945316854, 1, 1, 2378310879060234238, 1, 2677276057132777470, 5, 5, 2495397339359928318, 1, 3089872086571687702, 2073426698065419582, 0, 5, 5, 5, 5, 1929214486829342342, 5, 2704061582702288038, 5, 5, 5, 0, 1, 1, 1, 1, 1, 1, 0, 2405509609499803646, 2316022290389254142, 1, 3270757975484465150, 3335258939460689886, 1, 1, 3360517555702140926, 3460954867693985790, 5, 3118612932624129878, 5, 3970109131439742334, 5, 3316322440070373374, 1, 4392848867403194366, 4276968382299021310, 3263298437117910990] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_11_3_1 : run_root_11_3 T5_1 suffix977 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_1 ([2660255428214177790] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_2 : run_root_11_3 T5_2 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_3 : run_root_11_3 T5_3 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_4 : run_root_11_3 T5_4 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_5 : run_root_11_3 T5_5 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_6 : run_root_11_3 T5_6 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_7 : run_root_11_3 T5_7 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_8 : run_root_11_3 T5_8 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_9 : run_root_11_3 T5_9 suffix978 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_11_3_10 : run_root_11_3 T5_10 suffix978 = some suffix979 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_3 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix979
  | decide +kernel

theorem ok_root_11_3_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.l T4_3.l T5_11.l suffix980 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.l T4_3.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_11_3_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.l T4_3.l T5_11.r suffix981 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.l T4_3.l T5_11.r ([1585275082309421986] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_11_3_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.l T4_3.r T5_11.l suffix982 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.l T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_11_3_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.l T4_3.r T5_11.r suffix982 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.l T4_3.r T5_11.r ([1927548593834953330] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_11_3_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.r T4_3.l T5_11.l suffix983 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_11_3_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.r T4_3.l T5_11.r suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.r T4_3.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_11_3_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.r T4_3.r T5_11.l suffix984 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.l T3_11.r T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_11_3_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.r T4_3.r T5_11.r suffix984 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.l T3_11.r T4_3.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_11_3_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.l T4_3.l T5_11.l suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.l T4_3.l T5_11.l ([1450167144856570418] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_11_3_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.l T4_3.l T5_11.r suffix985 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.l T4_3.l T5_11.r ([0, 806152527280950058, 1, 211677634250107746, 4969242220244166, 17, 1, 472886446896164022, 860195860290038594, 346785761028849142, 1, 17, 1103389879222660534, 220685039646239666, 5039851549146502, 1013318032348335126, 526929358839090902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_11_3_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.l T4_3.r T5_11.l suffix1002 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.l T4_3.r T5_11.l ([0, 17, 17, 1130411760371984522, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_11_3_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.l T4_3.r T5_11.r suffix1007 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.l T4_3.r T5_11.r ([0, 17, 671044547175885314, 58555032791403606, 1130411425800726586, 17, 941259944879795390, 1252008856165001634, 905231814334618602, 1675347032318863218, 17, 1513217179142974550, 743102338832402874, 220851960000945246, 1270023220541663026, 1162402636319967506, 1396123786027264690, 1085375317638819126, 17, 1702367947132676890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_11_3_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.r T4_3.l T5_11.l suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_11_3_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.r T4_3.l T5_11.r suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.r T4_3.l T5_11.r ([1963576913596927206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_11_3_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.r T4_3.r T5_11.l suffix1028 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.l T2_6.r T3_11.r T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_11_3_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.r T4_3.r T5_11.r suffix1028 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.l T2_6.r T3_11.r T4_3.r T5_11.r ([0, 17, 17, 1693360781394799990, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_11_3_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.l T4_3.l T5_11.l suffix1033 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.l T4_3.l T5_11.l ([1927548507789134346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_11_3_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.l T4_3.l T5_11.r suffix1034 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.l T4_3.l T5_11.r ([1873505647615106086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_11_3_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.l T4_3.r T5_11.l suffix1035 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.l T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_11_3_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.l T4_3.r T5_11.r suffix1035 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.l.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.l T4_3.r T5_11.r ([2305851194746812914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_11_3_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.r T4_3.l T5_11.l suffix1036 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.r T4_3.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_11_3_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.r T4_3.l T5_11.r suffix1036 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.r T4_3.l T5_11.r ([2233793002933275710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_11_3_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.r T4_3.r T5_11.l suffix1037 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.l T3_11.r T4_3.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_11_3_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.r T4_3.r T5_11.r suffix1037 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_11.r.v).add T4_3.r.v).add T5_11.r.v) T1_11.r T2_6.l T3_11.r T4_3.r T5_11.r ([2476987339920395026] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_11_3_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.l T4_3.l T5_11.l suffix1038 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.l T4_3.l T5_11.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_11_3_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.l T4_3.l T5_11.r suffix1041 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.l.v).add T5_11.r.v) T1_11.r T2_6.r T3_11.l T4_3.l T5_11.r ([0, 995304123996957610, 5, 1549246345005034510, 1315059336527494950, 518213023284104162, 248568757713116822, 1179951484538326254, 914573341145759742, 5, 5, 1919979666161016646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_11_3_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.l suffix1053 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_11.l.v).add T4_3.r.v).add T5_11.l.v) T1_11.r T2_6.r T3_11.l T4_3.r T5_11.l ([0, 1648325665996433434, 1297045195579434986, 1774426593102898434, 17, 17, 13, 2423103724154307102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_11_3_11_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.l suffix1062 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.l ([1468181904658573642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_11_3_11_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.r suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.r ([1468735921472936826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_11_3_11_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.l suffix1064 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.l ([2017620870504678930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_11_3_11_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.r suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.r ([2234576067111499730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_11_3_11_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.l suffix1066 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.l ([1900526952865532530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_11_3_11_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.r suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.r ([1864498182038904078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_11_3_11_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.l suffix1068 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_11_3_11_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.r suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.r ([2549044917721438778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_11_3_11_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.l suffix1070 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.l ([0, 13, 4855434168183862, 1103390231545284546, 653206354681776338, 17, 418843379944320158, 17, 1094382920688077210, 13, 5330182140800102, 689059306135791770, 22746696326285858, 13, 4661927877586334, 1139418967742974266, 617001626248391346, 13, 13, 5, 13, 653356196103957742, 1612296963060213818, 1279030926324877706, 13, 13, 554848751132244378, 13, 13, 1279030856587389202, 860451410378492618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_11_3_11_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.r suffix1101 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.r ([0, 5, 5, 5, 5, 5, 779632213142190946, 5, 5, 5, 204125819751439218, 5, 5576283724324518, 5, 5022259748666702, 5, 5, 5, 5, 5, 5, 5, 5, 5, 807608375222213806, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_11_3_11_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.l suffix1127 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.l ([0, 1729390245111637154, 1702975290438526250, 2477954473454953038, 17, 1819462023052887586, 2612341294317773454, 1369102480887637338, 1180452485490050530, 2107692433682571654, 2162632311183557286, 1684354205154543266, 1423145478981371650, 17, 2305929617227612870, 2080671308271846070, 2171807069996516318, 2973812150039560382, 17, 2296843884453012594, 3207229809962737830, 1657333235038217102, 1649293194284958826, 2603563338573651974, 2703552415270584518, 1981592020936476058, 1819462675795264914, 2765217944289870182, 2999879801208143974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_11_3_11_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.r suffix1156 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.r ([0, 5, 1883444292887938842, 5, 1397781253755606866, 5, 2262656516049077290, 1388013390023239730, 1623435674390821250, 2397184005680710762, 2515288545393612266, 5, 5, 5, 3262446622483686014, 5, 5, 2794670490051629782, 5, 1965120715292374874, 5, 3055333945031742158, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_11_3_11_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.l suffix1179 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.l ([0, 17, 17, 17, 562958455571410294, 17, 1148426029508152050, 17, 17, 1031332885528620334, 1675347220328573490, 17, 13, 671177079628131926, 17, 1315059550392511322, 1139419164136771078, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_11_3_11_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.r suffix1197 = some suffix1230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.l T5_11.r.r ([0, 337778483555143502, 5, 1103389905252666374, 5, 17, 1, 17, 1148425527922319214, 40883998306938878, 357274362061545470, 544943851863207342, 419972785243168758, 526929512389029830, 1, 1179950994878950670, 860678944927498238, 5, 5, 1333073975907343702, 5, 1040339964339285998, 5, 1792440587175652542, 5, 536913215365185534, 5, 743340227871358806, 5, 905733257878343678, 1, 1396124128726601350, 1478476858483130366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1230
  | decide +kernel

theorem ok_root_11_3_11_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.l suffix1230 = some suffix1241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.l ([0, 17, 1765418783690205218, 17, 17, 17, 2134714184878065530, 17, 3098483943119897262, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1241
  | decide +kernel

theorem ok_root_11_3_11_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.r suffix1241 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_6.r.r.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.l T2_6.r.r T3_11.l.r T4_3.r.r T5_11.r.r ([0, 1963576863403673650, 2117978352249321818, 17, 2215874546849876754, 1513217115213728114, 1640658501837994738, 2585451242811573458, 2694843114946864738, 1891519242510281226, 1711374794669137238, 17, 2973120582995453762, 2639389572417255250, 5, 3563365397180097190, 17, 3099292393971653378, 2134714272063281458, 2371165067333868050, 3464198390476604110, 3501796405335495970, 2843, 2658221259514453262, 3652426027329864850, 4167334899617461714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_11_3_11_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.l suffix1267 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.l ([2080970890409318570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_11_3_11_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.r suffix1268 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.l T5_11.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_11_3_11_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.l suffix1269 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.l ([2918490888190079814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_11_3_11_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.r suffix1270 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.l T4_3.r.r T5_11.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_11_3_11_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.l suffix1271 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.l ([2431952035068889754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_11_3_11_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.r suffix1272 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.l T5_11.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_11_3_11_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.l suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_11_3_11_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.r suffix1273 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.l.v).add T3_11.l.r.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.l T3_11.l.r T4_3.r.r T5_11.r.r ([3464322239137061162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_11_3_11_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.l suffix1274 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.l ([0, 13, 5, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_11_3_11_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.r suffix1279 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.l.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.l T5_11.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_11_3_11_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.l suffix1280 = some suffix1294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.l.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.l ([0, 5, 3324157515751084470, 13, 2469779883673342422, 1, 3298792662505832454, 2531031647628305334, 2792935455661560686, 3342285566508679174, 3617915054547632134, 13, 13, 4123259187923935238] ++ tail) = some tail from by
      intro tail
      rfl) suffix1294
  | decide +kernel

theorem ok_root_11_3_11_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.r suffix1294 = some suffix1304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_6.r.r.v).add T3_11.l.l.v).add T4_3.r.r.v).add T5_11.r.r.v) T1_11.r.r T2_6.r.r T3_11.l.l T4_3.r.r T5_11.r.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1304
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_06
