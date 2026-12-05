import MUB6Joint.FirstArithmetic.Parts.Slab02_11.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix539 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix539 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([0, 21, 7707638421604994, 8300815793257154, 8150930862828482, 8783128314297614, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 8099227074074946, 7914174524577826, 8081180049054298, 7922464213760458, 8152339008509802, 8002608337130882, 21, 21, 285500378974160078, 7993108213675474, 7812813957982986, 0, 8212546245765978, 13, 17, 21, 8554344944450066] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_2_4_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_11.l suffix576 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_11.l ([0, 21, 21, 7575911187676010, 7584835789978670, 21, 7223818669316978, 7109589383625846, 21, 7698747411508310, 21, 7355399446535318] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_4_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_11.r suffix588 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.l T4_4.l T5_11.r ([0, 7021799694319102] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_4_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_11.l suffix590 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_11.l ([0, 8248493499562954, 485454252189490206, 323055792112532710, 8283077221866622, 8459015775640990, 8044925979147430, 8124004434738734] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_2_4_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_11.r suffix598 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.l T4_4.r T5_11.r ([476833514092190782] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_2_4_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_11.l suffix599 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_11.l ([1050298348927450142] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_2_4_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_11.r suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.r T4_4.l T5_11.r ([5276188389621350] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_2_4_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_11.l suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_11.l ([485575324336126882] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_2_4_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_11.r suffix602 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.l T3_2.r T4_4.r T5_11.r ([1993265052525616598] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_2_4_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_11.l suffix603 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_11.l ([8238891809835866] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_2_4_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_11.r suffix604 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.l T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_2_4_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_11.l suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_11.l ([126096543533005998] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_4_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_11.r suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.l T4_4.r T5_11.r ([684498770673445998] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_4_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_11.l suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_4_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_11.r suffix606 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.r T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_4_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_11.l suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_11.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_2_4_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_11.r suffix607 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.l T2_11.r T3_2.r T4_4.r T5_11.r ([1840877140366240562] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_4_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_11.l suffix608 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_11.l ([0, 21, 21, 7549737925200522, 7558696950082362, 21, 21, 7232941448034874, 7127551280446234, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7602909628353090, 21, 21, 21, 0, 21, 21, 21, 7664688068627322, 21, 21, 21, 6837512289823530, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7898210078853610, 21, 21, 21, 7181088541944114, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_2_4_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_11.r suffix673 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.l T4_4.l T5_11.r ([0, 21, 7602926082788406, 21, 7031034355879006, 6996231459794558, 7716786290510902, 7320756273450054, 21, 7655973579967298, 7814835154595054, 21, 6618318733642846, 0, 21, 7532888624622918, 7898003153120398, 8258891521125838, 21, 6872963032837454, 7040053912661102, 7374558292364750, 21, 21, 7646915812281526, 7897775922072974, 21, 21, 7013288338844846, 7242149638737302, 21, 13, 8127140052028162, 8452878474726446, 21, 7058046318079030, 7348471621167738, 7647847534595026, 21, 21, 21, 8030065532226670, 21, 21, 7224807156165474, 7436097786752062, 7058337239846118, 7734653639314290, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 1, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7382956014259326] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_2_4_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_11.l suffix746 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_11.l ([0, 8187316454808106, 8328250916019026, 837324318407309450, 9, 7887888922073426, 7888060104243938, 999374139204564706, 1372909214119876754, 8178014121577234, 8318845725813762, 405321054852340314, 729553985403435858, 7931311603063474, 7984139356806106, 459345718067329378, 738586589658888978, 8240454196717658, 8390236378515834, 17, 1071652837813733226, 7976382914393786, 0, 161741463283218466, 701918293214734738, 1967534774686827866, 2057422100819977994, 628914407186888346, 349999504889436354, 2345343995485352678, 2372304226512999778, 8082030024403514, 8275758386932626, 1089746083333093178, 1364184305884555466, 7302992331512210, 7443969884715826, 1390650831379887538, 1363866985111984074, 162129230730421562, 378302124101887810, 1887007234800951926, 1958950530925593762, 8338143446536606, 8523290120234090, 2300669429927784454, 2319088847275655422, 8346467284609090, 8513807422564762, 1116891505699865826, 1211467222084413106, 7690759577462554, 683, 1008804754219208910, 683, 864689093470908966, 1080862072406324362, 8178392413907378, 8328071713589906, 17, 17, 7949436733769938, 0, 21, 7905988223093798, 198156185024596410, 414329207303736130, 21, 683, 350371613545330882, 8546830744640378, 21, 21, 8564878988733282, 8776225307036894, 21, 21, 7803154443279122, 7948560107683014, 21, 21, 17, 513409104226265298, 21, 683, 8741325456291138, 683, 21, 21, 17, 8891365347330730, 21, 21, 8090071561971834, 683, 495393048536446378, 0, 17, 17, 17, 2327873653628204226, 2318963490065839858, 3381689852527719626, 17, 17, 17, 17, 1679381051840919386, 1562744891912296898, 17, 3210877749035562554, 17, 17, 17, 2157221705707286870, 2139207564434015214, 17, 17, 17, 17, 17, 1418630903519749146, 683, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_2_4_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_11.r suffix871 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.l T4_4.r T5_11.r ([0, 710590794258238362, 539123888642432022, 1363001239963208750, 1840887965928225202, 8574069258268014, 1337144334250306442, 8116140306972054, 368501012818628470, 1346221047551343622, 1958271183064075318, 278668048085756618, 1151961703976528690, 9, 0, 1098111872170945122, 1399800219106732746, 9, 687, 1381350242194524906, 2399251194924926786, 2435262485656782954, 8583853042101494, 485947821239536934, 1589206026297780674, 1769270889504795218, 683, 8135003106299534, 687, 1850045068130880082, 756481269979203802, 1166106311181806026, 2066790545478231682, 9, 687, 1071187800228612402, 2363799323682440314, 2408676938741745290, 8777938872142586, 180143577321413654, 1355582495774074930, 1571605709879388490, 683, 687, 683, 687, 0, 1678666965257907002, 945253341860441334, 674720515891277342, 1152154818590625182, 2012183545298152130, 1481243772679522898, 1480953561739610650, 1778182160664201874, 2462649705396201434, 594474674135227526, 1778630482235476466, 53937380424293798, 765382684188564822, 1841513648172296618, 2030594403647932994, 2822888717254702290, 2165147834882853106, 8592185949809634, 189105984119541206, 17, 17, 0, 8134858100321582, 8451714589453894, 810479003279404026, 1166113926159313974, 683, 7734369718447694, 683, 954215538448813358, 7883938061905238, 8134781021179438, 99077156346170918, 468372497379151478, 7294188007935326, 7531845434388022, 35897161555013630, 62652002683015166, 8276064121228218, 8557736313740478, 720574798468901394, 954762034691574530, 683, 683, 683, 567452316456151914, 21, 8214375706930414, 144113874836311002, 450358735144909950, 21, 7673098620259534, 683, 683, 0, 8891724870094718, 1445257981168520262, 8143593694490510, 278693942727593982, 1336968910605348118, 1625190585153015014, 1, 819653388430233206, 7848659049344798, 495120995395022846, 900541899085320110, 8945004484034014, 1193452831945694106, 8267353683926446, 8768996749328134, 945754753614318654, 1310484733507796102, 8513618652593614, 747596353299487966, 7941550970555814, 8302370828738198, 225178616287010374, 684545829600058950, 0, 2129769407581538594, 2201721568762022354, 9, 2336758424335747250, 2363674752451078586, 3192363077029734050, 3066165770957940706, 17, 17, 17, 9, 1724699217851620178, 1895634204652678130, 3021480832426526730, 2904246886878193962, 17, 17, 17, 9, 2166229393740138026, 2220167207757662210, 17, 17, 17, 17, 17, 17, 683, 1634804552020134418, 17, 17, 0, 2408666957237897810, 17, 2030654558960675886, 2147704374965341246, 2841126389638490594, 17, 2292040178331117866, 2364001058295269858, 17, 17, 17, 1778919920249391890, 1932042427679427514, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_2_4_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_11.l suffix1044 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_11.l ([0, 21, 6652202185054690, 6274158928845610, 21, 21, 21, 21, 21, 0, 21, 21, 21, 5522016136198866, 21, 1067535350231988546, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6010929811642418, 21, 21, 589978572894959306, 21, 21, 21, 21, 21, 21, 21, 40557456840980514, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_2_4_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_11.r suffix1085 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.r T4_4.l T5_11.r ([0, 5755739355196526, 5452570171395614, 5825832626478358, 113521166101520382, 17, 17, 1693360393901317294, 6634412321008838, 6511386933718670, 17, 355992936635744254, 5861589092289370, 5488193007119606, 0, 21, 5940328601783678, 691, 5957988593614350, 17, 17, 950266026786781866, 851187066501667918, 21, 21, 6124505574280390, 6344587944226246, 21, 21, 4747411028942086, 4949926961643062, 21, 6178274352827422, 691, 691, 21, 4775130797100062, 635014852267038826, 691, 21, 21, 6432884477184810, 691, 21, 21, 5196690620431082, 691, 0, 6239584365268590, 6661998206848910, 6459687225208806, 511522603511394302, 17, 77369087711768574, 589978605270572782, 807004830960754686, 6485557569932774, 6679028037840598, 25159807935533054, 5583700849315390, 5922478977371894, 5310781062143854, 213070271444709374, 6433592642768150, 6829691278356022, 663, 349666684112555582, 5021674456239422, 5426586331123334, 663, 663, 6644248222469366, 6925881869340078, 691, 7313166989127262, 5773246563626270, 6063689171635670, 691, 663, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 17, 950266053499640202, 923244644537588362, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 691, 663, 17, 17, 17, 17, 17, 17, 797144069543177162, 675, 17, 17, 17, 17, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 6766748952997454, 21, 5869178660122286, 6238751661723518, 21, 21, 6934321639779614, 7233551734099430, 21, 21, 6098418470489406, 6415249332391438, 21, 1, 21, 6573381614407102, 5337401949002658, 4607661134728750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_2_4_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.r T4_4.r T5_11.l suffix1264 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.l.v) T1_2.r T2_11.l T3_2.r T4_4.r T5_11.l ([0, 700373154308028842, 1993644431441393434, 7521610965514818, 7363255177427962, 1579694749571275138, 43455141440910286, 0, 1577968186316289506, 687, 2812561267468792898, 5, 636715572616231034, 683, 2055903281992955218, 687, 1369891676050421970, 5, 1200036087209128230, 979307417990853214, 2740864863868268550, 2867089047249588230, 5, 2072445315230724862, 3280205760398569478, 6634653863310674, 683, 1822314897514426414, 683, 1050374010128299170, 851916756829074962, 2451648493215805766, 2460497474205250142, 1895001436924670318, 1568209265586336794, 7584004349179778, 0, 21, 110229445180127474, 1335309359030204330, 683, 21, 509686259157826362, 5, 1856847143629748306, 21, 21, 628199790903032322, 276998132955348030, 21, 1370519587740711154, 1226298829230307946, 21, 683, 556829318760625030, 683, 21, 5503703842363730, 1613943404981384150, 1469661155411621178, 21, 21, 7222824120293242, 683, 21, 21, 735679467485132426, 366199588677220466, 1035357982944129662, 0, 2668867145818961082, 2696011879800632858, 3808866965359948678, 5, 2173426725726189258, 2119524172760610930, 13, 3335865507495351746, 2469828595330054074, 13, 2633502991021060102, 2697001938590888030, 3809311962961481734, 3028627574528930246, 3952410812311425030, 1804954257795838518, 683, 3417454081327435782, 3746832201946132486, 2353087132970513166, 2307998299799417954, 3691218870581850438, 474444897324103482, 2434345328548246230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_2_4_11_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l suffix1359 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l ([0, 2064479436673121566, 1460768049912085862, 1406971127208607502, 2488292159183125694, 1883582875895332142, 1794052740033280730, 1785291942213450926, 2857464917982705770, 2848704240958404986, 2297738776664865482, 5, 951888062676204862, 754002408710864814, 2253982186065623666, 2299326105019890682, 1640142523869428586, 1577162506000923878, 2622564683462212242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_2_4_11_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r ([1623189250654100854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_2_4_11_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l suffix1379 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l ([2326787743658490170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_2_4_11_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r suffix1380 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r ([2641793830695959162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_2_4_11_b23_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l suffix1381 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l ([2162138430476122706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_2_4_11_b23_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r ([2621101065923157198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_2_4_11_b23_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l suffix1383 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_2_4_11_b23_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r ([3590653927617460850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_2_4_11_b23_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l suffix1384 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l ([7240006192021166] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_2_4_11_b23_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r suffix1385 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r ([772720249965805566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_2_4_11_b23_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l suffix1386 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l ([1930918345268018058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_2_4_11_b23_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r suffix1387 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r ([2426296805851872638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_2_4_11_b23_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l suffix1388 = some suffix1389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l ([1424197882013023398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1389
  | decide +kernel

theorem ok_root_2_4_11_b23_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r suffix1389 = some suffix1390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r ([1829125851870920614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1390
  | decide +kernel

theorem ok_root_2_4_11_b23_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l suffix1390 = some suffix1391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l ([2749210084209424850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1391
  | decide +kernel

theorem ok_root_2_4_11_b23_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r suffix1391 = some suffix1392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.l T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r ([3082406087353629586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1392
  | decide +kernel

theorem ok_root_2_4_11_b23_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l suffix1392 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.l ([0, 687, 691, 2929822145968076186, 2857967111026055042, 2171444860328867786, 691, 3171916611795809610, 3316111058581583474, 687, 687, 687, 687, 1252683839331891802, 691, 2514364300374570866, 687, 691, 691, 3119651728916156422, 2488664558533075710, 691, 691, 3473763984409096366, 691, 683, 687, 683, 687, 691, 691, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_2_4_11_b23_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r suffix1425 = some suffix1457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.l T5_11.r.r ([0, 663, 2020491695675976618, 2795092792721565874, 663, 663, 3483043448557017058, 3235873509510043922, 671, 971443184848736054, 687, 2309064586879642442, 691, 663, 679, 671, 663, 1912749224124566138, 2740795648661657146, 2813547683076032506, 663, 663, 691, 663, 691, 350550287197388534, 687, 671, 691, 663, 691, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1457
  | decide +kernel

theorem ok_root_2_4_11_b23_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l suffix1457 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.l ([0, 3727434079905944518, 3466251921725199826, 4158952450864182322, 3407827464418702666, 3182665487552345938, 3971006150617936854, 3673724903983527370, 3492252113096930578, 3654540037321651778, 4447745128269870114, 3908022963642036230, 3664806730810557174, 4051024957369053190, 4519548988809752582, 3620267181217452102, 3291284772381025346, 4232730118980866054, 3872292838488949526, 3888886025136631878, 4240386809172848942, 4294737765422649350, 4610209683909152942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_2_4_11_b23_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r suffix1480 = some suffix1498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.l T4_4.r.r T5_11.r.r ([0, 3934045405825201666, 9, 3038620934508136578, 3708908842281310146, 3416474341686171890, 4078591091357971994, 9, 3435088034161648938, 4285590712385467062, 3862445998897521970, 3111061777067320962, 3002975480499374050, 3592973067777123634, 4024522241989727282, 695, 4394177879449129742, 3970892540142044506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1498
  | decide +kernel

theorem ok_root_2_4_11_b23_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l suffix1498 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.l ([0, 2648122579096664090, 5, 1945622232600410378, 1918539147832654394, 2882916092936714226, 17, 2657130174176138378, 2693159168436229562, 5, 3787973355483689606, 17, 5, 1801446004906301170, 1792439002934597690, 2927873298798736358, 699, 17, 17, 3170539938957276482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_2_4_11_b23_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r suffix1518 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.l T5_11.r.r ([0, 2720180267179252042, 2873329110753475330, 3590069593898481418, 3842499896410110026, 17, 17, 3787664916215756674, 1873503211319335866, 1783431209569664566, 2982048060818848058, 3144388701337942762, 17, 17, 3170557088157923402, 3269706605326760298, 691, 663, 695, 663, 17, 17, 3778526283143304266, 3994699176481592586, 675, 663, 695, 663, 17, 17, 3215576055213110842, 675] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel

theorem ok_root_2_4_11_b23_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l suffix1550 = some suffix1557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.l ([0, 5, 4563405888831877174, 3851827862818517342, 4058940728821150278, 4609136248022192318, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1557
  | decide +kernel

theorem ok_root_2_4_11_b23_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r suffix1557 = some suffix1580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.l T3_2.r.r T4_4.r.r T5_11.r.r ([0, 4248276621405975850, 4491770093444740666, 4319757990119863786, 3824902647207425794, 4086401627152447570, 4465020552397976890, 4546402073154770546, 3941420033648883602, 5, 4608626774316421574, 4608978797838390118, 21, 4598638536738992606, 4607909764326495014, 4383261516929954614, 679, 4609303515057721934, 4609593940209120214, 4175220612161074094, 4472484583891268738, 4608370919570518590, 4608590937415373702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1580
  | decide +kernel

theorem ok_root_2_4_11_b23_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l suffix1580 = some suffix1613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.l ([0, 683, 687, 683, 687, 212307997639048486, 5256913927053110, 1793761572754029002, 687, 6563631813340550, 6783705635286630, 683, 687, 5555861404966366, 5762775426121430, 1041615999779994686, 753464650649042662, 683, 683, 683, 683, 683, 691, 683, 687, 21, 7004235293871302, 683, 683, 21, 6124205718777046, 683, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1613
  | decide +kernel

theorem ok_root_2_4_11_b23_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r suffix1613 = some suffix1646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.l T5_11.r.r ([0, 671, 367881413168353278, 671, 1597790248583245342, 671, 671, 671, 1713814113092935678, 7091740345478990, 1, 671, 935778429844844542, 6097224159989710, 222727617414246398, 853036809594511358, 1114817797355737086, 671, 7888988649049870, 671, 1161593026403044766, 671, 671, 671, 671, 7268298187591078, 7620321961143958, 671, 260846455765221374, 6379489686744518, 6740318134849214, 671, 671] ++ tail) = some tail from by
      intro tail
      rfl) suffix1646
  | decide +kernel

theorem ok_root_2_4_11_b23_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l suffix1646 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.l ([0, 2768368497292474314, 2750539220060133770, 3863099379388593442, 3547768747440961298, 2992325719897405202, 3091571976746039434, 3880071218614760666, 4069424643759404570, 2083768054017014386, 2075249037052353766, 3408147401338992450, 3408385101496989922, 2469881354364328226, 2479073271102642874, 3398124254351095514, 3461341774444419106, 683, 687, 4143088490687934622, 3701437106718786610, 687, 687, 4393956883061256198, 4610393607344312718, 683, 687, 3683940462591644390, 3467697852529788394, 703, 687, 3799428406454391502, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_2_4_11_b23_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r suffix1679 = some suffix1711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.l T4_4.r.r T5_11.r.r ([0, 2687537663349402218, 2660586726386690778, 3345098316008163402, 3290117241483295362, 3092346530090367810, 4006629584328603554, 3655498853780609234, 2174425724451908942, 2264542208564964646, 3192177710536149474, 3057078900059736698, 2506455508038827150, 2561088040943795894, 3556225229295999362, 3538554101265775298, 687, 2597959205492885930, 3426577075428214370, 3255378905915230138, 687, 671, 4313314790705689698, 3844971658165733042, 687, 1994969170346142822, 3201730907507746826, 3048494488795072826, 687, 671, 687, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix1711
  | decide +kernel

theorem ok_root_2_4_11_b23_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l suffix1711 = some suffix1737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.l ([0, 1216021222022708002, 1112394527236054142, 2279459771041970370, 2270390981696158210, 17, 2621135208572778762, 21, 274724704990633670, 1720986677163326114, 1612829857052359718, 13, 851186234926266770, 779128846819998458, 2126161823227967066, 699, 17, 2594078753453700626, 2576064513622923058, 21, 4791040186948886, 1234351911092615450, 959350815888243530, 17, 1972581721761011738, 1945560295585544498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1737
  | decide +kernel

theorem ok_root_2_4_11_b23_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r suffix1737 = some suffix1770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.l T5_11.r.r ([0, 923243368383585886, 842592115504955390, 2261427702374333346, 2270637039290416646, 17, 17, 2639114396705479194, 2666179871503285122, 202948757383839742, 428779962610208766, 1459724906986995270, 1406130414719500286, 17, 17, 2062653309780458490, 1981588327257595334, 675, 671, 699, 671, 17, 17, 2576064625061230658, 675, 5072755329084974, 5486394636291894, 699, 671, 17, 761114371000536446, 1882509995115297378, 1783430820299914246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1770
  | decide +kernel

theorem ok_root_2_4_11_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l suffix1770 = some suffix1791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.l ([0, 3216766778264778690, 5, 13, 2739384848773749146, 5, 13, 13, 3306839106557834118, 699, 4194707741928845606, 4410898081415950878, 3517712251442164930, 5, 2694283114569528786, 699, 3780314505720886070, 3879437669012239490, 2954876261215761842, 2990720314385626826, 3851584918404461714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1791
  | decide +kernel

theorem ok_root_2_4_11_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r suffix1791 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_2.r.r T2_11.l.r T3_2.r.r T4_4.r.r T5_11.r.r ([0, 3333983436082772234, 3527937114672986810, 4122720111737960186, 4339227041585903690, 3396325823442057282, 3509038855913208162, 4158159562291017642, 2757566372647869162, 2793947012850646110, 3528262450530678970, 3600619111240473058, 13, 2991212593793571594, 13, 13, 679, 679, 4609241216725152630, 4609619645655676226, 3661721868936672698, 679, 4419082854932149158, 4608396766474032322, 679, 671, 679, 679, 3062654677016377362, 3197709691358542282, 4004689635912431010, 4121972341745727226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_2_4_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_11.r.v) T1_2.r T2_11.l T3_2.r T4_4.r T5_11.r suffix1358 = some suffix1823 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.r T2_11.l T3_2.r T4_4.r T5_11.r suffix1359 = some suffix1823
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1392)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1384)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1381)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1378)
            · exact ok_root_2_4_11_b23_b0
            · exact ok_root_2_4_11_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1380)
            · exact ok_root_2_4_11_b23_b2
            · exact ok_root_2_4_11_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1382)
            · exact ok_root_2_4_11_b23_b4
            · exact ok_root_2_4_11_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1383)
            · exact ok_root_2_4_11_b23_b6
            · exact ok_root_2_4_11_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1388)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1385)
            · exact ok_root_2_4_11_b23_b8
            · exact ok_root_2_4_11_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1387)
            · exact ok_root_2_4_11_b23_b10
            · exact ok_root_2_4_11_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1390)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1389)
            · exact ok_root_2_4_11_b23_b12
            · exact ok_root_2_4_11_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1391)
            · exact ok_root_2_4_11_b23_b14
            · exact ok_root_2_4_11_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1580)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1498)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1457)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
            · exact ok_root_2_4_11_b23_b16
            · exact ok_root_2_4_11_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1480)
            · exact ok_root_2_4_11_b23_b18
            · exact ok_root_2_4_11_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1550)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1518)
            · exact ok_root_2_4_11_b23_b20
            · exact ok_root_2_4_11_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1557)
            · exact ok_root_2_4_11_b23_b22
            · exact ok_root_2_4_11_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1711)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1646)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1613)
            · exact ok_root_2_4_11_b23_b24
            · exact ok_root_2_4_11_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1679)
            · exact ok_root_2_4_11_b23_b26
            · exact ok_root_2_4_11_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1770)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1737)
            · exact ok_root_2_4_11_b23_b28
            · exact ok_root_2_4_11_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1791)
            · exact ok_root_2_4_11_b23_b30
            · exact ok_root_2_4_11_b23_b31


end MUB6Joint.Seed0Native.Slab02_11
