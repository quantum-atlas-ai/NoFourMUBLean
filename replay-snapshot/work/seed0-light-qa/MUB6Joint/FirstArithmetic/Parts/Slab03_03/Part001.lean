import MUB6Joint.FirstArithmetic.Parts.Slab03_03.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix1482 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_3_11_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.l T4_11.l T5_5.l suffix1484 = some suffix1485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.l T4_11.l T5_5.l ([2110994877169044782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1485
  | decide +kernel

theorem ok_root_3_11_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.l T4_11.l T5_5.r suffix1485 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.l T4_11.l T5_5.r ([1363718907521682902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_3_11_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.l T4_11.r T5_5.l suffix1486 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.l T4_11.r T5_5.l ([1984595175058828750] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_3_11_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.l T4_11.r T5_5.r suffix1487 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.l T4_11.r T5_5.r ([530456657521684230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_3_11_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.r T4_11.l T5_5.l suffix1488 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.r T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_3_11_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.r T4_11.l T5_5.r suffix1488 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.r T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_3_11_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.r T4_11.r T5_5.l suffix1488 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.l T3_3.r T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_3_11_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.r T4_11.r T5_5.r suffix1488 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.l T3_3.r T4_11.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_3_11_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.l T4_11.l T5_5.l suffix1488 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.l T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_3_11_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.l T4_11.l T5_5.r suffix1488 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.l T4_11.l T5_5.r ([1759371595477855010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_3_11_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.l T4_11.r T5_5.l suffix1489 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.l T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_3_11_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.l T4_11.r T5_5.r suffix1489 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.l T4_11.r T5_5.r ([1389680988394752914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_3_11_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.r T4_11.l T5_5.l suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.r T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_3_11_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.r T4_11.l T5_5.r suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.r T4_11.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_3_11_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.r T4_11.r T5_5.l suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.l T2_3.r T3_3.r T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_3_11_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.r T4_11.r T5_5.r suffix1490 = some suffix1490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.l T2_3.r T3_3.r T4_11.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1490
  | decide +kernel

theorem ok_root_3_11_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.l T4_11.l T5_5.l suffix1490 = some suffix1493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.l T4_11.l T5_5.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1493
  | decide +kernel

theorem ok_root_3_11_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.l T4_11.l T5_5.r suffix1493 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.l T4_11.l T5_5.r ([0, 1994187245779639686, 1152516063993945566, 2201300284008300046, 1292136826567401022, 1651826207090723942, 9, 13, 2183373313853877430, 1382269665842089078, 2417490349070900414, 1535462881477786678, 1832022723930852162, 9, 1985075116179139258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_3_11_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.l T4_11.r T5_5.l suffix1508 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.l T4_11.r T5_5.l ([0, 9, 2606065337787891294, 9, 2426122855379570174, 2804302491092766070, 2803827287321464550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_3_11_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.l T4_11.r T5_5.r suffix1515 = some suffix1746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.l T4_11.r T5_5.r ([0, 1705956895397793334, 297017093265243934, 1070835093218725838, 8012292559367590, 1894897304226766630, 350849723927633846, 1371815720182996990, 7515760344714742, 9, 1151874069463092502, 1642137040044330462, 7727157297696422, 2164554747142655350, 1142616757082389926, 1767446718109396782, 403094153373158822, 1931215594927279454, 558392434779975062, 1399790632739434198, 8337193900559582, 0, 9, 2318393900089662926, 2831166119959436846, 2048072459525463766, 3065248082473467414, 2471186850643975742, 3055941867595587318, 2245707939669090086, 9, 9, 2434893736942845438, 9, 2741024484516847062, 3181761130646019654, 2623588035555892958, 9, 2498774804170964102, 2984525452046241062, 2282601927568006462, 3173536328403762446, 2651633755387034886, 3191321959775272374, 815, 9, 9, 2615327383222529198, 9, 2876378261431884942, 9, 815, 0, 1247215102420065646, 90071791992707850, 513119807810313806, 21, 1570753082399136910, 13, 1061639865700982054, 8030779234130546, 1787154407474150758, 540185661110639570, 1210632426116882094, 8365012775648122, 13, 13, 1525114982990192110, 530048164896914154, 1508704604182453138, 594474074194761970, 936747383105928130, 8865304047519898, 1553565370093149206, 387309230186871050, 792466078537096406, 8514048963188882, 2003625599621274570, 873697499583207842, 1490312067843873918, 45035237323983210, 2102441514222607414, 747465593338436034, 1561913162692115790, 62522626459441514, 0, 2749811029827305278, 1606425087241134078, 1, 1114890463448436734, 3001414938591272958, 1884874723725328382, 1, 1451755009523490814, 2956651183014628982, 2182349243326291790, 1, 1776374349244403710, 3217279840169107302, 2397801312932061182, 1, 2054731626777100286, 2948302943412473342, 815, 2866850778429788062, 815, 3226954838119083742, 783, 3154184563246657534, 783, 9, 815, 3127620035634179726, 789688905375485950, 3370727055876795926, 815, 3482525303700074422, 815, 0, 8118301247495622, 21, 21, 21, 385633909599346078, 21, 6601191090715870, 21, 386038528658104230, 21, 21, 21, 1069626898621390310, 7138027508693682, 501364105778552286, 21, 815, 21, 21, 21, 783, 7796738439456802, 783, 21, 815, 8117576187799730, 815, 21, 815, 7586044196595898, 815, 21, 9, 1363666010705152986, 1876490831039278350, 233165979140705566, 2748993499984009754, 0, 9, 13, 1975553517280869782, 719467629106617350, 13, 13, 2110116741165465134, 13, 13, 9, 13, 13, 13, 13, 9, 1355450983807556202, 2183087844557679602, 396316556928273058, 2561205911914634186, 13, 1826376641528846370, 935609625096337906, 9, 9, 1633759341260999314, 9, 13, 9, 13, 0, 2614290079901003334, 2397396211449933822, 2847791727908880214, 2630735024773869566, 9, 2650071838991945294, 9, 3028330811340803510, 2991198250676834238, 9, 3378367012423077470, 0, 1398662194506088254, 115453116086848466, 663669612970618862, 21, 1749160268485352998, 700217380630952730, 1297960279574015526, 186129724636343018, 2217824367521582574, 997613284709641262, 1703407389993660390, 420404865267403778, 2388205222172270166, 13, 2054081231348739662, 960269472971180874, 839994984906640082, 8047743559567802, 286061310299811830, 21, 815, 1115, 815, 7085117127998058, 9, 566076960285780786, 1992212819250408886, 6521836354054714, 2640784448955108590, 1235996201960696362, 2242862979053899502, 563943909712202210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1746
  | decide +kernel

theorem ok_root_3_11_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.r T4_11.l T5_5.l suffix1746 = some suffix1747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.r T4_11.l T5_5.l ([4513728045022812674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1747
  | decide +kernel

theorem ok_root_3_11_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.r T4_11.l T5_5.r suffix1747 = some suffix1753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.r T4_11.l T5_5.r ([0, 13, 2858667590124092614, 2039435383858535138, 2858170645228858234, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1753
  | decide +kernel

theorem ok_root_3_11_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.r T4_11.r T5_5.l suffix1753 = some suffix1756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.l T3_3.r T4_11.r T5_5.l ([0, 3326210200889515518, 3563651884551090174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1756
  | decide +kernel

theorem ok_root_3_11_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.r T4_11.r T5_5.r suffix1756 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.l T3_3.r T4_11.r T5_5.r ([0, 2362651850588561158, 1309117831261986126, 1929092649504374782, 438920641446952382, 13, 1131639354898639894, 0, 3308073434474356438, 2605758372800109926, 3325630547882942390, 2461247523914784278, 13, 3388214870531907262, 13, 3379875830137544246, 13, 3460456975752945446, 2839154351350488870, 13, 3407380847945817494, 2858382026464042334, 3483555039287967358, 1119, 3690650687235956270, 2956854434446974078, 3825169458159165222, 2884286856185257254, 9, 3101180496131308822, 3555322327896825302, 3091698496831921694, 3744438718715846070, 13, 3932965517899792054, 3352160174566547006, 0, 13, 13, 1479797383842765910, 13, 13, 13, 13, 13, 13, 1876945089201183562, 728923430207912154, 1390270740221139898, 197111646656018570, 13, 13, 1812826347848866562, 844895519397754986, 2281992235845164046, 13, 1921203051948088406, 791116206056241402, 13, 13, 13, 13, 0, 3225944408834973694, 2217411312982433590, 1, 1838163536657031158, 3450495822091788246, 2496102412591308326, 2270086888805441126, 3482293388517621758, 2658240880267427806, 2369095711075213310, 2846934668362882694, 2621103630644370974, 3617968188316762110, 783, 3432480396951982078, 783, 3887362294279233534, 2766300797770669646, 3625405608184545118, 2458974070055140974, 3725764282517806862, 815, 3769810692884213758, 2675260882523631614, 4148157716139384830, 3216106692131757742, 17, 2837276069085678934, 0, 1051418986912406662, 124055696488110570, 600364133464595566, 21, 1523777978532862938, 13, 1216904283732696002, 348232923776694666, 1541862745182805198, 13, 1162834699422170302, 186112132995254810, 13, 13, 1630822032785357826, 13, 783, 7322385339418658, 783, 6723839104526290, 1451861122016983802, 430036588643997738, 1014154339831102162, 6064836854392802, 815, 241070121786837170, 815, 6196494354524234, 1937774892380986186, 915985543413553298, 1567586920191609650, 482949486517553242, 3370613837173627982, 2236094369931204970, 3179549675401944254, 1559054710278633770, 2803538317626526798, 0, 13, 13, 13, 13, 13, 2533164835219700902, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2702414781521645270, 0, 13, 13, 1747845253740743934, 780143080733198970, 13, 13, 13, 13, 13, 2314876593921912118, 13, 1115, 961109500005419306, 1729558176255749278, 410839115473103082, 2450723454623562642, 13, 2170743659771087690, 1076940851832719554, 2865063415331917022, 13, 2504009876722478134, 1243459688224164194, 13, 13, 2639117702854773506, 13, 3662464432049150922, 13, 3053448602184362594, 2053703001006000058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_3_11_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.l T4_11.l T5_5.l suffix1934 = some suffix1934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.l T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1934
  | decide +kernel

theorem ok_root_3_11_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.l T4_11.l T5_5.r suffix1934 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.l T4_11.l T5_5.r ([1858345294293469754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_3_11_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.l T4_11.r T5_5.l suffix1935 = some suffix1935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.l T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1935
  | decide +kernel

theorem ok_root_3_11_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.l T4_11.r T5_5.r suffix1935 = some suffix1945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.l T4_11.r T5_5.r ([0, 9, 1150928798701587598, 13, 1289617184407948318, 9, 1353766265707432778, 2029288858144614938, 9, 1343721952235866778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1945
  | decide +kernel

theorem ok_root_3_11_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.r T4_11.l T5_5.l suffix1945 = some suffix1945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.r T4_11.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1945
  | decide +kernel

theorem ok_root_3_11_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.r T4_11.l T5_5.r suffix1945 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.r T4_11.l T5_5.r ([2200276342331820074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_3_11_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.r T4_11.r T5_5.l suffix1946 = some suffix1946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.l.v) T1_3.r T2_3.r T3_3.r T4_11.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1946
  | decide +kernel

theorem ok_root_3_11_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.r T4_11.r T5_5.r suffix1946 = some suffix1950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_5.r.v) T1_3.r T2_3.r T3_3.r T4_11.r T5_5.r ([0, 2388776968337025170, 1964053219682879578, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1950
  | decide +kernel

theorem ok_root_3_11_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add T4_11.v).add T5_5.v) T1_3 T2_3 T3_3 T4_11 T5_5 suffix1483 = some suffix1950 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_3 T3_3 T4_11 T5_5 suffix1484 = some suffix1950
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1490)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1488)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1488)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1486)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1485)
            · exact ok_root_3_11_5_b0
            · exact ok_root_3_11_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1487)
            · exact ok_root_3_11_5_b2
            · exact ok_root_3_11_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1488)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1488)
            · exact ok_root_3_11_5_b4
            · exact ok_root_3_11_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1488)
            · exact ok_root_3_11_5_b6
            · exact ok_root_3_11_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1490)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1489)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1488)
            · exact ok_root_3_11_5_b8
            · exact ok_root_3_11_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1489)
            · exact ok_root_3_11_5_b10
            · exact ok_root_3_11_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1490)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1490)
            · exact ok_root_3_11_5_b12
            · exact ok_root_3_11_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1490)
            · exact ok_root_3_11_5_b14
            · exact ok_root_3_11_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1934)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1746)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1508)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1493)
            · exact ok_root_3_11_5_b16
            · exact ok_root_3_11_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1515)
            · exact ok_root_3_11_5_b18
            · exact ok_root_3_11_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1747)
            · exact ok_root_3_11_5_b20
            · exact ok_root_3_11_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1756)
            · exact ok_root_3_11_5_b22
            · exact ok_root_3_11_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1945)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1935)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1934)
            · exact ok_root_3_11_5_b24
            · exact ok_root_3_11_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1935)
            · exact ok_root_3_11_5_b26
            · exact ok_root_3_11_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1946)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1945)
            · exact ok_root_3_11_5_b28
            · exact ok_root_3_11_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1946)
            · exact ok_root_3_11_5_b30
            · exact ok_root_3_11_5_b31

theorem ok_root_3_11_6 : run_root_3_11 T5_6 suffix1950 = some suffix2023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_6 ([0, 8400119079742510, 7709094070422234, 13, 322425184233793890, 13, 215284373201348762, 0, 21, 21, 8091999203638034, 21, 8145058294811482, 21, 13, 6979345295690210, 8399286733269442, 21, 8250165770438874, 7471183928748162, 8391159887792490, 21, 21, 260109263666087890, 7656730685105450, 7058295552821178, 21, 7348377820251746, 1246252446818518402, 0, 13, 197058869871933314, 7005485380953986, 348479214499300906, 943930730006218306, 141357611347093026, 6724190994826418, 13, 13, 1209863008975939170, 0, 13, 13, 142158054046239290, 13, 13, 13, 13, 791516426390333578, 7243484732573770, 21, 1182674285821511354, 13, 465766317051061898, 6636513088275462, 1078519747960465290, 484027006308009002, 13, 13, 1433486082723177930, 13, 70091665061020566, 1866948750671790742, 0, 13, 13, 1077424636279022866, 13, 13, 13, 13, 13, 430001403603267942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2023
  | decide +kernel

theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix2023 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix2024 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix2024 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix2024 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix2024 = some suffix2024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2024
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix1482 = some suffix2024 := by
  have h12 : allH [] run_root_3_11 suffix2024 = some suffix2024 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix1363 = some suffix2024 := by
  have h12 : allH [] run_root_3 suffix2024 = some suffix2024 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix2024 = some suffix2044 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 773133591110651902, 0, 0, 0, 5, 2992758847535323034, 3118612899312966546, 3226611217896315762, 5, 3154598076811844018, 0, 0, 3001731111635129954, 5, 0, 0, 3949664937844381690, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2044
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2044 = some suffix2088 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([151748653139279870, 0, 2470324033539807338, 2812448166387914354, 2325743327523116434, 2956246213504015098, 0, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2973935784035358794, 0, 3289354694748542786, 3225979235550107274, 0, 2866491473711338850, 2551019971492713610, 5, 5, 5, 3001089306124097378, 5, 0, 3226674144632377830, 2992284989061689654, 3244389196193863226, 3226409990805788034, 3190099972246738330, 3172120693886162178, 0, 3208536562266542646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2088
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2088 = some suffix2099 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2305851444072880322, 0, 1775280269541439466, 257716729194412234, 0, 2035635199468595354, 2216773770956371322, 0, 0, 2964458600090572082, 2559604756687950734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2099
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2099 = some suffix2114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1945563129586608458, 1513217071694186898, 1423145856162056810, 725087424684157530, 0, 4968872271522474, 5567033443895234, 0, 1181548388698346858, 1595422157487588286, 1821217865912062478, 0, 5030582759778722, 0, 292908759471172162] ++ tail) = some tail from by
      intro tail
      rfl) suffix2114
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2114 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1270023228464769378, 806152080739207634, 85576947553553162, 4810680543152754, 0, 5685720536925810, 5949374582950410, 6688388948166042, 7136435381675570, 1596706000806854662, 1641785934604337158, 2560897584181846022, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2127 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([21, 6696836323207026, 6978105422390938, 2065414028936151046, 2308643150955642886, 1, 0, 2369038095652356102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2135 = some suffix2150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1, 1, 3509062559925793478, 0, 1, 0, 1, 1, 2308906893998428166, 2453004489682800646, 2999562812394567290, 0, 0, 1894400037799064030, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2150
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2150 = some suffix2178 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([4906711775022830, 2828266634690002446, 1964313403175775974, 1896015018447806534, 3709578785577181190, 2903610853762445526, 3707250076372957114, 3880363700514279814, 0, 9, 2705346753892184302, 4206601548211419206, 0, 9, 0, 9, 9, 1750038532761057154, 1965982616456353594, 9, 9, 9, 2864296228339771914, 0, 1462063423694244902, 0, 1668938589455198970, 1911763473297050226] ++ tail) = some tail from by
      intro tail
      rfl) suffix2178
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_3.v).add T2_3.v) T1_3 T2_3 L3 L4 L5 suffix0 = some suffix2178 := by
  have h12 : allH [] run_root suffix2178 = some suffix2178 := rfl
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


end MUB6Joint.Seed0Native.Slab03_03
