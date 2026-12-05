module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From768
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [768,1152)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From768

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_768_1152

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell768, cell768_ok⟩, ⟨cell769, cell769_ok⟩, ⟨cell770, cell770_ok⟩, ⟨cell771, cell771_ok⟩, ⟨cell772, cell772_ok⟩, ⟨cell773, cell773_ok⟩, ⟨cell774, cell774_ok⟩, ⟨cell775, cell775_ok⟩, ⟨cell776, cell776_ok⟩, ⟨cell777, cell777_ok⟩, ⟨cell778, cell778_ok⟩, ⟨cell779, cell779_ok⟩],
  #[⟨cell780, cell780_ok⟩, ⟨cell781, cell781_ok⟩, ⟨cell782, cell782_ok⟩, ⟨cell783, cell783_ok⟩, ⟨cell784, cell784_ok⟩, ⟨cell785, cell785_ok⟩, ⟨cell786, cell786_ok⟩, ⟨cell787, cell787_ok⟩, ⟨cell788, cell788_ok⟩, ⟨cell789, cell789_ok⟩, ⟨cell790, cell790_ok⟩, ⟨cell791, cell791_ok⟩],
  #[⟨cell792, cell792_ok⟩, ⟨cell793, cell793_ok⟩, ⟨cell794, cell794_ok⟩, ⟨cell795, cell795_ok⟩, ⟨cell796, cell796_ok⟩, ⟨cell797, cell797_ok⟩, ⟨cell798, cell798_ok⟩, ⟨cell799, cell799_ok⟩, ⟨cell800, cell800_ok⟩, ⟨cell801, cell801_ok⟩, ⟨cell802, cell802_ok⟩, ⟨cell803, cell803_ok⟩],
  #[⟨cell804, cell804_ok⟩, ⟨cell805, cell805_ok⟩, ⟨cell806, cell806_ok⟩, ⟨cell807, cell807_ok⟩, ⟨cell808, cell808_ok⟩, ⟨cell809, cell809_ok⟩, ⟨cell810, cell810_ok⟩, ⟨cell811, cell811_ok⟩, ⟨cell812, cell812_ok⟩, ⟨cell813, cell813_ok⟩, ⟨cell814, cell814_ok⟩, ⟨cell815, cell815_ok⟩],
  #[⟨cell816, cell816_ok⟩, ⟨cell817, cell817_ok⟩, ⟨cell818, cell818_ok⟩, ⟨cell819, cell819_ok⟩, ⟨cell820, cell820_ok⟩, ⟨cell821, cell821_ok⟩, ⟨cell822, cell822_ok⟩, ⟨cell823, cell823_ok⟩, ⟨cell824, cell824_ok⟩, ⟨cell825, cell825_ok⟩, ⟨cell826, cell826_ok⟩, ⟨cell827, cell827_ok⟩],
  #[⟨cell828, cell828_ok⟩, ⟨cell829, cell829_ok⟩, ⟨cell830, cell830_ok⟩, ⟨cell831, cell831_ok⟩, ⟨cell832, cell832_ok⟩, ⟨cell833, cell833_ok⟩, ⟨cell834, cell834_ok⟩, ⟨cell835, cell835_ok⟩, ⟨cell836, cell836_ok⟩, ⟨cell837, cell837_ok⟩, ⟨cell838, cell838_ok⟩, ⟨cell839, cell839_ok⟩],
  #[⟨cell840, cell840_ok⟩, ⟨cell841, cell841_ok⟩, ⟨cell842, cell842_ok⟩, ⟨cell843, cell843_ok⟩, ⟨cell844, cell844_ok⟩, ⟨cell845, cell845_ok⟩, ⟨cell846, cell846_ok⟩, ⟨cell847, cell847_ok⟩, ⟨cell848, cell848_ok⟩, ⟨cell849, cell849_ok⟩, ⟨cell850, cell850_ok⟩, ⟨cell851, cell851_ok⟩],
  #[⟨cell852, cell852_ok⟩, ⟨cell853, cell853_ok⟩, ⟨cell854, cell854_ok⟩, ⟨cell855, cell855_ok⟩, ⟨cell856, cell856_ok⟩, ⟨cell857, cell857_ok⟩, ⟨cell858, cell858_ok⟩, ⟨cell859, cell859_ok⟩, ⟨cell860, cell860_ok⟩, ⟨cell861, cell861_ok⟩, ⟨cell862, cell862_ok⟩, ⟨cell863, cell863_ok⟩],
  #[⟨cell864, cell864_ok⟩, ⟨cell865, cell865_ok⟩, ⟨cell866, cell866_ok⟩, ⟨cell867, cell867_ok⟩, ⟨cell868, cell868_ok⟩, ⟨cell869, cell869_ok⟩, ⟨cell870, cell870_ok⟩, ⟨cell871, cell871_ok⟩, ⟨cell872, cell872_ok⟩, ⟨cell873, cell873_ok⟩, ⟨cell874, cell874_ok⟩, ⟨cell875, cell875_ok⟩],
  #[⟨cell876, cell876_ok⟩, ⟨cell877, cell877_ok⟩, ⟨cell878, cell878_ok⟩, ⟨cell879, cell879_ok⟩, ⟨cell880, cell880_ok⟩, ⟨cell881, cell881_ok⟩, ⟨cell882, cell882_ok⟩, ⟨cell883, cell883_ok⟩, ⟨cell884, cell884_ok⟩, ⟨cell885, cell885_ok⟩, ⟨cell886, cell886_ok⟩, ⟨cell887, cell887_ok⟩],
  #[⟨cell888, cell888_ok⟩, ⟨cell889, cell889_ok⟩, ⟨cell890, cell890_ok⟩, ⟨cell891, cell891_ok⟩, ⟨cell892, cell892_ok⟩, ⟨cell893, cell893_ok⟩, ⟨cell894, cell894_ok⟩, ⟨cell895, cell895_ok⟩, ⟨cell896, cell896_ok⟩, ⟨cell897, cell897_ok⟩, ⟨cell898, cell898_ok⟩, ⟨cell899, cell899_ok⟩],
  #[⟨cell900, cell900_ok⟩, ⟨cell901, cell901_ok⟩, ⟨cell902, cell902_ok⟩, ⟨cell903, cell903_ok⟩, ⟨cell904, cell904_ok⟩, ⟨cell905, cell905_ok⟩, ⟨cell906, cell906_ok⟩, ⟨cell907, cell907_ok⟩, ⟨cell908, cell908_ok⟩, ⟨cell909, cell909_ok⟩, ⟨cell910, cell910_ok⟩, ⟨cell911, cell911_ok⟩],
  #[⟨cell912, cell912_ok⟩, ⟨cell913, cell913_ok⟩, ⟨cell914, cell914_ok⟩, ⟨cell915, cell915_ok⟩, ⟨cell916, cell916_ok⟩, ⟨cell917, cell917_ok⟩, ⟨cell918, cell918_ok⟩, ⟨cell919, cell919_ok⟩, ⟨cell920, cell920_ok⟩, ⟨cell921, cell921_ok⟩, ⟨cell922, cell922_ok⟩, ⟨cell923, cell923_ok⟩],
  #[⟨cell924, cell924_ok⟩, ⟨cell925, cell925_ok⟩, ⟨cell926, cell926_ok⟩, ⟨cell927, cell927_ok⟩, ⟨cell928, cell928_ok⟩, ⟨cell929, cell929_ok⟩, ⟨cell930, cell930_ok⟩, ⟨cell931, cell931_ok⟩, ⟨cell932, cell932_ok⟩, ⟨cell933, cell933_ok⟩, ⟨cell934, cell934_ok⟩, ⟨cell935, cell935_ok⟩],
  #[⟨cell936, cell936_ok⟩, ⟨cell937, cell937_ok⟩, ⟨cell938, cell938_ok⟩, ⟨cell939, cell939_ok⟩, ⟨cell940, cell940_ok⟩, ⟨cell941, cell941_ok⟩, ⟨cell942, cell942_ok⟩, ⟨cell943, cell943_ok⟩, ⟨cell944, cell944_ok⟩, ⟨cell945, cell945_ok⟩, ⟨cell946, cell946_ok⟩, ⟨cell947, cell947_ok⟩],
  #[⟨cell948, cell948_ok⟩, ⟨cell949, cell949_ok⟩, ⟨cell950, cell950_ok⟩, ⟨cell951, cell951_ok⟩, ⟨cell952, cell952_ok⟩, ⟨cell953, cell953_ok⟩, ⟨cell954, cell954_ok⟩, ⟨cell955, cell955_ok⟩, ⟨cell956, cell956_ok⟩, ⟨cell957, cell957_ok⟩, ⟨cell958, cell958_ok⟩, ⟨cell959, cell959_ok⟩],
  #[⟨cell960, cell960_ok⟩, ⟨cell961, cell961_ok⟩, ⟨cell962, cell962_ok⟩, ⟨cell963, cell963_ok⟩, ⟨cell964, cell964_ok⟩, ⟨cell965, cell965_ok⟩, ⟨cell966, cell966_ok⟩, ⟨cell967, cell967_ok⟩, ⟨cell968, cell968_ok⟩, ⟨cell969, cell969_ok⟩, ⟨cell970, cell970_ok⟩, ⟨cell971, cell971_ok⟩],
  #[⟨cell972, cell972_ok⟩, ⟨cell973, cell973_ok⟩, ⟨cell974, cell974_ok⟩, ⟨cell975, cell975_ok⟩, ⟨cell976, cell976_ok⟩, ⟨cell977, cell977_ok⟩, ⟨cell978, cell978_ok⟩, ⟨cell979, cell979_ok⟩, ⟨cell980, cell980_ok⟩, ⟨cell981, cell981_ok⟩, ⟨cell982, cell982_ok⟩, ⟨cell983, cell983_ok⟩],
  #[⟨cell984, cell984_ok⟩, ⟨cell985, cell985_ok⟩, ⟨cell986, cell986_ok⟩, ⟨cell987, cell987_ok⟩, ⟨cell988, cell988_ok⟩, ⟨cell989, cell989_ok⟩, ⟨cell990, cell990_ok⟩, ⟨cell991, cell991_ok⟩, ⟨cell992, cell992_ok⟩, ⟨cell993, cell993_ok⟩, ⟨cell994, cell994_ok⟩, ⟨cell995, cell995_ok⟩],
  #[⟨cell996, cell996_ok⟩, ⟨cell997, cell997_ok⟩, ⟨cell998, cell998_ok⟩, ⟨cell999, cell999_ok⟩, ⟨cell1000, cell1000_ok⟩, ⟨cell1001, cell1001_ok⟩, ⟨cell1002, cell1002_ok⟩, ⟨cell1003, cell1003_ok⟩, ⟨cell1004, cell1004_ok⟩, ⟨cell1005, cell1005_ok⟩, ⟨cell1006, cell1006_ok⟩, ⟨cell1007, cell1007_ok⟩],
  #[⟨cell1008, cell1008_ok⟩, ⟨cell1009, cell1009_ok⟩, ⟨cell1010, cell1010_ok⟩, ⟨cell1011, cell1011_ok⟩, ⟨cell1012, cell1012_ok⟩, ⟨cell1013, cell1013_ok⟩, ⟨cell1014, cell1014_ok⟩, ⟨cell1015, cell1015_ok⟩, ⟨cell1016, cell1016_ok⟩, ⟨cell1017, cell1017_ok⟩, ⟨cell1018, cell1018_ok⟩, ⟨cell1019, cell1019_ok⟩],
  #[⟨cell1020, cell1020_ok⟩, ⟨cell1021, cell1021_ok⟩, ⟨cell1022, cell1022_ok⟩, ⟨cell1023, cell1023_ok⟩, ⟨cell1024, cell1024_ok⟩, ⟨cell1025, cell1025_ok⟩, ⟨cell1026, cell1026_ok⟩, ⟨cell1027, cell1027_ok⟩, ⟨cell1028, cell1028_ok⟩, ⟨cell1029, cell1029_ok⟩, ⟨cell1030, cell1030_ok⟩, ⟨cell1031, cell1031_ok⟩],
  #[⟨cell1032, cell1032_ok⟩, ⟨cell1033, cell1033_ok⟩, ⟨cell1034, cell1034_ok⟩, ⟨cell1035, cell1035_ok⟩, ⟨cell1036, cell1036_ok⟩, ⟨cell1037, cell1037_ok⟩, ⟨cell1038, cell1038_ok⟩, ⟨cell1039, cell1039_ok⟩, ⟨cell1040, cell1040_ok⟩, ⟨cell1041, cell1041_ok⟩, ⟨cell1042, cell1042_ok⟩, ⟨cell1043, cell1043_ok⟩],
  #[⟨cell1044, cell1044_ok⟩, ⟨cell1045, cell1045_ok⟩, ⟨cell1046, cell1046_ok⟩, ⟨cell1047, cell1047_ok⟩, ⟨cell1048, cell1048_ok⟩, ⟨cell1049, cell1049_ok⟩, ⟨cell1050, cell1050_ok⟩, ⟨cell1051, cell1051_ok⟩, ⟨cell1052, cell1052_ok⟩, ⟨cell1053, cell1053_ok⟩, ⟨cell1054, cell1054_ok⟩, ⟨cell1055, cell1055_ok⟩],
  #[⟨cell1056, cell1056_ok⟩, ⟨cell1057, cell1057_ok⟩, ⟨cell1058, cell1058_ok⟩, ⟨cell1059, cell1059_ok⟩, ⟨cell1060, cell1060_ok⟩, ⟨cell1061, cell1061_ok⟩, ⟨cell1062, cell1062_ok⟩, ⟨cell1063, cell1063_ok⟩, ⟨cell1064, cell1064_ok⟩, ⟨cell1065, cell1065_ok⟩, ⟨cell1066, cell1066_ok⟩, ⟨cell1067, cell1067_ok⟩],
  #[⟨cell1068, cell1068_ok⟩, ⟨cell1069, cell1069_ok⟩, ⟨cell1070, cell1070_ok⟩, ⟨cell1071, cell1071_ok⟩, ⟨cell1072, cell1072_ok⟩, ⟨cell1073, cell1073_ok⟩, ⟨cell1074, cell1074_ok⟩, ⟨cell1075, cell1075_ok⟩, ⟨cell1076, cell1076_ok⟩, ⟨cell1077, cell1077_ok⟩, ⟨cell1078, cell1078_ok⟩, ⟨cell1079, cell1079_ok⟩],
  #[⟨cell1080, cell1080_ok⟩, ⟨cell1081, cell1081_ok⟩, ⟨cell1082, cell1082_ok⟩, ⟨cell1083, cell1083_ok⟩, ⟨cell1084, cell1084_ok⟩, ⟨cell1085, cell1085_ok⟩, ⟨cell1086, cell1086_ok⟩, ⟨cell1087, cell1087_ok⟩, ⟨cell1088, cell1088_ok⟩, ⟨cell1089, cell1089_ok⟩, ⟨cell1090, cell1090_ok⟩, ⟨cell1091, cell1091_ok⟩],
  #[⟨cell1092, cell1092_ok⟩, ⟨cell1093, cell1093_ok⟩, ⟨cell1094, cell1094_ok⟩, ⟨cell1095, cell1095_ok⟩, ⟨cell1096, cell1096_ok⟩, ⟨cell1097, cell1097_ok⟩, ⟨cell1098, cell1098_ok⟩, ⟨cell1099, cell1099_ok⟩, ⟨cell1100, cell1100_ok⟩, ⟨cell1101, cell1101_ok⟩, ⟨cell1102, cell1102_ok⟩, ⟨cell1103, cell1103_ok⟩],
  #[⟨cell1104, cell1104_ok⟩, ⟨cell1105, cell1105_ok⟩, ⟨cell1106, cell1106_ok⟩, ⟨cell1107, cell1107_ok⟩, ⟨cell1108, cell1108_ok⟩, ⟨cell1109, cell1109_ok⟩, ⟨cell1110, cell1110_ok⟩, ⟨cell1111, cell1111_ok⟩, ⟨cell1112, cell1112_ok⟩, ⟨cell1113, cell1113_ok⟩, ⟨cell1114, cell1114_ok⟩, ⟨cell1115, cell1115_ok⟩],
  #[⟨cell1116, cell1116_ok⟩, ⟨cell1117, cell1117_ok⟩, ⟨cell1118, cell1118_ok⟩, ⟨cell1119, cell1119_ok⟩, ⟨cell1120, cell1120_ok⟩, ⟨cell1121, cell1121_ok⟩, ⟨cell1122, cell1122_ok⟩, ⟨cell1123, cell1123_ok⟩, ⟨cell1124, cell1124_ok⟩, ⟨cell1125, cell1125_ok⟩, ⟨cell1126, cell1126_ok⟩, ⟨cell1127, cell1127_ok⟩],
  #[⟨cell1128, cell1128_ok⟩, ⟨cell1129, cell1129_ok⟩, ⟨cell1130, cell1130_ok⟩, ⟨cell1131, cell1131_ok⟩, ⟨cell1132, cell1132_ok⟩, ⟨cell1133, cell1133_ok⟩, ⟨cell1134, cell1134_ok⟩, ⟨cell1135, cell1135_ok⟩, ⟨cell1136, cell1136_ok⟩, ⟨cell1137, cell1137_ok⟩, ⟨cell1138, cell1138_ok⟩, ⟨cell1139, cell1139_ok⟩],
  #[⟨cell1140, cell1140_ok⟩, ⟨cell1141, cell1141_ok⟩, ⟨cell1142, cell1142_ok⟩, ⟨cell1143, cell1143_ok⟩, ⟨cell1144, cell1144_ok⟩, ⟨cell1145, cell1145_ok⟩, ⟨cell1146, cell1146_ok⟩, ⟨cell1147, cell1147_ok⟩, ⟨cell1148, cell1148_ok⟩, ⟨cell1149, cell1149_ok⟩, ⟨cell1150, cell1150_ok⟩, ⟨cell1151, cell1151_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-768
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell768, cell768_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok768 : checkRange 768 agrees 32 = true := by decide +kernel

private theorem ok800 : checkRange 800 agrees 32 = true := by decide +kernel

private theorem ok832 : checkRange 832 agrees 32 = true := by decide +kernel

private theorem ok864 : checkRange 864 agrees 32 = true := by decide +kernel

private theorem ok896 : checkRange 896 agrees 32 = true := by decide +kernel

private theorem ok928 : checkRange 928 agrees 32 = true := by decide +kernel

private theorem ok960 : checkRange 960 agrees 32 = true := by decide +kernel

private theorem ok992 : checkRange 992 agrees 32 = true := by decide +kernel

private theorem ok1024 : checkRange 1024 agrees 32 = true := by decide +kernel

private theorem ok1056 : checkRange 1056 agrees 32 = true := by decide +kernel

private theorem ok1088 : checkRange 1088 agrees 32 = true := by decide +kernel

private theorem ok1120 : checkRange 1120 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 768 agrees 384 = true :=
  (checked_append 768 agrees 192 192
    (checked_append 768 agrees 96 96
    (checked_append 768 agrees 32 64
    ok768 (checked_append 800 agrees 32 32
    ok800 ok832)) (checked_append 864 agrees 32 64
    ok864 (checked_append 896 agrees 32 32
    ok896 ok928))) (checked_append 960 agrees 96 96
    (checked_append 960 agrees 32 64
    ok960 (checked_append 992 agrees 32 32
    ok992 ok1024)) (checked_append 1056 agrees 32 64
    ok1056 (checked_append 1088 agrees 32 32
    ok1088 ok1120))))

theorem supply (j : Nat) (hlo : 768 ≤ j) (hhi : j < 1152) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 768 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From768
end QatlibOpenQuestions.MUB6.TaoRefined
