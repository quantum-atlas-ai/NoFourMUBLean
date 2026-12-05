module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From8832
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [8832,9216)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From8832

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_8832_9216

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell8832, cell8832_ok⟩, ⟨cell8833, cell8833_ok⟩, ⟨cell8834, cell8834_ok⟩, ⟨cell8835, cell8835_ok⟩, ⟨cell8836, cell8836_ok⟩, ⟨cell8837, cell8837_ok⟩, ⟨cell8838, cell8838_ok⟩, ⟨cell8839, cell8839_ok⟩, ⟨cell8840, cell8840_ok⟩, ⟨cell8841, cell8841_ok⟩, ⟨cell8842, cell8842_ok⟩, ⟨cell8843, cell8843_ok⟩],
  #[⟨cell8844, cell8844_ok⟩, ⟨cell8845, cell8845_ok⟩, ⟨cell8846, cell8846_ok⟩, ⟨cell8847, cell8847_ok⟩, ⟨cell8848, cell8848_ok⟩, ⟨cell8849, cell8849_ok⟩, ⟨cell8850, cell8850_ok⟩, ⟨cell8851, cell8851_ok⟩, ⟨cell8852, cell8852_ok⟩, ⟨cell8853, cell8853_ok⟩, ⟨cell8854, cell8854_ok⟩, ⟨cell8855, cell8855_ok⟩],
  #[⟨cell8856, cell8856_ok⟩, ⟨cell8857, cell8857_ok⟩, ⟨cell8858, cell8858_ok⟩, ⟨cell8859, cell8859_ok⟩, ⟨cell8860, cell8860_ok⟩, ⟨cell8861, cell8861_ok⟩, ⟨cell8862, cell8862_ok⟩, ⟨cell8863, cell8863_ok⟩, ⟨cell8864, cell8864_ok⟩, ⟨cell8865, cell8865_ok⟩, ⟨cell8866, cell8866_ok⟩, ⟨cell8867, cell8867_ok⟩],
  #[⟨cell8868, cell8868_ok⟩, ⟨cell8869, cell8869_ok⟩, ⟨cell8870, cell8870_ok⟩, ⟨cell8871, cell8871_ok⟩, ⟨cell8872, cell8872_ok⟩, ⟨cell8873, cell8873_ok⟩, ⟨cell8874, cell8874_ok⟩, ⟨cell8875, cell8875_ok⟩, ⟨cell8876, cell8876_ok⟩, ⟨cell8877, cell8877_ok⟩, ⟨cell8878, cell8878_ok⟩, ⟨cell8879, cell8879_ok⟩],
  #[⟨cell8880, cell8880_ok⟩, ⟨cell8881, cell8881_ok⟩, ⟨cell8882, cell8882_ok⟩, ⟨cell8883, cell8883_ok⟩, ⟨cell8884, cell8884_ok⟩, ⟨cell8885, cell8885_ok⟩, ⟨cell8886, cell8886_ok⟩, ⟨cell8887, cell8887_ok⟩, ⟨cell8888, cell8888_ok⟩, ⟨cell8889, cell8889_ok⟩, ⟨cell8890, cell8890_ok⟩, ⟨cell8891, cell8891_ok⟩],
  #[⟨cell8892, cell8892_ok⟩, ⟨cell8893, cell8893_ok⟩, ⟨cell8894, cell8894_ok⟩, ⟨cell8895, cell8895_ok⟩, ⟨cell8896, cell8896_ok⟩, ⟨cell8897, cell8897_ok⟩, ⟨cell8898, cell8898_ok⟩, ⟨cell8899, cell8899_ok⟩, ⟨cell8900, cell8900_ok⟩, ⟨cell8901, cell8901_ok⟩, ⟨cell8902, cell8902_ok⟩, ⟨cell8903, cell8903_ok⟩],
  #[⟨cell8904, cell8904_ok⟩, ⟨cell8905, cell8905_ok⟩, ⟨cell8906, cell8906_ok⟩, ⟨cell8907, cell8907_ok⟩, ⟨cell8908, cell8908_ok⟩, ⟨cell8909, cell8909_ok⟩, ⟨cell8910, cell8910_ok⟩, ⟨cell8911, cell8911_ok⟩, ⟨cell8912, cell8912_ok⟩, ⟨cell8913, cell8913_ok⟩, ⟨cell8914, cell8914_ok⟩, ⟨cell8915, cell8915_ok⟩],
  #[⟨cell8916, cell8916_ok⟩, ⟨cell8917, cell8917_ok⟩, ⟨cell8918, cell8918_ok⟩, ⟨cell8919, cell8919_ok⟩, ⟨cell8920, cell8920_ok⟩, ⟨cell8921, cell8921_ok⟩, ⟨cell8922, cell8922_ok⟩, ⟨cell8923, cell8923_ok⟩, ⟨cell8924, cell8924_ok⟩, ⟨cell8925, cell8925_ok⟩, ⟨cell8926, cell8926_ok⟩, ⟨cell8927, cell8927_ok⟩],
  #[⟨cell8928, cell8928_ok⟩, ⟨cell8929, cell8929_ok⟩, ⟨cell8930, cell8930_ok⟩, ⟨cell8931, cell8931_ok⟩, ⟨cell8932, cell8932_ok⟩, ⟨cell8933, cell8933_ok⟩, ⟨cell8934, cell8934_ok⟩, ⟨cell8935, cell8935_ok⟩, ⟨cell8936, cell8936_ok⟩, ⟨cell8937, cell8937_ok⟩, ⟨cell8938, cell8938_ok⟩, ⟨cell8939, cell8939_ok⟩],
  #[⟨cell8940, cell8940_ok⟩, ⟨cell8941, cell8941_ok⟩, ⟨cell8942, cell8942_ok⟩, ⟨cell8943, cell8943_ok⟩, ⟨cell8944, cell8944_ok⟩, ⟨cell8945, cell8945_ok⟩, ⟨cell8946, cell8946_ok⟩, ⟨cell8947, cell8947_ok⟩, ⟨cell8948, cell8948_ok⟩, ⟨cell8949, cell8949_ok⟩, ⟨cell8950, cell8950_ok⟩, ⟨cell8951, cell8951_ok⟩],
  #[⟨cell8952, cell8952_ok⟩, ⟨cell8953, cell8953_ok⟩, ⟨cell8954, cell8954_ok⟩, ⟨cell8955, cell8955_ok⟩, ⟨cell8956, cell8956_ok⟩, ⟨cell8957, cell8957_ok⟩, ⟨cell8958, cell8958_ok⟩, ⟨cell8959, cell8959_ok⟩, ⟨cell8960, cell8960_ok⟩, ⟨cell8961, cell8961_ok⟩, ⟨cell8962, cell8962_ok⟩, ⟨cell8963, cell8963_ok⟩],
  #[⟨cell8964, cell8964_ok⟩, ⟨cell8965, cell8965_ok⟩, ⟨cell8966, cell8966_ok⟩, ⟨cell8967, cell8967_ok⟩, ⟨cell8968, cell8968_ok⟩, ⟨cell8969, cell8969_ok⟩, ⟨cell8970, cell8970_ok⟩, ⟨cell8971, cell8971_ok⟩, ⟨cell8972, cell8972_ok⟩, ⟨cell8973, cell8973_ok⟩, ⟨cell8974, cell8974_ok⟩, ⟨cell8975, cell8975_ok⟩],
  #[⟨cell8976, cell8976_ok⟩, ⟨cell8977, cell8977_ok⟩, ⟨cell8978, cell8978_ok⟩, ⟨cell8979, cell8979_ok⟩, ⟨cell8980, cell8980_ok⟩, ⟨cell8981, cell8981_ok⟩, ⟨cell8982, cell8982_ok⟩, ⟨cell8983, cell8983_ok⟩, ⟨cell8984, cell8984_ok⟩, ⟨cell8985, cell8985_ok⟩, ⟨cell8986, cell8986_ok⟩, ⟨cell8987, cell8987_ok⟩],
  #[⟨cell8988, cell8988_ok⟩, ⟨cell8989, cell8989_ok⟩, ⟨cell8990, cell8990_ok⟩, ⟨cell8991, cell8991_ok⟩, ⟨cell8992, cell8992_ok⟩, ⟨cell8993, cell8993_ok⟩, ⟨cell8994, cell8994_ok⟩, ⟨cell8995, cell8995_ok⟩, ⟨cell8996, cell8996_ok⟩, ⟨cell8997, cell8997_ok⟩, ⟨cell8998, cell8998_ok⟩, ⟨cell8999, cell8999_ok⟩],
  #[⟨cell9000, cell9000_ok⟩, ⟨cell9001, cell9001_ok⟩, ⟨cell9002, cell9002_ok⟩, ⟨cell9003, cell9003_ok⟩, ⟨cell9004, cell9004_ok⟩, ⟨cell9005, cell9005_ok⟩, ⟨cell9006, cell9006_ok⟩, ⟨cell9007, cell9007_ok⟩, ⟨cell9008, cell9008_ok⟩, ⟨cell9009, cell9009_ok⟩, ⟨cell9010, cell9010_ok⟩, ⟨cell9011, cell9011_ok⟩],
  #[⟨cell9012, cell9012_ok⟩, ⟨cell9013, cell9013_ok⟩, ⟨cell9014, cell9014_ok⟩, ⟨cell9015, cell9015_ok⟩, ⟨cell9016, cell9016_ok⟩, ⟨cell9017, cell9017_ok⟩, ⟨cell9018, cell9018_ok⟩, ⟨cell9019, cell9019_ok⟩, ⟨cell9020, cell9020_ok⟩, ⟨cell9021, cell9021_ok⟩, ⟨cell9022, cell9022_ok⟩, ⟨cell9023, cell9023_ok⟩],
  #[⟨cell9024, cell9024_ok⟩, ⟨cell9025, cell9025_ok⟩, ⟨cell9026, cell9026_ok⟩, ⟨cell9027, cell9027_ok⟩, ⟨cell9028, cell9028_ok⟩, ⟨cell9029, cell9029_ok⟩, ⟨cell9030, cell9030_ok⟩, ⟨cell9031, cell9031_ok⟩, ⟨cell9032, cell9032_ok⟩, ⟨cell9033, cell9033_ok⟩, ⟨cell9034, cell9034_ok⟩, ⟨cell9035, cell9035_ok⟩],
  #[⟨cell9036, cell9036_ok⟩, ⟨cell9037, cell9037_ok⟩, ⟨cell9038, cell9038_ok⟩, ⟨cell9039, cell9039_ok⟩, ⟨cell9040, cell9040_ok⟩, ⟨cell9041, cell9041_ok⟩, ⟨cell9042, cell9042_ok⟩, ⟨cell9043, cell9043_ok⟩, ⟨cell9044, cell9044_ok⟩, ⟨cell9045, cell9045_ok⟩, ⟨cell9046, cell9046_ok⟩, ⟨cell9047, cell9047_ok⟩],
  #[⟨cell9048, cell9048_ok⟩, ⟨cell9049, cell9049_ok⟩, ⟨cell9050, cell9050_ok⟩, ⟨cell9051, cell9051_ok⟩, ⟨cell9052, cell9052_ok⟩, ⟨cell9053, cell9053_ok⟩, ⟨cell9054, cell9054_ok⟩, ⟨cell9055, cell9055_ok⟩, ⟨cell9056, cell9056_ok⟩, ⟨cell9057, cell9057_ok⟩, ⟨cell9058, cell9058_ok⟩, ⟨cell9059, cell9059_ok⟩],
  #[⟨cell9060, cell9060_ok⟩, ⟨cell9061, cell9061_ok⟩, ⟨cell9062, cell9062_ok⟩, ⟨cell9063, cell9063_ok⟩, ⟨cell9064, cell9064_ok⟩, ⟨cell9065, cell9065_ok⟩, ⟨cell9066, cell9066_ok⟩, ⟨cell9067, cell9067_ok⟩, ⟨cell9068, cell9068_ok⟩, ⟨cell9069, cell9069_ok⟩, ⟨cell9070, cell9070_ok⟩, ⟨cell9071, cell9071_ok⟩],
  #[⟨cell9072, cell9072_ok⟩, ⟨cell9073, cell9073_ok⟩, ⟨cell9074, cell9074_ok⟩, ⟨cell9075, cell9075_ok⟩, ⟨cell9076, cell9076_ok⟩, ⟨cell9077, cell9077_ok⟩, ⟨cell9078, cell9078_ok⟩, ⟨cell9079, cell9079_ok⟩, ⟨cell9080, cell9080_ok⟩, ⟨cell9081, cell9081_ok⟩, ⟨cell9082, cell9082_ok⟩, ⟨cell9083, cell9083_ok⟩],
  #[⟨cell9084, cell9084_ok⟩, ⟨cell9085, cell9085_ok⟩, ⟨cell9086, cell9086_ok⟩, ⟨cell9087, cell9087_ok⟩, ⟨cell9088, cell9088_ok⟩, ⟨cell9089, cell9089_ok⟩, ⟨cell9090, cell9090_ok⟩, ⟨cell9091, cell9091_ok⟩, ⟨cell9092, cell9092_ok⟩, ⟨cell9093, cell9093_ok⟩, ⟨cell9094, cell9094_ok⟩, ⟨cell9095, cell9095_ok⟩],
  #[⟨cell9096, cell9096_ok⟩, ⟨cell9097, cell9097_ok⟩, ⟨cell9098, cell9098_ok⟩, ⟨cell9099, cell9099_ok⟩, ⟨cell9100, cell9100_ok⟩, ⟨cell9101, cell9101_ok⟩, ⟨cell9102, cell9102_ok⟩, ⟨cell9103, cell9103_ok⟩, ⟨cell9104, cell9104_ok⟩, ⟨cell9105, cell9105_ok⟩, ⟨cell9106, cell9106_ok⟩, ⟨cell9107, cell9107_ok⟩],
  #[⟨cell9108, cell9108_ok⟩, ⟨cell9109, cell9109_ok⟩, ⟨cell9110, cell9110_ok⟩, ⟨cell9111, cell9111_ok⟩, ⟨cell9112, cell9112_ok⟩, ⟨cell9113, cell9113_ok⟩, ⟨cell9114, cell9114_ok⟩, ⟨cell9115, cell9115_ok⟩, ⟨cell9116, cell9116_ok⟩, ⟨cell9117, cell9117_ok⟩, ⟨cell9118, cell9118_ok⟩, ⟨cell9119, cell9119_ok⟩],
  #[⟨cell9120, cell9120_ok⟩, ⟨cell9121, cell9121_ok⟩, ⟨cell9122, cell9122_ok⟩, ⟨cell9123, cell9123_ok⟩, ⟨cell9124, cell9124_ok⟩, ⟨cell9125, cell9125_ok⟩, ⟨cell9126, cell9126_ok⟩, ⟨cell9127, cell9127_ok⟩, ⟨cell9128, cell9128_ok⟩, ⟨cell9129, cell9129_ok⟩, ⟨cell9130, cell9130_ok⟩, ⟨cell9131, cell9131_ok⟩],
  #[⟨cell9132, cell9132_ok⟩, ⟨cell9133, cell9133_ok⟩, ⟨cell9134, cell9134_ok⟩, ⟨cell9135, cell9135_ok⟩, ⟨cell9136, cell9136_ok⟩, ⟨cell9137, cell9137_ok⟩, ⟨cell9138, cell9138_ok⟩, ⟨cell9139, cell9139_ok⟩, ⟨cell9140, cell9140_ok⟩, ⟨cell9141, cell9141_ok⟩, ⟨cell9142, cell9142_ok⟩, ⟨cell9143, cell9143_ok⟩],
  #[⟨cell9144, cell9144_ok⟩, ⟨cell9145, cell9145_ok⟩, ⟨cell9146, cell9146_ok⟩, ⟨cell9147, cell9147_ok⟩, ⟨cell9148, cell9148_ok⟩, ⟨cell9149, cell9149_ok⟩, ⟨cell9150, cell9150_ok⟩, ⟨cell9151, cell9151_ok⟩, ⟨cell9152, cell9152_ok⟩, ⟨cell9153, cell9153_ok⟩, ⟨cell9154, cell9154_ok⟩, ⟨cell9155, cell9155_ok⟩],
  #[⟨cell9156, cell9156_ok⟩, ⟨cell9157, cell9157_ok⟩, ⟨cell9158, cell9158_ok⟩, ⟨cell9159, cell9159_ok⟩, ⟨cell9160, cell9160_ok⟩, ⟨cell9161, cell9161_ok⟩, ⟨cell9162, cell9162_ok⟩, ⟨cell9163, cell9163_ok⟩, ⟨cell9164, cell9164_ok⟩, ⟨cell9165, cell9165_ok⟩, ⟨cell9166, cell9166_ok⟩, ⟨cell9167, cell9167_ok⟩],
  #[⟨cell9168, cell9168_ok⟩, ⟨cell9169, cell9169_ok⟩, ⟨cell9170, cell9170_ok⟩, ⟨cell9171, cell9171_ok⟩, ⟨cell9172, cell9172_ok⟩, ⟨cell9173, cell9173_ok⟩, ⟨cell9174, cell9174_ok⟩, ⟨cell9175, cell9175_ok⟩, ⟨cell9176, cell9176_ok⟩, ⟨cell9177, cell9177_ok⟩, ⟨cell9178, cell9178_ok⟩, ⟨cell9179, cell9179_ok⟩],
  #[⟨cell9180, cell9180_ok⟩, ⟨cell9181, cell9181_ok⟩, ⟨cell9182, cell9182_ok⟩, ⟨cell9183, cell9183_ok⟩, ⟨cell9184, cell9184_ok⟩, ⟨cell9185, cell9185_ok⟩, ⟨cell9186, cell9186_ok⟩, ⟨cell9187, cell9187_ok⟩, ⟨cell9188, cell9188_ok⟩, ⟨cell9189, cell9189_ok⟩, ⟨cell9190, cell9190_ok⟩, ⟨cell9191, cell9191_ok⟩],
  #[⟨cell9192, cell9192_ok⟩, ⟨cell9193, cell9193_ok⟩, ⟨cell9194, cell9194_ok⟩, ⟨cell9195, cell9195_ok⟩, ⟨cell9196, cell9196_ok⟩, ⟨cell9197, cell9197_ok⟩, ⟨cell9198, cell9198_ok⟩, ⟨cell9199, cell9199_ok⟩, ⟨cell9200, cell9200_ok⟩, ⟨cell9201, cell9201_ok⟩, ⟨cell9202, cell9202_ok⟩, ⟨cell9203, cell9203_ok⟩],
  #[⟨cell9204, cell9204_ok⟩, ⟨cell9205, cell9205_ok⟩, ⟨cell9206, cell9206_ok⟩, ⟨cell9207, cell9207_ok⟩, ⟨cell9208, cell9208_ok⟩, ⟨cell9209, cell9209_ok⟩, ⟨cell9210, cell9210_ok⟩, ⟨cell9211, cell9211_ok⟩, ⟨cell9212, cell9212_ok⟩, ⟨cell9213, cell9213_ok⟩, ⟨cell9214, cell9214_ok⟩, ⟨cell9215, cell9215_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-8832
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell8832, cell8832_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok8832 : checkRange 8832 agrees 32 = true := by decide +kernel

private theorem ok8864 : checkRange 8864 agrees 32 = true := by decide +kernel

private theorem ok8896 : checkRange 8896 agrees 32 = true := by decide +kernel

private theorem ok8928 : checkRange 8928 agrees 32 = true := by decide +kernel

private theorem ok8960 : checkRange 8960 agrees 32 = true := by decide +kernel

private theorem ok8992 : checkRange 8992 agrees 32 = true := by decide +kernel

private theorem ok9024 : checkRange 9024 agrees 32 = true := by decide +kernel

private theorem ok9056 : checkRange 9056 agrees 32 = true := by decide +kernel

private theorem ok9088 : checkRange 9088 agrees 32 = true := by decide +kernel

private theorem ok9120 : checkRange 9120 agrees 32 = true := by decide +kernel

private theorem ok9152 : checkRange 9152 agrees 32 = true := by decide +kernel

private theorem ok9184 : checkRange 9184 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 8832 agrees 384 = true :=
  (checked_append 8832 agrees 192 192
    (checked_append 8832 agrees 96 96
    (checked_append 8832 agrees 32 64
    ok8832 (checked_append 8864 agrees 32 32
    ok8864 ok8896)) (checked_append 8928 agrees 32 64
    ok8928 (checked_append 8960 agrees 32 32
    ok8960 ok8992))) (checked_append 9024 agrees 96 96
    (checked_append 9024 agrees 32 64
    ok9024 (checked_append 9056 agrees 32 32
    ok9056 ok9088)) (checked_append 9120 agrees 32 64
    ok9120 (checked_append 9152 agrees 32 32
    ok9152 ok9184))))

theorem supply (j : Nat) (hlo : 8832 ≤ j) (hhi : j < 9216) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 8832 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From8832
end QatlibOpenQuestions.MUB6.TaoRefined
