module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From6912
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [6912,7296)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From6912

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_6912_7296

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell6912, cell6912_ok⟩, ⟨cell6913, cell6913_ok⟩, ⟨cell6914, cell6914_ok⟩, ⟨cell6915, cell6915_ok⟩, ⟨cell6916, cell6916_ok⟩, ⟨cell6917, cell6917_ok⟩, ⟨cell6918, cell6918_ok⟩, ⟨cell6919, cell6919_ok⟩, ⟨cell6920, cell6920_ok⟩, ⟨cell6921, cell6921_ok⟩, ⟨cell6922, cell6922_ok⟩, ⟨cell6923, cell6923_ok⟩],
  #[⟨cell6924, cell6924_ok⟩, ⟨cell6925, cell6925_ok⟩, ⟨cell6926, cell6926_ok⟩, ⟨cell6927, cell6927_ok⟩, ⟨cell6928, cell6928_ok⟩, ⟨cell6929, cell6929_ok⟩, ⟨cell6930, cell6930_ok⟩, ⟨cell6931, cell6931_ok⟩, ⟨cell6932, cell6932_ok⟩, ⟨cell6933, cell6933_ok⟩, ⟨cell6934, cell6934_ok⟩, ⟨cell6935, cell6935_ok⟩],
  #[⟨cell6936, cell6936_ok⟩, ⟨cell6937, cell6937_ok⟩, ⟨cell6938, cell6938_ok⟩, ⟨cell6939, cell6939_ok⟩, ⟨cell6940, cell6940_ok⟩, ⟨cell6941, cell6941_ok⟩, ⟨cell6942, cell6942_ok⟩, ⟨cell6943, cell6943_ok⟩, ⟨cell6944, cell6944_ok⟩, ⟨cell6945, cell6945_ok⟩, ⟨cell6946, cell6946_ok⟩, ⟨cell6947, cell6947_ok⟩],
  #[⟨cell6948, cell6948_ok⟩, ⟨cell6949, cell6949_ok⟩, ⟨cell6950, cell6950_ok⟩, ⟨cell6951, cell6951_ok⟩, ⟨cell6952, cell6952_ok⟩, ⟨cell6953, cell6953_ok⟩, ⟨cell6954, cell6954_ok⟩, ⟨cell6955, cell6955_ok⟩, ⟨cell6956, cell6956_ok⟩, ⟨cell6957, cell6957_ok⟩, ⟨cell6958, cell6958_ok⟩, ⟨cell6959, cell6959_ok⟩],
  #[⟨cell6960, cell6960_ok⟩, ⟨cell6961, cell6961_ok⟩, ⟨cell6962, cell6962_ok⟩, ⟨cell6963, cell6963_ok⟩, ⟨cell6964, cell6964_ok⟩, ⟨cell6965, cell6965_ok⟩, ⟨cell6966, cell6966_ok⟩, ⟨cell6967, cell6967_ok⟩, ⟨cell6968, cell6968_ok⟩, ⟨cell6969, cell6969_ok⟩, ⟨cell6970, cell6970_ok⟩, ⟨cell6971, cell6971_ok⟩],
  #[⟨cell6972, cell6972_ok⟩, ⟨cell6973, cell6973_ok⟩, ⟨cell6974, cell6974_ok⟩, ⟨cell6975, cell6975_ok⟩, ⟨cell6976, cell6976_ok⟩, ⟨cell6977, cell6977_ok⟩, ⟨cell6978, cell6978_ok⟩, ⟨cell6979, cell6979_ok⟩, ⟨cell6980, cell6980_ok⟩, ⟨cell6981, cell6981_ok⟩, ⟨cell6982, cell6982_ok⟩, ⟨cell6983, cell6983_ok⟩],
  #[⟨cell6984, cell6984_ok⟩, ⟨cell6985, cell6985_ok⟩, ⟨cell6986, cell6986_ok⟩, ⟨cell6987, cell6987_ok⟩, ⟨cell6988, cell6988_ok⟩, ⟨cell6989, cell6989_ok⟩, ⟨cell6990, cell6990_ok⟩, ⟨cell6991, cell6991_ok⟩, ⟨cell6992, cell6992_ok⟩, ⟨cell6993, cell6993_ok⟩, ⟨cell6994, cell6994_ok⟩, ⟨cell6995, cell6995_ok⟩],
  #[⟨cell6996, cell6996_ok⟩, ⟨cell6997, cell6997_ok⟩, ⟨cell6998, cell6998_ok⟩, ⟨cell6999, cell6999_ok⟩, ⟨cell7000, cell7000_ok⟩, ⟨cell7001, cell7001_ok⟩, ⟨cell7002, cell7002_ok⟩, ⟨cell7003, cell7003_ok⟩, ⟨cell7004, cell7004_ok⟩, ⟨cell7005, cell7005_ok⟩, ⟨cell7006, cell7006_ok⟩, ⟨cell7007, cell7007_ok⟩],
  #[⟨cell7008, cell7008_ok⟩, ⟨cell7009, cell7009_ok⟩, ⟨cell7010, cell7010_ok⟩, ⟨cell7011, cell7011_ok⟩, ⟨cell7012, cell7012_ok⟩, ⟨cell7013, cell7013_ok⟩, ⟨cell7014, cell7014_ok⟩, ⟨cell7015, cell7015_ok⟩, ⟨cell7016, cell7016_ok⟩, ⟨cell7017, cell7017_ok⟩, ⟨cell7018, cell7018_ok⟩, ⟨cell7019, cell7019_ok⟩],
  #[⟨cell7020, cell7020_ok⟩, ⟨cell7021, cell7021_ok⟩, ⟨cell7022, cell7022_ok⟩, ⟨cell7023, cell7023_ok⟩, ⟨cell7024, cell7024_ok⟩, ⟨cell7025, cell7025_ok⟩, ⟨cell7026, cell7026_ok⟩, ⟨cell7027, cell7027_ok⟩, ⟨cell7028, cell7028_ok⟩, ⟨cell7029, cell7029_ok⟩, ⟨cell7030, cell7030_ok⟩, ⟨cell7031, cell7031_ok⟩],
  #[⟨cell7032, cell7032_ok⟩, ⟨cell7033, cell7033_ok⟩, ⟨cell7034, cell7034_ok⟩, ⟨cell7035, cell7035_ok⟩, ⟨cell7036, cell7036_ok⟩, ⟨cell7037, cell7037_ok⟩, ⟨cell7038, cell7038_ok⟩, ⟨cell7039, cell7039_ok⟩, ⟨cell7040, cell7040_ok⟩, ⟨cell7041, cell7041_ok⟩, ⟨cell7042, cell7042_ok⟩, ⟨cell7043, cell7043_ok⟩],
  #[⟨cell7044, cell7044_ok⟩, ⟨cell7045, cell7045_ok⟩, ⟨cell7046, cell7046_ok⟩, ⟨cell7047, cell7047_ok⟩, ⟨cell7048, cell7048_ok⟩, ⟨cell7049, cell7049_ok⟩, ⟨cell7050, cell7050_ok⟩, ⟨cell7051, cell7051_ok⟩, ⟨cell7052, cell7052_ok⟩, ⟨cell7053, cell7053_ok⟩, ⟨cell7054, cell7054_ok⟩, ⟨cell7055, cell7055_ok⟩],
  #[⟨cell7056, cell7056_ok⟩, ⟨cell7057, cell7057_ok⟩, ⟨cell7058, cell7058_ok⟩, ⟨cell7059, cell7059_ok⟩, ⟨cell7060, cell7060_ok⟩, ⟨cell7061, cell7061_ok⟩, ⟨cell7062, cell7062_ok⟩, ⟨cell7063, cell7063_ok⟩, ⟨cell7064, cell7064_ok⟩, ⟨cell7065, cell7065_ok⟩, ⟨cell7066, cell7066_ok⟩, ⟨cell7067, cell7067_ok⟩],
  #[⟨cell7068, cell7068_ok⟩, ⟨cell7069, cell7069_ok⟩, ⟨cell7070, cell7070_ok⟩, ⟨cell7071, cell7071_ok⟩, ⟨cell7072, cell7072_ok⟩, ⟨cell7073, cell7073_ok⟩, ⟨cell7074, cell7074_ok⟩, ⟨cell7075, cell7075_ok⟩, ⟨cell7076, cell7076_ok⟩, ⟨cell7077, cell7077_ok⟩, ⟨cell7078, cell7078_ok⟩, ⟨cell7079, cell7079_ok⟩],
  #[⟨cell7080, cell7080_ok⟩, ⟨cell7081, cell7081_ok⟩, ⟨cell7082, cell7082_ok⟩, ⟨cell7083, cell7083_ok⟩, ⟨cell7084, cell7084_ok⟩, ⟨cell7085, cell7085_ok⟩, ⟨cell7086, cell7086_ok⟩, ⟨cell7087, cell7087_ok⟩, ⟨cell7088, cell7088_ok⟩, ⟨cell7089, cell7089_ok⟩, ⟨cell7090, cell7090_ok⟩, ⟨cell7091, cell7091_ok⟩],
  #[⟨cell7092, cell7092_ok⟩, ⟨cell7093, cell7093_ok⟩, ⟨cell7094, cell7094_ok⟩, ⟨cell7095, cell7095_ok⟩, ⟨cell7096, cell7096_ok⟩, ⟨cell7097, cell7097_ok⟩, ⟨cell7098, cell7098_ok⟩, ⟨cell7099, cell7099_ok⟩, ⟨cell7100, cell7100_ok⟩, ⟨cell7101, cell7101_ok⟩, ⟨cell7102, cell7102_ok⟩, ⟨cell7103, cell7103_ok⟩],
  #[⟨cell7104, cell7104_ok⟩, ⟨cell7105, cell7105_ok⟩, ⟨cell7106, cell7106_ok⟩, ⟨cell7107, cell7107_ok⟩, ⟨cell7108, cell7108_ok⟩, ⟨cell7109, cell7109_ok⟩, ⟨cell7110, cell7110_ok⟩, ⟨cell7111, cell7111_ok⟩, ⟨cell7112, cell7112_ok⟩, ⟨cell7113, cell7113_ok⟩, ⟨cell7114, cell7114_ok⟩, ⟨cell7115, cell7115_ok⟩],
  #[⟨cell7116, cell7116_ok⟩, ⟨cell7117, cell7117_ok⟩, ⟨cell7118, cell7118_ok⟩, ⟨cell7119, cell7119_ok⟩, ⟨cell7120, cell7120_ok⟩, ⟨cell7121, cell7121_ok⟩, ⟨cell7122, cell7122_ok⟩, ⟨cell7123, cell7123_ok⟩, ⟨cell7124, cell7124_ok⟩, ⟨cell7125, cell7125_ok⟩, ⟨cell7126, cell7126_ok⟩, ⟨cell7127, cell7127_ok⟩],
  #[⟨cell7128, cell7128_ok⟩, ⟨cell7129, cell7129_ok⟩, ⟨cell7130, cell7130_ok⟩, ⟨cell7131, cell7131_ok⟩, ⟨cell7132, cell7132_ok⟩, ⟨cell7133, cell7133_ok⟩, ⟨cell7134, cell7134_ok⟩, ⟨cell7135, cell7135_ok⟩, ⟨cell7136, cell7136_ok⟩, ⟨cell7137, cell7137_ok⟩, ⟨cell7138, cell7138_ok⟩, ⟨cell7139, cell7139_ok⟩],
  #[⟨cell7140, cell7140_ok⟩, ⟨cell7141, cell7141_ok⟩, ⟨cell7142, cell7142_ok⟩, ⟨cell7143, cell7143_ok⟩, ⟨cell7144, cell7144_ok⟩, ⟨cell7145, cell7145_ok⟩, ⟨cell7146, cell7146_ok⟩, ⟨cell7147, cell7147_ok⟩, ⟨cell7148, cell7148_ok⟩, ⟨cell7149, cell7149_ok⟩, ⟨cell7150, cell7150_ok⟩, ⟨cell7151, cell7151_ok⟩],
  #[⟨cell7152, cell7152_ok⟩, ⟨cell7153, cell7153_ok⟩, ⟨cell7154, cell7154_ok⟩, ⟨cell7155, cell7155_ok⟩, ⟨cell7156, cell7156_ok⟩, ⟨cell7157, cell7157_ok⟩, ⟨cell7158, cell7158_ok⟩, ⟨cell7159, cell7159_ok⟩, ⟨cell7160, cell7160_ok⟩, ⟨cell7161, cell7161_ok⟩, ⟨cell7162, cell7162_ok⟩, ⟨cell7163, cell7163_ok⟩],
  #[⟨cell7164, cell7164_ok⟩, ⟨cell7165, cell7165_ok⟩, ⟨cell7166, cell7166_ok⟩, ⟨cell7167, cell7167_ok⟩, ⟨cell7168, cell7168_ok⟩, ⟨cell7169, cell7169_ok⟩, ⟨cell7170, cell7170_ok⟩, ⟨cell7171, cell7171_ok⟩, ⟨cell7172, cell7172_ok⟩, ⟨cell7173, cell7173_ok⟩, ⟨cell7174, cell7174_ok⟩, ⟨cell7175, cell7175_ok⟩],
  #[⟨cell7176, cell7176_ok⟩, ⟨cell7177, cell7177_ok⟩, ⟨cell7178, cell7178_ok⟩, ⟨cell7179, cell7179_ok⟩, ⟨cell7180, cell7180_ok⟩, ⟨cell7181, cell7181_ok⟩, ⟨cell7182, cell7182_ok⟩, ⟨cell7183, cell7183_ok⟩, ⟨cell7184, cell7184_ok⟩, ⟨cell7185, cell7185_ok⟩, ⟨cell7186, cell7186_ok⟩, ⟨cell7187, cell7187_ok⟩],
  #[⟨cell7188, cell7188_ok⟩, ⟨cell7189, cell7189_ok⟩, ⟨cell7190, cell7190_ok⟩, ⟨cell7191, cell7191_ok⟩, ⟨cell7192, cell7192_ok⟩, ⟨cell7193, cell7193_ok⟩, ⟨cell7194, cell7194_ok⟩, ⟨cell7195, cell7195_ok⟩, ⟨cell7196, cell7196_ok⟩, ⟨cell7197, cell7197_ok⟩, ⟨cell7198, cell7198_ok⟩, ⟨cell7199, cell7199_ok⟩],
  #[⟨cell7200, cell7200_ok⟩, ⟨cell7201, cell7201_ok⟩, ⟨cell7202, cell7202_ok⟩, ⟨cell7203, cell7203_ok⟩, ⟨cell7204, cell7204_ok⟩, ⟨cell7205, cell7205_ok⟩, ⟨cell7206, cell7206_ok⟩, ⟨cell7207, cell7207_ok⟩, ⟨cell7208, cell7208_ok⟩, ⟨cell7209, cell7209_ok⟩, ⟨cell7210, cell7210_ok⟩, ⟨cell7211, cell7211_ok⟩],
  #[⟨cell7212, cell7212_ok⟩, ⟨cell7213, cell7213_ok⟩, ⟨cell7214, cell7214_ok⟩, ⟨cell7215, cell7215_ok⟩, ⟨cell7216, cell7216_ok⟩, ⟨cell7217, cell7217_ok⟩, ⟨cell7218, cell7218_ok⟩, ⟨cell7219, cell7219_ok⟩, ⟨cell7220, cell7220_ok⟩, ⟨cell7221, cell7221_ok⟩, ⟨cell7222, cell7222_ok⟩, ⟨cell7223, cell7223_ok⟩],
  #[⟨cell7224, cell7224_ok⟩, ⟨cell7225, cell7225_ok⟩, ⟨cell7226, cell7226_ok⟩, ⟨cell7227, cell7227_ok⟩, ⟨cell7228, cell7228_ok⟩, ⟨cell7229, cell7229_ok⟩, ⟨cell7230, cell7230_ok⟩, ⟨cell7231, cell7231_ok⟩, ⟨cell7232, cell7232_ok⟩, ⟨cell7233, cell7233_ok⟩, ⟨cell7234, cell7234_ok⟩, ⟨cell7235, cell7235_ok⟩],
  #[⟨cell7236, cell7236_ok⟩, ⟨cell7237, cell7237_ok⟩, ⟨cell7238, cell7238_ok⟩, ⟨cell7239, cell7239_ok⟩, ⟨cell7240, cell7240_ok⟩, ⟨cell7241, cell7241_ok⟩, ⟨cell7242, cell7242_ok⟩, ⟨cell7243, cell7243_ok⟩, ⟨cell7244, cell7244_ok⟩, ⟨cell7245, cell7245_ok⟩, ⟨cell7246, cell7246_ok⟩, ⟨cell7247, cell7247_ok⟩],
  #[⟨cell7248, cell7248_ok⟩, ⟨cell7249, cell7249_ok⟩, ⟨cell7250, cell7250_ok⟩, ⟨cell7251, cell7251_ok⟩, ⟨cell7252, cell7252_ok⟩, ⟨cell7253, cell7253_ok⟩, ⟨cell7254, cell7254_ok⟩, ⟨cell7255, cell7255_ok⟩, ⟨cell7256, cell7256_ok⟩, ⟨cell7257, cell7257_ok⟩, ⟨cell7258, cell7258_ok⟩, ⟨cell7259, cell7259_ok⟩],
  #[⟨cell7260, cell7260_ok⟩, ⟨cell7261, cell7261_ok⟩, ⟨cell7262, cell7262_ok⟩, ⟨cell7263, cell7263_ok⟩, ⟨cell7264, cell7264_ok⟩, ⟨cell7265, cell7265_ok⟩, ⟨cell7266, cell7266_ok⟩, ⟨cell7267, cell7267_ok⟩, ⟨cell7268, cell7268_ok⟩, ⟨cell7269, cell7269_ok⟩, ⟨cell7270, cell7270_ok⟩, ⟨cell7271, cell7271_ok⟩],
  #[⟨cell7272, cell7272_ok⟩, ⟨cell7273, cell7273_ok⟩, ⟨cell7274, cell7274_ok⟩, ⟨cell7275, cell7275_ok⟩, ⟨cell7276, cell7276_ok⟩, ⟨cell7277, cell7277_ok⟩, ⟨cell7278, cell7278_ok⟩, ⟨cell7279, cell7279_ok⟩, ⟨cell7280, cell7280_ok⟩, ⟨cell7281, cell7281_ok⟩, ⟨cell7282, cell7282_ok⟩, ⟨cell7283, cell7283_ok⟩],
  #[⟨cell7284, cell7284_ok⟩, ⟨cell7285, cell7285_ok⟩, ⟨cell7286, cell7286_ok⟩, ⟨cell7287, cell7287_ok⟩, ⟨cell7288, cell7288_ok⟩, ⟨cell7289, cell7289_ok⟩, ⟨cell7290, cell7290_ok⟩, ⟨cell7291, cell7291_ok⟩, ⟨cell7292, cell7292_ok⟩, ⟨cell7293, cell7293_ok⟩, ⟨cell7294, cell7294_ok⟩, ⟨cell7295, cell7295_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-6912
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell6912, cell6912_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok6912 : checkRange 6912 agrees 32 = true := by decide +kernel

private theorem ok6944 : checkRange 6944 agrees 32 = true := by decide +kernel

private theorem ok6976 : checkRange 6976 agrees 32 = true := by decide +kernel

private theorem ok7008 : checkRange 7008 agrees 32 = true := by decide +kernel

private theorem ok7040 : checkRange 7040 agrees 32 = true := by decide +kernel

private theorem ok7072 : checkRange 7072 agrees 32 = true := by decide +kernel

private theorem ok7104 : checkRange 7104 agrees 32 = true := by decide +kernel

private theorem ok7136 : checkRange 7136 agrees 32 = true := by decide +kernel

private theorem ok7168 : checkRange 7168 agrees 32 = true := by decide +kernel

private theorem ok7200 : checkRange 7200 agrees 32 = true := by decide +kernel

private theorem ok7232 : checkRange 7232 agrees 32 = true := by decide +kernel

private theorem ok7264 : checkRange 7264 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 6912 agrees 384 = true :=
  (checked_append 6912 agrees 192 192
    (checked_append 6912 agrees 96 96
    (checked_append 6912 agrees 32 64
    ok6912 (checked_append 6944 agrees 32 32
    ok6944 ok6976)) (checked_append 7008 agrees 32 64
    ok7008 (checked_append 7040 agrees 32 32
    ok7040 ok7072))) (checked_append 7104 agrees 96 96
    (checked_append 7104 agrees 32 64
    ok7104 (checked_append 7136 agrees 32 32
    ok7136 ok7168)) (checked_append 7200 agrees 32 64
    ok7200 (checked_append 7232 agrees 32 32
    ok7232 ok7264))))

theorem supply (j : Nat) (hlo : 6912 ≤ j) (hhi : j < 7296) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 6912 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From6912
end QatlibOpenQuestions.MUB6.TaoRefined
