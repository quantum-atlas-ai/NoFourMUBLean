module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From5760
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [5760,6144)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From5760

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_5760_6144

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell5760, cell5760_ok⟩, ⟨cell5761, cell5761_ok⟩, ⟨cell5762, cell5762_ok⟩, ⟨cell5763, cell5763_ok⟩, ⟨cell5764, cell5764_ok⟩, ⟨cell5765, cell5765_ok⟩, ⟨cell5766, cell5766_ok⟩, ⟨cell5767, cell5767_ok⟩, ⟨cell5768, cell5768_ok⟩, ⟨cell5769, cell5769_ok⟩, ⟨cell5770, cell5770_ok⟩, ⟨cell5771, cell5771_ok⟩],
  #[⟨cell5772, cell5772_ok⟩, ⟨cell5773, cell5773_ok⟩, ⟨cell5774, cell5774_ok⟩, ⟨cell5775, cell5775_ok⟩, ⟨cell5776, cell5776_ok⟩, ⟨cell5777, cell5777_ok⟩, ⟨cell5778, cell5778_ok⟩, ⟨cell5779, cell5779_ok⟩, ⟨cell5780, cell5780_ok⟩, ⟨cell5781, cell5781_ok⟩, ⟨cell5782, cell5782_ok⟩, ⟨cell5783, cell5783_ok⟩],
  #[⟨cell5784, cell5784_ok⟩, ⟨cell5785, cell5785_ok⟩, ⟨cell5786, cell5786_ok⟩, ⟨cell5787, cell5787_ok⟩, ⟨cell5788, cell5788_ok⟩, ⟨cell5789, cell5789_ok⟩, ⟨cell5790, cell5790_ok⟩, ⟨cell5791, cell5791_ok⟩, ⟨cell5792, cell5792_ok⟩, ⟨cell5793, cell5793_ok⟩, ⟨cell5794, cell5794_ok⟩, ⟨cell5795, cell5795_ok⟩],
  #[⟨cell5796, cell5796_ok⟩, ⟨cell5797, cell5797_ok⟩, ⟨cell5798, cell5798_ok⟩, ⟨cell5799, cell5799_ok⟩, ⟨cell5800, cell5800_ok⟩, ⟨cell5801, cell5801_ok⟩, ⟨cell5802, cell5802_ok⟩, ⟨cell5803, cell5803_ok⟩, ⟨cell5804, cell5804_ok⟩, ⟨cell5805, cell5805_ok⟩, ⟨cell5806, cell5806_ok⟩, ⟨cell5807, cell5807_ok⟩],
  #[⟨cell5808, cell5808_ok⟩, ⟨cell5809, cell5809_ok⟩, ⟨cell5810, cell5810_ok⟩, ⟨cell5811, cell5811_ok⟩, ⟨cell5812, cell5812_ok⟩, ⟨cell5813, cell5813_ok⟩, ⟨cell5814, cell5814_ok⟩, ⟨cell5815, cell5815_ok⟩, ⟨cell5816, cell5816_ok⟩, ⟨cell5817, cell5817_ok⟩, ⟨cell5818, cell5818_ok⟩, ⟨cell5819, cell5819_ok⟩],
  #[⟨cell5820, cell5820_ok⟩, ⟨cell5821, cell5821_ok⟩, ⟨cell5822, cell5822_ok⟩, ⟨cell5823, cell5823_ok⟩, ⟨cell5824, cell5824_ok⟩, ⟨cell5825, cell5825_ok⟩, ⟨cell5826, cell5826_ok⟩, ⟨cell5827, cell5827_ok⟩, ⟨cell5828, cell5828_ok⟩, ⟨cell5829, cell5829_ok⟩, ⟨cell5830, cell5830_ok⟩, ⟨cell5831, cell5831_ok⟩],
  #[⟨cell5832, cell5832_ok⟩, ⟨cell5833, cell5833_ok⟩, ⟨cell5834, cell5834_ok⟩, ⟨cell5835, cell5835_ok⟩, ⟨cell5836, cell5836_ok⟩, ⟨cell5837, cell5837_ok⟩, ⟨cell5838, cell5838_ok⟩, ⟨cell5839, cell5839_ok⟩, ⟨cell5840, cell5840_ok⟩, ⟨cell5841, cell5841_ok⟩, ⟨cell5842, cell5842_ok⟩, ⟨cell5843, cell5843_ok⟩],
  #[⟨cell5844, cell5844_ok⟩, ⟨cell5845, cell5845_ok⟩, ⟨cell5846, cell5846_ok⟩, ⟨cell5847, cell5847_ok⟩, ⟨cell5848, cell5848_ok⟩, ⟨cell5849, cell5849_ok⟩, ⟨cell5850, cell5850_ok⟩, ⟨cell5851, cell5851_ok⟩, ⟨cell5852, cell5852_ok⟩, ⟨cell5853, cell5853_ok⟩, ⟨cell5854, cell5854_ok⟩, ⟨cell5855, cell5855_ok⟩],
  #[⟨cell5856, cell5856_ok⟩, ⟨cell5857, cell5857_ok⟩, ⟨cell5858, cell5858_ok⟩, ⟨cell5859, cell5859_ok⟩, ⟨cell5860, cell5860_ok⟩, ⟨cell5861, cell5861_ok⟩, ⟨cell5862, cell5862_ok⟩, ⟨cell5863, cell5863_ok⟩, ⟨cell5864, cell5864_ok⟩, ⟨cell5865, cell5865_ok⟩, ⟨cell5866, cell5866_ok⟩, ⟨cell5867, cell5867_ok⟩],
  #[⟨cell5868, cell5868_ok⟩, ⟨cell5869, cell5869_ok⟩, ⟨cell5870, cell5870_ok⟩, ⟨cell5871, cell5871_ok⟩, ⟨cell5872, cell5872_ok⟩, ⟨cell5873, cell5873_ok⟩, ⟨cell5874, cell5874_ok⟩, ⟨cell5875, cell5875_ok⟩, ⟨cell5876, cell5876_ok⟩, ⟨cell5877, cell5877_ok⟩, ⟨cell5878, cell5878_ok⟩, ⟨cell5879, cell5879_ok⟩],
  #[⟨cell5880, cell5880_ok⟩, ⟨cell5881, cell5881_ok⟩, ⟨cell5882, cell5882_ok⟩, ⟨cell5883, cell5883_ok⟩, ⟨cell5884, cell5884_ok⟩, ⟨cell5885, cell5885_ok⟩, ⟨cell5886, cell5886_ok⟩, ⟨cell5887, cell5887_ok⟩, ⟨cell5888, cell5888_ok⟩, ⟨cell5889, cell5889_ok⟩, ⟨cell5890, cell5890_ok⟩, ⟨cell5891, cell5891_ok⟩],
  #[⟨cell5892, cell5892_ok⟩, ⟨cell5893, cell5893_ok⟩, ⟨cell5894, cell5894_ok⟩, ⟨cell5895, cell5895_ok⟩, ⟨cell5896, cell5896_ok⟩, ⟨cell5897, cell5897_ok⟩, ⟨cell5898, cell5898_ok⟩, ⟨cell5899, cell5899_ok⟩, ⟨cell5900, cell5900_ok⟩, ⟨cell5901, cell5901_ok⟩, ⟨cell5902, cell5902_ok⟩, ⟨cell5903, cell5903_ok⟩],
  #[⟨cell5904, cell5904_ok⟩, ⟨cell5905, cell5905_ok⟩, ⟨cell5906, cell5906_ok⟩, ⟨cell5907, cell5907_ok⟩, ⟨cell5908, cell5908_ok⟩, ⟨cell5909, cell5909_ok⟩, ⟨cell5910, cell5910_ok⟩, ⟨cell5911, cell5911_ok⟩, ⟨cell5912, cell5912_ok⟩, ⟨cell5913, cell5913_ok⟩, ⟨cell5914, cell5914_ok⟩, ⟨cell5915, cell5915_ok⟩],
  #[⟨cell5916, cell5916_ok⟩, ⟨cell5917, cell5917_ok⟩, ⟨cell5918, cell5918_ok⟩, ⟨cell5919, cell5919_ok⟩, ⟨cell5920, cell5920_ok⟩, ⟨cell5921, cell5921_ok⟩, ⟨cell5922, cell5922_ok⟩, ⟨cell5923, cell5923_ok⟩, ⟨cell5924, cell5924_ok⟩, ⟨cell5925, cell5925_ok⟩, ⟨cell5926, cell5926_ok⟩, ⟨cell5927, cell5927_ok⟩],
  #[⟨cell5928, cell5928_ok⟩, ⟨cell5929, cell5929_ok⟩, ⟨cell5930, cell5930_ok⟩, ⟨cell5931, cell5931_ok⟩, ⟨cell5932, cell5932_ok⟩, ⟨cell5933, cell5933_ok⟩, ⟨cell5934, cell5934_ok⟩, ⟨cell5935, cell5935_ok⟩, ⟨cell5936, cell5936_ok⟩, ⟨cell5937, cell5937_ok⟩, ⟨cell5938, cell5938_ok⟩, ⟨cell5939, cell5939_ok⟩],
  #[⟨cell5940, cell5940_ok⟩, ⟨cell5941, cell5941_ok⟩, ⟨cell5942, cell5942_ok⟩, ⟨cell5943, cell5943_ok⟩, ⟨cell5944, cell5944_ok⟩, ⟨cell5945, cell5945_ok⟩, ⟨cell5946, cell5946_ok⟩, ⟨cell5947, cell5947_ok⟩, ⟨cell5948, cell5948_ok⟩, ⟨cell5949, cell5949_ok⟩, ⟨cell5950, cell5950_ok⟩, ⟨cell5951, cell5951_ok⟩],
  #[⟨cell5952, cell5952_ok⟩, ⟨cell5953, cell5953_ok⟩, ⟨cell5954, cell5954_ok⟩, ⟨cell5955, cell5955_ok⟩, ⟨cell5956, cell5956_ok⟩, ⟨cell5957, cell5957_ok⟩, ⟨cell5958, cell5958_ok⟩, ⟨cell5959, cell5959_ok⟩, ⟨cell5960, cell5960_ok⟩, ⟨cell5961, cell5961_ok⟩, ⟨cell5962, cell5962_ok⟩, ⟨cell5963, cell5963_ok⟩],
  #[⟨cell5964, cell5964_ok⟩, ⟨cell5965, cell5965_ok⟩, ⟨cell5966, cell5966_ok⟩, ⟨cell5967, cell5967_ok⟩, ⟨cell5968, cell5968_ok⟩, ⟨cell5969, cell5969_ok⟩, ⟨cell5970, cell5970_ok⟩, ⟨cell5971, cell5971_ok⟩, ⟨cell5972, cell5972_ok⟩, ⟨cell5973, cell5973_ok⟩, ⟨cell5974, cell5974_ok⟩, ⟨cell5975, cell5975_ok⟩],
  #[⟨cell5976, cell5976_ok⟩, ⟨cell5977, cell5977_ok⟩, ⟨cell5978, cell5978_ok⟩, ⟨cell5979, cell5979_ok⟩, ⟨cell5980, cell5980_ok⟩, ⟨cell5981, cell5981_ok⟩, ⟨cell5982, cell5982_ok⟩, ⟨cell5983, cell5983_ok⟩, ⟨cell5984, cell5984_ok⟩, ⟨cell5985, cell5985_ok⟩, ⟨cell5986, cell5986_ok⟩, ⟨cell5987, cell5987_ok⟩],
  #[⟨cell5988, cell5988_ok⟩, ⟨cell5989, cell5989_ok⟩, ⟨cell5990, cell5990_ok⟩, ⟨cell5991, cell5991_ok⟩, ⟨cell5992, cell5992_ok⟩, ⟨cell5993, cell5993_ok⟩, ⟨cell5994, cell5994_ok⟩, ⟨cell5995, cell5995_ok⟩, ⟨cell5996, cell5996_ok⟩, ⟨cell5997, cell5997_ok⟩, ⟨cell5998, cell5998_ok⟩, ⟨cell5999, cell5999_ok⟩],
  #[⟨cell6000, cell6000_ok⟩, ⟨cell6001, cell6001_ok⟩, ⟨cell6002, cell6002_ok⟩, ⟨cell6003, cell6003_ok⟩, ⟨cell6004, cell6004_ok⟩, ⟨cell6005, cell6005_ok⟩, ⟨cell6006, cell6006_ok⟩, ⟨cell6007, cell6007_ok⟩, ⟨cell6008, cell6008_ok⟩, ⟨cell6009, cell6009_ok⟩, ⟨cell6010, cell6010_ok⟩, ⟨cell6011, cell6011_ok⟩],
  #[⟨cell6012, cell6012_ok⟩, ⟨cell6013, cell6013_ok⟩, ⟨cell6014, cell6014_ok⟩, ⟨cell6015, cell6015_ok⟩, ⟨cell6016, cell6016_ok⟩, ⟨cell6017, cell6017_ok⟩, ⟨cell6018, cell6018_ok⟩, ⟨cell6019, cell6019_ok⟩, ⟨cell6020, cell6020_ok⟩, ⟨cell6021, cell6021_ok⟩, ⟨cell6022, cell6022_ok⟩, ⟨cell6023, cell6023_ok⟩],
  #[⟨cell6024, cell6024_ok⟩, ⟨cell6025, cell6025_ok⟩, ⟨cell6026, cell6026_ok⟩, ⟨cell6027, cell6027_ok⟩, ⟨cell6028, cell6028_ok⟩, ⟨cell6029, cell6029_ok⟩, ⟨cell6030, cell6030_ok⟩, ⟨cell6031, cell6031_ok⟩, ⟨cell6032, cell6032_ok⟩, ⟨cell6033, cell6033_ok⟩, ⟨cell6034, cell6034_ok⟩, ⟨cell6035, cell6035_ok⟩],
  #[⟨cell6036, cell6036_ok⟩, ⟨cell6037, cell6037_ok⟩, ⟨cell6038, cell6038_ok⟩, ⟨cell6039, cell6039_ok⟩, ⟨cell6040, cell6040_ok⟩, ⟨cell6041, cell6041_ok⟩, ⟨cell6042, cell6042_ok⟩, ⟨cell6043, cell6043_ok⟩, ⟨cell6044, cell6044_ok⟩, ⟨cell6045, cell6045_ok⟩, ⟨cell6046, cell6046_ok⟩, ⟨cell6047, cell6047_ok⟩],
  #[⟨cell6048, cell6048_ok⟩, ⟨cell6049, cell6049_ok⟩, ⟨cell6050, cell6050_ok⟩, ⟨cell6051, cell6051_ok⟩, ⟨cell6052, cell6052_ok⟩, ⟨cell6053, cell6053_ok⟩, ⟨cell6054, cell6054_ok⟩, ⟨cell6055, cell6055_ok⟩, ⟨cell6056, cell6056_ok⟩, ⟨cell6057, cell6057_ok⟩, ⟨cell6058, cell6058_ok⟩, ⟨cell6059, cell6059_ok⟩],
  #[⟨cell6060, cell6060_ok⟩, ⟨cell6061, cell6061_ok⟩, ⟨cell6062, cell6062_ok⟩, ⟨cell6063, cell6063_ok⟩, ⟨cell6064, cell6064_ok⟩, ⟨cell6065, cell6065_ok⟩, ⟨cell6066, cell6066_ok⟩, ⟨cell6067, cell6067_ok⟩, ⟨cell6068, cell6068_ok⟩, ⟨cell6069, cell6069_ok⟩, ⟨cell6070, cell6070_ok⟩, ⟨cell6071, cell6071_ok⟩],
  #[⟨cell6072, cell6072_ok⟩, ⟨cell6073, cell6073_ok⟩, ⟨cell6074, cell6074_ok⟩, ⟨cell6075, cell6075_ok⟩, ⟨cell6076, cell6076_ok⟩, ⟨cell6077, cell6077_ok⟩, ⟨cell6078, cell6078_ok⟩, ⟨cell6079, cell6079_ok⟩, ⟨cell6080, cell6080_ok⟩, ⟨cell6081, cell6081_ok⟩, ⟨cell6082, cell6082_ok⟩, ⟨cell6083, cell6083_ok⟩],
  #[⟨cell6084, cell6084_ok⟩, ⟨cell6085, cell6085_ok⟩, ⟨cell6086, cell6086_ok⟩, ⟨cell6087, cell6087_ok⟩, ⟨cell6088, cell6088_ok⟩, ⟨cell6089, cell6089_ok⟩, ⟨cell6090, cell6090_ok⟩, ⟨cell6091, cell6091_ok⟩, ⟨cell6092, cell6092_ok⟩, ⟨cell6093, cell6093_ok⟩, ⟨cell6094, cell6094_ok⟩, ⟨cell6095, cell6095_ok⟩],
  #[⟨cell6096, cell6096_ok⟩, ⟨cell6097, cell6097_ok⟩, ⟨cell6098, cell6098_ok⟩, ⟨cell6099, cell6099_ok⟩, ⟨cell6100, cell6100_ok⟩, ⟨cell6101, cell6101_ok⟩, ⟨cell6102, cell6102_ok⟩, ⟨cell6103, cell6103_ok⟩, ⟨cell6104, cell6104_ok⟩, ⟨cell6105, cell6105_ok⟩, ⟨cell6106, cell6106_ok⟩, ⟨cell6107, cell6107_ok⟩],
  #[⟨cell6108, cell6108_ok⟩, ⟨cell6109, cell6109_ok⟩, ⟨cell6110, cell6110_ok⟩, ⟨cell6111, cell6111_ok⟩, ⟨cell6112, cell6112_ok⟩, ⟨cell6113, cell6113_ok⟩, ⟨cell6114, cell6114_ok⟩, ⟨cell6115, cell6115_ok⟩, ⟨cell6116, cell6116_ok⟩, ⟨cell6117, cell6117_ok⟩, ⟨cell6118, cell6118_ok⟩, ⟨cell6119, cell6119_ok⟩],
  #[⟨cell6120, cell6120_ok⟩, ⟨cell6121, cell6121_ok⟩, ⟨cell6122, cell6122_ok⟩, ⟨cell6123, cell6123_ok⟩, ⟨cell6124, cell6124_ok⟩, ⟨cell6125, cell6125_ok⟩, ⟨cell6126, cell6126_ok⟩, ⟨cell6127, cell6127_ok⟩, ⟨cell6128, cell6128_ok⟩, ⟨cell6129, cell6129_ok⟩, ⟨cell6130, cell6130_ok⟩, ⟨cell6131, cell6131_ok⟩],
  #[⟨cell6132, cell6132_ok⟩, ⟨cell6133, cell6133_ok⟩, ⟨cell6134, cell6134_ok⟩, ⟨cell6135, cell6135_ok⟩, ⟨cell6136, cell6136_ok⟩, ⟨cell6137, cell6137_ok⟩, ⟨cell6138, cell6138_ok⟩, ⟨cell6139, cell6139_ok⟩, ⟨cell6140, cell6140_ok⟩, ⟨cell6141, cell6141_ok⟩, ⟨cell6142, cell6142_ok⟩, ⟨cell6143, cell6143_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-5760
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell5760, cell5760_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok5760 : checkRange 5760 agrees 32 = true := by decide +kernel

private theorem ok5792 : checkRange 5792 agrees 32 = true := by decide +kernel

private theorem ok5824 : checkRange 5824 agrees 32 = true := by decide +kernel

private theorem ok5856 : checkRange 5856 agrees 32 = true := by decide +kernel

private theorem ok5888 : checkRange 5888 agrees 32 = true := by decide +kernel

private theorem ok5920 : checkRange 5920 agrees 32 = true := by decide +kernel

private theorem ok5952 : checkRange 5952 agrees 32 = true := by decide +kernel

private theorem ok5984 : checkRange 5984 agrees 32 = true := by decide +kernel

private theorem ok6016 : checkRange 6016 agrees 32 = true := by decide +kernel

private theorem ok6048 : checkRange 6048 agrees 32 = true := by decide +kernel

private theorem ok6080 : checkRange 6080 agrees 32 = true := by decide +kernel

private theorem ok6112 : checkRange 6112 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 5760 agrees 384 = true :=
  (checked_append 5760 agrees 192 192
    (checked_append 5760 agrees 96 96
    (checked_append 5760 agrees 32 64
    ok5760 (checked_append 5792 agrees 32 32
    ok5792 ok5824)) (checked_append 5856 agrees 32 64
    ok5856 (checked_append 5888 agrees 32 32
    ok5888 ok5920))) (checked_append 5952 agrees 96 96
    (checked_append 5952 agrees 32 64
    ok5952 (checked_append 5984 agrees 32 32
    ok5984 ok6016)) (checked_append 6048 agrees 32 64
    ok6048 (checked_append 6080 agrees 32 32
    ok6080 ok6112))))

theorem supply (j : Nat) (hlo : 5760 ≤ j) (hhi : j < 6144) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 5760 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From5760
end QatlibOpenQuestions.MUB6.TaoRefined
