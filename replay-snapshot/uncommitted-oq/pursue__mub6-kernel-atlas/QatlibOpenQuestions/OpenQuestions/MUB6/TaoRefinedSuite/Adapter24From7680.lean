module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From7680
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [7680,8064)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From7680

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_7680_8064

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell7680, cell7680_ok⟩, ⟨cell7681, cell7681_ok⟩, ⟨cell7682, cell7682_ok⟩, ⟨cell7683, cell7683_ok⟩, ⟨cell7684, cell7684_ok⟩, ⟨cell7685, cell7685_ok⟩, ⟨cell7686, cell7686_ok⟩, ⟨cell7687, cell7687_ok⟩, ⟨cell7688, cell7688_ok⟩, ⟨cell7689, cell7689_ok⟩, ⟨cell7690, cell7690_ok⟩, ⟨cell7691, cell7691_ok⟩],
  #[⟨cell7692, cell7692_ok⟩, ⟨cell7693, cell7693_ok⟩, ⟨cell7694, cell7694_ok⟩, ⟨cell7695, cell7695_ok⟩, ⟨cell7696, cell7696_ok⟩, ⟨cell7697, cell7697_ok⟩, ⟨cell7698, cell7698_ok⟩, ⟨cell7699, cell7699_ok⟩, ⟨cell7700, cell7700_ok⟩, ⟨cell7701, cell7701_ok⟩, ⟨cell7702, cell7702_ok⟩, ⟨cell7703, cell7703_ok⟩],
  #[⟨cell7704, cell7704_ok⟩, ⟨cell7705, cell7705_ok⟩, ⟨cell7706, cell7706_ok⟩, ⟨cell7707, cell7707_ok⟩, ⟨cell7708, cell7708_ok⟩, ⟨cell7709, cell7709_ok⟩, ⟨cell7710, cell7710_ok⟩, ⟨cell7711, cell7711_ok⟩, ⟨cell7712, cell7712_ok⟩, ⟨cell7713, cell7713_ok⟩, ⟨cell7714, cell7714_ok⟩, ⟨cell7715, cell7715_ok⟩],
  #[⟨cell7716, cell7716_ok⟩, ⟨cell7717, cell7717_ok⟩, ⟨cell7718, cell7718_ok⟩, ⟨cell7719, cell7719_ok⟩, ⟨cell7720, cell7720_ok⟩, ⟨cell7721, cell7721_ok⟩, ⟨cell7722, cell7722_ok⟩, ⟨cell7723, cell7723_ok⟩, ⟨cell7724, cell7724_ok⟩, ⟨cell7725, cell7725_ok⟩, ⟨cell7726, cell7726_ok⟩, ⟨cell7727, cell7727_ok⟩],
  #[⟨cell7728, cell7728_ok⟩, ⟨cell7729, cell7729_ok⟩, ⟨cell7730, cell7730_ok⟩, ⟨cell7731, cell7731_ok⟩, ⟨cell7732, cell7732_ok⟩, ⟨cell7733, cell7733_ok⟩, ⟨cell7734, cell7734_ok⟩, ⟨cell7735, cell7735_ok⟩, ⟨cell7736, cell7736_ok⟩, ⟨cell7737, cell7737_ok⟩, ⟨cell7738, cell7738_ok⟩, ⟨cell7739, cell7739_ok⟩],
  #[⟨cell7740, cell7740_ok⟩, ⟨cell7741, cell7741_ok⟩, ⟨cell7742, cell7742_ok⟩, ⟨cell7743, cell7743_ok⟩, ⟨cell7744, cell7744_ok⟩, ⟨cell7745, cell7745_ok⟩, ⟨cell7746, cell7746_ok⟩, ⟨cell7747, cell7747_ok⟩, ⟨cell7748, cell7748_ok⟩, ⟨cell7749, cell7749_ok⟩, ⟨cell7750, cell7750_ok⟩, ⟨cell7751, cell7751_ok⟩],
  #[⟨cell7752, cell7752_ok⟩, ⟨cell7753, cell7753_ok⟩, ⟨cell7754, cell7754_ok⟩, ⟨cell7755, cell7755_ok⟩, ⟨cell7756, cell7756_ok⟩, ⟨cell7757, cell7757_ok⟩, ⟨cell7758, cell7758_ok⟩, ⟨cell7759, cell7759_ok⟩, ⟨cell7760, cell7760_ok⟩, ⟨cell7761, cell7761_ok⟩, ⟨cell7762, cell7762_ok⟩, ⟨cell7763, cell7763_ok⟩],
  #[⟨cell7764, cell7764_ok⟩, ⟨cell7765, cell7765_ok⟩, ⟨cell7766, cell7766_ok⟩, ⟨cell7767, cell7767_ok⟩, ⟨cell7768, cell7768_ok⟩, ⟨cell7769, cell7769_ok⟩, ⟨cell7770, cell7770_ok⟩, ⟨cell7771, cell7771_ok⟩, ⟨cell7772, cell7772_ok⟩, ⟨cell7773, cell7773_ok⟩, ⟨cell7774, cell7774_ok⟩, ⟨cell7775, cell7775_ok⟩],
  #[⟨cell7776, cell7776_ok⟩, ⟨cell7777, cell7777_ok⟩, ⟨cell7778, cell7778_ok⟩, ⟨cell7779, cell7779_ok⟩, ⟨cell7780, cell7780_ok⟩, ⟨cell7781, cell7781_ok⟩, ⟨cell7782, cell7782_ok⟩, ⟨cell7783, cell7783_ok⟩, ⟨cell7784, cell7784_ok⟩, ⟨cell7785, cell7785_ok⟩, ⟨cell7786, cell7786_ok⟩, ⟨cell7787, cell7787_ok⟩],
  #[⟨cell7788, cell7788_ok⟩, ⟨cell7789, cell7789_ok⟩, ⟨cell7790, cell7790_ok⟩, ⟨cell7791, cell7791_ok⟩, ⟨cell7792, cell7792_ok⟩, ⟨cell7793, cell7793_ok⟩, ⟨cell7794, cell7794_ok⟩, ⟨cell7795, cell7795_ok⟩, ⟨cell7796, cell7796_ok⟩, ⟨cell7797, cell7797_ok⟩, ⟨cell7798, cell7798_ok⟩, ⟨cell7799, cell7799_ok⟩],
  #[⟨cell7800, cell7800_ok⟩, ⟨cell7801, cell7801_ok⟩, ⟨cell7802, cell7802_ok⟩, ⟨cell7803, cell7803_ok⟩, ⟨cell7804, cell7804_ok⟩, ⟨cell7805, cell7805_ok⟩, ⟨cell7806, cell7806_ok⟩, ⟨cell7807, cell7807_ok⟩, ⟨cell7808, cell7808_ok⟩, ⟨cell7809, cell7809_ok⟩, ⟨cell7810, cell7810_ok⟩, ⟨cell7811, cell7811_ok⟩],
  #[⟨cell7812, cell7812_ok⟩, ⟨cell7813, cell7813_ok⟩, ⟨cell7814, cell7814_ok⟩, ⟨cell7815, cell7815_ok⟩, ⟨cell7816, cell7816_ok⟩, ⟨cell7817, cell7817_ok⟩, ⟨cell7818, cell7818_ok⟩, ⟨cell7819, cell7819_ok⟩, ⟨cell7820, cell7820_ok⟩, ⟨cell7821, cell7821_ok⟩, ⟨cell7822, cell7822_ok⟩, ⟨cell7823, cell7823_ok⟩],
  #[⟨cell7824, cell7824_ok⟩, ⟨cell7825, cell7825_ok⟩, ⟨cell7826, cell7826_ok⟩, ⟨cell7827, cell7827_ok⟩, ⟨cell7828, cell7828_ok⟩, ⟨cell7829, cell7829_ok⟩, ⟨cell7830, cell7830_ok⟩, ⟨cell7831, cell7831_ok⟩, ⟨cell7832, cell7832_ok⟩, ⟨cell7833, cell7833_ok⟩, ⟨cell7834, cell7834_ok⟩, ⟨cell7835, cell7835_ok⟩],
  #[⟨cell7836, cell7836_ok⟩, ⟨cell7837, cell7837_ok⟩, ⟨cell7838, cell7838_ok⟩, ⟨cell7839, cell7839_ok⟩, ⟨cell7840, cell7840_ok⟩, ⟨cell7841, cell7841_ok⟩, ⟨cell7842, cell7842_ok⟩, ⟨cell7843, cell7843_ok⟩, ⟨cell7844, cell7844_ok⟩, ⟨cell7845, cell7845_ok⟩, ⟨cell7846, cell7846_ok⟩, ⟨cell7847, cell7847_ok⟩],
  #[⟨cell7848, cell7848_ok⟩, ⟨cell7849, cell7849_ok⟩, ⟨cell7850, cell7850_ok⟩, ⟨cell7851, cell7851_ok⟩, ⟨cell7852, cell7852_ok⟩, ⟨cell7853, cell7853_ok⟩, ⟨cell7854, cell7854_ok⟩, ⟨cell7855, cell7855_ok⟩, ⟨cell7856, cell7856_ok⟩, ⟨cell7857, cell7857_ok⟩, ⟨cell7858, cell7858_ok⟩, ⟨cell7859, cell7859_ok⟩],
  #[⟨cell7860, cell7860_ok⟩, ⟨cell7861, cell7861_ok⟩, ⟨cell7862, cell7862_ok⟩, ⟨cell7863, cell7863_ok⟩, ⟨cell7864, cell7864_ok⟩, ⟨cell7865, cell7865_ok⟩, ⟨cell7866, cell7866_ok⟩, ⟨cell7867, cell7867_ok⟩, ⟨cell7868, cell7868_ok⟩, ⟨cell7869, cell7869_ok⟩, ⟨cell7870, cell7870_ok⟩, ⟨cell7871, cell7871_ok⟩],
  #[⟨cell7872, cell7872_ok⟩, ⟨cell7873, cell7873_ok⟩, ⟨cell7874, cell7874_ok⟩, ⟨cell7875, cell7875_ok⟩, ⟨cell7876, cell7876_ok⟩, ⟨cell7877, cell7877_ok⟩, ⟨cell7878, cell7878_ok⟩, ⟨cell7879, cell7879_ok⟩, ⟨cell7880, cell7880_ok⟩, ⟨cell7881, cell7881_ok⟩, ⟨cell7882, cell7882_ok⟩, ⟨cell7883, cell7883_ok⟩],
  #[⟨cell7884, cell7884_ok⟩, ⟨cell7885, cell7885_ok⟩, ⟨cell7886, cell7886_ok⟩, ⟨cell7887, cell7887_ok⟩, ⟨cell7888, cell7888_ok⟩, ⟨cell7889, cell7889_ok⟩, ⟨cell7890, cell7890_ok⟩, ⟨cell7891, cell7891_ok⟩, ⟨cell7892, cell7892_ok⟩, ⟨cell7893, cell7893_ok⟩, ⟨cell7894, cell7894_ok⟩, ⟨cell7895, cell7895_ok⟩],
  #[⟨cell7896, cell7896_ok⟩, ⟨cell7897, cell7897_ok⟩, ⟨cell7898, cell7898_ok⟩, ⟨cell7899, cell7899_ok⟩, ⟨cell7900, cell7900_ok⟩, ⟨cell7901, cell7901_ok⟩, ⟨cell7902, cell7902_ok⟩, ⟨cell7903, cell7903_ok⟩, ⟨cell7904, cell7904_ok⟩, ⟨cell7905, cell7905_ok⟩, ⟨cell7906, cell7906_ok⟩, ⟨cell7907, cell7907_ok⟩],
  #[⟨cell7908, cell7908_ok⟩, ⟨cell7909, cell7909_ok⟩, ⟨cell7910, cell7910_ok⟩, ⟨cell7911, cell7911_ok⟩, ⟨cell7912, cell7912_ok⟩, ⟨cell7913, cell7913_ok⟩, ⟨cell7914, cell7914_ok⟩, ⟨cell7915, cell7915_ok⟩, ⟨cell7916, cell7916_ok⟩, ⟨cell7917, cell7917_ok⟩, ⟨cell7918, cell7918_ok⟩, ⟨cell7919, cell7919_ok⟩],
  #[⟨cell7920, cell7920_ok⟩, ⟨cell7921, cell7921_ok⟩, ⟨cell7922, cell7922_ok⟩, ⟨cell7923, cell7923_ok⟩, ⟨cell7924, cell7924_ok⟩, ⟨cell7925, cell7925_ok⟩, ⟨cell7926, cell7926_ok⟩, ⟨cell7927, cell7927_ok⟩, ⟨cell7928, cell7928_ok⟩, ⟨cell7929, cell7929_ok⟩, ⟨cell7930, cell7930_ok⟩, ⟨cell7931, cell7931_ok⟩],
  #[⟨cell7932, cell7932_ok⟩, ⟨cell7933, cell7933_ok⟩, ⟨cell7934, cell7934_ok⟩, ⟨cell7935, cell7935_ok⟩, ⟨cell7936, cell7936_ok⟩, ⟨cell7937, cell7937_ok⟩, ⟨cell7938, cell7938_ok⟩, ⟨cell7939, cell7939_ok⟩, ⟨cell7940, cell7940_ok⟩, ⟨cell7941, cell7941_ok⟩, ⟨cell7942, cell7942_ok⟩, ⟨cell7943, cell7943_ok⟩],
  #[⟨cell7944, cell7944_ok⟩, ⟨cell7945, cell7945_ok⟩, ⟨cell7946, cell7946_ok⟩, ⟨cell7947, cell7947_ok⟩, ⟨cell7948, cell7948_ok⟩, ⟨cell7949, cell7949_ok⟩, ⟨cell7950, cell7950_ok⟩, ⟨cell7951, cell7951_ok⟩, ⟨cell7952, cell7952_ok⟩, ⟨cell7953, cell7953_ok⟩, ⟨cell7954, cell7954_ok⟩, ⟨cell7955, cell7955_ok⟩],
  #[⟨cell7956, cell7956_ok⟩, ⟨cell7957, cell7957_ok⟩, ⟨cell7958, cell7958_ok⟩, ⟨cell7959, cell7959_ok⟩, ⟨cell7960, cell7960_ok⟩, ⟨cell7961, cell7961_ok⟩, ⟨cell7962, cell7962_ok⟩, ⟨cell7963, cell7963_ok⟩, ⟨cell7964, cell7964_ok⟩, ⟨cell7965, cell7965_ok⟩, ⟨cell7966, cell7966_ok⟩, ⟨cell7967, cell7967_ok⟩],
  #[⟨cell7968, cell7968_ok⟩, ⟨cell7969, cell7969_ok⟩, ⟨cell7970, cell7970_ok⟩, ⟨cell7971, cell7971_ok⟩, ⟨cell7972, cell7972_ok⟩, ⟨cell7973, cell7973_ok⟩, ⟨cell7974, cell7974_ok⟩, ⟨cell7975, cell7975_ok⟩, ⟨cell7976, cell7976_ok⟩, ⟨cell7977, cell7977_ok⟩, ⟨cell7978, cell7978_ok⟩, ⟨cell7979, cell7979_ok⟩],
  #[⟨cell7980, cell7980_ok⟩, ⟨cell7981, cell7981_ok⟩, ⟨cell7982, cell7982_ok⟩, ⟨cell7983, cell7983_ok⟩, ⟨cell7984, cell7984_ok⟩, ⟨cell7985, cell7985_ok⟩, ⟨cell7986, cell7986_ok⟩, ⟨cell7987, cell7987_ok⟩, ⟨cell7988, cell7988_ok⟩, ⟨cell7989, cell7989_ok⟩, ⟨cell7990, cell7990_ok⟩, ⟨cell7991, cell7991_ok⟩],
  #[⟨cell7992, cell7992_ok⟩, ⟨cell7993, cell7993_ok⟩, ⟨cell7994, cell7994_ok⟩, ⟨cell7995, cell7995_ok⟩, ⟨cell7996, cell7996_ok⟩, ⟨cell7997, cell7997_ok⟩, ⟨cell7998, cell7998_ok⟩, ⟨cell7999, cell7999_ok⟩, ⟨cell8000, cell8000_ok⟩, ⟨cell8001, cell8001_ok⟩, ⟨cell8002, cell8002_ok⟩, ⟨cell8003, cell8003_ok⟩],
  #[⟨cell8004, cell8004_ok⟩, ⟨cell8005, cell8005_ok⟩, ⟨cell8006, cell8006_ok⟩, ⟨cell8007, cell8007_ok⟩, ⟨cell8008, cell8008_ok⟩, ⟨cell8009, cell8009_ok⟩, ⟨cell8010, cell8010_ok⟩, ⟨cell8011, cell8011_ok⟩, ⟨cell8012, cell8012_ok⟩, ⟨cell8013, cell8013_ok⟩, ⟨cell8014, cell8014_ok⟩, ⟨cell8015, cell8015_ok⟩],
  #[⟨cell8016, cell8016_ok⟩, ⟨cell8017, cell8017_ok⟩, ⟨cell8018, cell8018_ok⟩, ⟨cell8019, cell8019_ok⟩, ⟨cell8020, cell8020_ok⟩, ⟨cell8021, cell8021_ok⟩, ⟨cell8022, cell8022_ok⟩, ⟨cell8023, cell8023_ok⟩, ⟨cell8024, cell8024_ok⟩, ⟨cell8025, cell8025_ok⟩, ⟨cell8026, cell8026_ok⟩, ⟨cell8027, cell8027_ok⟩],
  #[⟨cell8028, cell8028_ok⟩, ⟨cell8029, cell8029_ok⟩, ⟨cell8030, cell8030_ok⟩, ⟨cell8031, cell8031_ok⟩, ⟨cell8032, cell8032_ok⟩, ⟨cell8033, cell8033_ok⟩, ⟨cell8034, cell8034_ok⟩, ⟨cell8035, cell8035_ok⟩, ⟨cell8036, cell8036_ok⟩, ⟨cell8037, cell8037_ok⟩, ⟨cell8038, cell8038_ok⟩, ⟨cell8039, cell8039_ok⟩],
  #[⟨cell8040, cell8040_ok⟩, ⟨cell8041, cell8041_ok⟩, ⟨cell8042, cell8042_ok⟩, ⟨cell8043, cell8043_ok⟩, ⟨cell8044, cell8044_ok⟩, ⟨cell8045, cell8045_ok⟩, ⟨cell8046, cell8046_ok⟩, ⟨cell8047, cell8047_ok⟩, ⟨cell8048, cell8048_ok⟩, ⟨cell8049, cell8049_ok⟩, ⟨cell8050, cell8050_ok⟩, ⟨cell8051, cell8051_ok⟩],
  #[⟨cell8052, cell8052_ok⟩, ⟨cell8053, cell8053_ok⟩, ⟨cell8054, cell8054_ok⟩, ⟨cell8055, cell8055_ok⟩, ⟨cell8056, cell8056_ok⟩, ⟨cell8057, cell8057_ok⟩, ⟨cell8058, cell8058_ok⟩, ⟨cell8059, cell8059_ok⟩, ⟨cell8060, cell8060_ok⟩, ⟨cell8061, cell8061_ok⟩, ⟨cell8062, cell8062_ok⟩, ⟨cell8063, cell8063_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-7680
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell7680, cell7680_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok7680 : checkRange 7680 agrees 32 = true := by decide +kernel

private theorem ok7712 : checkRange 7712 agrees 32 = true := by decide +kernel

private theorem ok7744 : checkRange 7744 agrees 32 = true := by decide +kernel

private theorem ok7776 : checkRange 7776 agrees 32 = true := by decide +kernel

private theorem ok7808 : checkRange 7808 agrees 32 = true := by decide +kernel

private theorem ok7840 : checkRange 7840 agrees 32 = true := by decide +kernel

private theorem ok7872 : checkRange 7872 agrees 32 = true := by decide +kernel

private theorem ok7904 : checkRange 7904 agrees 32 = true := by decide +kernel

private theorem ok7936 : checkRange 7936 agrees 32 = true := by decide +kernel

private theorem ok7968 : checkRange 7968 agrees 32 = true := by decide +kernel

private theorem ok8000 : checkRange 8000 agrees 32 = true := by decide +kernel

private theorem ok8032 : checkRange 8032 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 7680 agrees 384 = true :=
  (checked_append 7680 agrees 192 192
    (checked_append 7680 agrees 96 96
    (checked_append 7680 agrees 32 64
    ok7680 (checked_append 7712 agrees 32 32
    ok7712 ok7744)) (checked_append 7776 agrees 32 64
    ok7776 (checked_append 7808 agrees 32 32
    ok7808 ok7840))) (checked_append 7872 agrees 96 96
    (checked_append 7872 agrees 32 64
    ok7872 (checked_append 7904 agrees 32 32
    ok7904 ok7936)) (checked_append 7968 agrees 32 64
    ok7968 (checked_append 8000 agrees 32 32
    ok8000 ok8032))))

theorem supply (j : Nat) (hlo : 7680 ≤ j) (hhi : j < 8064) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 7680 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From7680
end QatlibOpenQuestions.MUB6.TaoRefined
