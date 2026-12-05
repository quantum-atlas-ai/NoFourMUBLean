module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From10752
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [10752,11136)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From10752

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_10752_11136

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell10752, cell10752_ok⟩, ⟨cell10753, cell10753_ok⟩, ⟨cell10754, cell10754_ok⟩, ⟨cell10755, cell10755_ok⟩, ⟨cell10756, cell10756_ok⟩, ⟨cell10757, cell10757_ok⟩, ⟨cell10758, cell10758_ok⟩, ⟨cell10759, cell10759_ok⟩, ⟨cell10760, cell10760_ok⟩, ⟨cell10761, cell10761_ok⟩, ⟨cell10762, cell10762_ok⟩, ⟨cell10763, cell10763_ok⟩],
  #[⟨cell10764, cell10764_ok⟩, ⟨cell10765, cell10765_ok⟩, ⟨cell10766, cell10766_ok⟩, ⟨cell10767, cell10767_ok⟩, ⟨cell10768, cell10768_ok⟩, ⟨cell10769, cell10769_ok⟩, ⟨cell10770, cell10770_ok⟩, ⟨cell10771, cell10771_ok⟩, ⟨cell10772, cell10772_ok⟩, ⟨cell10773, cell10773_ok⟩, ⟨cell10774, cell10774_ok⟩, ⟨cell10775, cell10775_ok⟩],
  #[⟨cell10776, cell10776_ok⟩, ⟨cell10777, cell10777_ok⟩, ⟨cell10778, cell10778_ok⟩, ⟨cell10779, cell10779_ok⟩, ⟨cell10780, cell10780_ok⟩, ⟨cell10781, cell10781_ok⟩, ⟨cell10782, cell10782_ok⟩, ⟨cell10783, cell10783_ok⟩, ⟨cell10784, cell10784_ok⟩, ⟨cell10785, cell10785_ok⟩, ⟨cell10786, cell10786_ok⟩, ⟨cell10787, cell10787_ok⟩],
  #[⟨cell10788, cell10788_ok⟩, ⟨cell10789, cell10789_ok⟩, ⟨cell10790, cell10790_ok⟩, ⟨cell10791, cell10791_ok⟩, ⟨cell10792, cell10792_ok⟩, ⟨cell10793, cell10793_ok⟩, ⟨cell10794, cell10794_ok⟩, ⟨cell10795, cell10795_ok⟩, ⟨cell10796, cell10796_ok⟩, ⟨cell10797, cell10797_ok⟩, ⟨cell10798, cell10798_ok⟩, ⟨cell10799, cell10799_ok⟩],
  #[⟨cell10800, cell10800_ok⟩, ⟨cell10801, cell10801_ok⟩, ⟨cell10802, cell10802_ok⟩, ⟨cell10803, cell10803_ok⟩, ⟨cell10804, cell10804_ok⟩, ⟨cell10805, cell10805_ok⟩, ⟨cell10806, cell10806_ok⟩, ⟨cell10807, cell10807_ok⟩, ⟨cell10808, cell10808_ok⟩, ⟨cell10809, cell10809_ok⟩, ⟨cell10810, cell10810_ok⟩, ⟨cell10811, cell10811_ok⟩],
  #[⟨cell10812, cell10812_ok⟩, ⟨cell10813, cell10813_ok⟩, ⟨cell10814, cell10814_ok⟩, ⟨cell10815, cell10815_ok⟩, ⟨cell10816, cell10816_ok⟩, ⟨cell10817, cell10817_ok⟩, ⟨cell10818, cell10818_ok⟩, ⟨cell10819, cell10819_ok⟩, ⟨cell10820, cell10820_ok⟩, ⟨cell10821, cell10821_ok⟩, ⟨cell10822, cell10822_ok⟩, ⟨cell10823, cell10823_ok⟩],
  #[⟨cell10824, cell10824_ok⟩, ⟨cell10825, cell10825_ok⟩, ⟨cell10826, cell10826_ok⟩, ⟨cell10827, cell10827_ok⟩, ⟨cell10828, cell10828_ok⟩, ⟨cell10829, cell10829_ok⟩, ⟨cell10830, cell10830_ok⟩, ⟨cell10831, cell10831_ok⟩, ⟨cell10832, cell10832_ok⟩, ⟨cell10833, cell10833_ok⟩, ⟨cell10834, cell10834_ok⟩, ⟨cell10835, cell10835_ok⟩],
  #[⟨cell10836, cell10836_ok⟩, ⟨cell10837, cell10837_ok⟩, ⟨cell10838, cell10838_ok⟩, ⟨cell10839, cell10839_ok⟩, ⟨cell10840, cell10840_ok⟩, ⟨cell10841, cell10841_ok⟩, ⟨cell10842, cell10842_ok⟩, ⟨cell10843, cell10843_ok⟩, ⟨cell10844, cell10844_ok⟩, ⟨cell10845, cell10845_ok⟩, ⟨cell10846, cell10846_ok⟩, ⟨cell10847, cell10847_ok⟩],
  #[⟨cell10848, cell10848_ok⟩, ⟨cell10849, cell10849_ok⟩, ⟨cell10850, cell10850_ok⟩, ⟨cell10851, cell10851_ok⟩, ⟨cell10852, cell10852_ok⟩, ⟨cell10853, cell10853_ok⟩, ⟨cell10854, cell10854_ok⟩, ⟨cell10855, cell10855_ok⟩, ⟨cell10856, cell10856_ok⟩, ⟨cell10857, cell10857_ok⟩, ⟨cell10858, cell10858_ok⟩, ⟨cell10859, cell10859_ok⟩],
  #[⟨cell10860, cell10860_ok⟩, ⟨cell10861, cell10861_ok⟩, ⟨cell10862, cell10862_ok⟩, ⟨cell10863, cell10863_ok⟩, ⟨cell10864, cell10864_ok⟩, ⟨cell10865, cell10865_ok⟩, ⟨cell10866, cell10866_ok⟩, ⟨cell10867, cell10867_ok⟩, ⟨cell10868, cell10868_ok⟩, ⟨cell10869, cell10869_ok⟩, ⟨cell10870, cell10870_ok⟩, ⟨cell10871, cell10871_ok⟩],
  #[⟨cell10872, cell10872_ok⟩, ⟨cell10873, cell10873_ok⟩, ⟨cell10874, cell10874_ok⟩, ⟨cell10875, cell10875_ok⟩, ⟨cell10876, cell10876_ok⟩, ⟨cell10877, cell10877_ok⟩, ⟨cell10878, cell10878_ok⟩, ⟨cell10879, cell10879_ok⟩, ⟨cell10880, cell10880_ok⟩, ⟨cell10881, cell10881_ok⟩, ⟨cell10882, cell10882_ok⟩, ⟨cell10883, cell10883_ok⟩],
  #[⟨cell10884, cell10884_ok⟩, ⟨cell10885, cell10885_ok⟩, ⟨cell10886, cell10886_ok⟩, ⟨cell10887, cell10887_ok⟩, ⟨cell10888, cell10888_ok⟩, ⟨cell10889, cell10889_ok⟩, ⟨cell10890, cell10890_ok⟩, ⟨cell10891, cell10891_ok⟩, ⟨cell10892, cell10892_ok⟩, ⟨cell10893, cell10893_ok⟩, ⟨cell10894, cell10894_ok⟩, ⟨cell10895, cell10895_ok⟩],
  #[⟨cell10896, cell10896_ok⟩, ⟨cell10897, cell10897_ok⟩, ⟨cell10898, cell10898_ok⟩, ⟨cell10899, cell10899_ok⟩, ⟨cell10900, cell10900_ok⟩, ⟨cell10901, cell10901_ok⟩, ⟨cell10902, cell10902_ok⟩, ⟨cell10903, cell10903_ok⟩, ⟨cell10904, cell10904_ok⟩, ⟨cell10905, cell10905_ok⟩, ⟨cell10906, cell10906_ok⟩, ⟨cell10907, cell10907_ok⟩],
  #[⟨cell10908, cell10908_ok⟩, ⟨cell10909, cell10909_ok⟩, ⟨cell10910, cell10910_ok⟩, ⟨cell10911, cell10911_ok⟩, ⟨cell10912, cell10912_ok⟩, ⟨cell10913, cell10913_ok⟩, ⟨cell10914, cell10914_ok⟩, ⟨cell10915, cell10915_ok⟩, ⟨cell10916, cell10916_ok⟩, ⟨cell10917, cell10917_ok⟩, ⟨cell10918, cell10918_ok⟩, ⟨cell10919, cell10919_ok⟩],
  #[⟨cell10920, cell10920_ok⟩, ⟨cell10921, cell10921_ok⟩, ⟨cell10922, cell10922_ok⟩, ⟨cell10923, cell10923_ok⟩, ⟨cell10924, cell10924_ok⟩, ⟨cell10925, cell10925_ok⟩, ⟨cell10926, cell10926_ok⟩, ⟨cell10927, cell10927_ok⟩, ⟨cell10928, cell10928_ok⟩, ⟨cell10929, cell10929_ok⟩, ⟨cell10930, cell10930_ok⟩, ⟨cell10931, cell10931_ok⟩],
  #[⟨cell10932, cell10932_ok⟩, ⟨cell10933, cell10933_ok⟩, ⟨cell10934, cell10934_ok⟩, ⟨cell10935, cell10935_ok⟩, ⟨cell10936, cell10936_ok⟩, ⟨cell10937, cell10937_ok⟩, ⟨cell10938, cell10938_ok⟩, ⟨cell10939, cell10939_ok⟩, ⟨cell10940, cell10940_ok⟩, ⟨cell10941, cell10941_ok⟩, ⟨cell10942, cell10942_ok⟩, ⟨cell10943, cell10943_ok⟩],
  #[⟨cell10944, cell10944_ok⟩, ⟨cell10945, cell10945_ok⟩, ⟨cell10946, cell10946_ok⟩, ⟨cell10947, cell10947_ok⟩, ⟨cell10948, cell10948_ok⟩, ⟨cell10949, cell10949_ok⟩, ⟨cell10950, cell10950_ok⟩, ⟨cell10951, cell10951_ok⟩, ⟨cell10952, cell10952_ok⟩, ⟨cell10953, cell10953_ok⟩, ⟨cell10954, cell10954_ok⟩, ⟨cell10955, cell10955_ok⟩],
  #[⟨cell10956, cell10956_ok⟩, ⟨cell10957, cell10957_ok⟩, ⟨cell10958, cell10958_ok⟩, ⟨cell10959, cell10959_ok⟩, ⟨cell10960, cell10960_ok⟩, ⟨cell10961, cell10961_ok⟩, ⟨cell10962, cell10962_ok⟩, ⟨cell10963, cell10963_ok⟩, ⟨cell10964, cell10964_ok⟩, ⟨cell10965, cell10965_ok⟩, ⟨cell10966, cell10966_ok⟩, ⟨cell10967, cell10967_ok⟩],
  #[⟨cell10968, cell10968_ok⟩, ⟨cell10969, cell10969_ok⟩, ⟨cell10970, cell10970_ok⟩, ⟨cell10971, cell10971_ok⟩, ⟨cell10972, cell10972_ok⟩, ⟨cell10973, cell10973_ok⟩, ⟨cell10974, cell10974_ok⟩, ⟨cell10975, cell10975_ok⟩, ⟨cell10976, cell10976_ok⟩, ⟨cell10977, cell10977_ok⟩, ⟨cell10978, cell10978_ok⟩, ⟨cell10979, cell10979_ok⟩],
  #[⟨cell10980, cell10980_ok⟩, ⟨cell10981, cell10981_ok⟩, ⟨cell10982, cell10982_ok⟩, ⟨cell10983, cell10983_ok⟩, ⟨cell10984, cell10984_ok⟩, ⟨cell10985, cell10985_ok⟩, ⟨cell10986, cell10986_ok⟩, ⟨cell10987, cell10987_ok⟩, ⟨cell10988, cell10988_ok⟩, ⟨cell10989, cell10989_ok⟩, ⟨cell10990, cell10990_ok⟩, ⟨cell10991, cell10991_ok⟩],
  #[⟨cell10992, cell10992_ok⟩, ⟨cell10993, cell10993_ok⟩, ⟨cell10994, cell10994_ok⟩, ⟨cell10995, cell10995_ok⟩, ⟨cell10996, cell10996_ok⟩, ⟨cell10997, cell10997_ok⟩, ⟨cell10998, cell10998_ok⟩, ⟨cell10999, cell10999_ok⟩, ⟨cell11000, cell11000_ok⟩, ⟨cell11001, cell11001_ok⟩, ⟨cell11002, cell11002_ok⟩, ⟨cell11003, cell11003_ok⟩],
  #[⟨cell11004, cell11004_ok⟩, ⟨cell11005, cell11005_ok⟩, ⟨cell11006, cell11006_ok⟩, ⟨cell11007, cell11007_ok⟩, ⟨cell11008, cell11008_ok⟩, ⟨cell11009, cell11009_ok⟩, ⟨cell11010, cell11010_ok⟩, ⟨cell11011, cell11011_ok⟩, ⟨cell11012, cell11012_ok⟩, ⟨cell11013, cell11013_ok⟩, ⟨cell11014, cell11014_ok⟩, ⟨cell11015, cell11015_ok⟩],
  #[⟨cell11016, cell11016_ok⟩, ⟨cell11017, cell11017_ok⟩, ⟨cell11018, cell11018_ok⟩, ⟨cell11019, cell11019_ok⟩, ⟨cell11020, cell11020_ok⟩, ⟨cell11021, cell11021_ok⟩, ⟨cell11022, cell11022_ok⟩, ⟨cell11023, cell11023_ok⟩, ⟨cell11024, cell11024_ok⟩, ⟨cell11025, cell11025_ok⟩, ⟨cell11026, cell11026_ok⟩, ⟨cell11027, cell11027_ok⟩],
  #[⟨cell11028, cell11028_ok⟩, ⟨cell11029, cell11029_ok⟩, ⟨cell11030, cell11030_ok⟩, ⟨cell11031, cell11031_ok⟩, ⟨cell11032, cell11032_ok⟩, ⟨cell11033, cell11033_ok⟩, ⟨cell11034, cell11034_ok⟩, ⟨cell11035, cell11035_ok⟩, ⟨cell11036, cell11036_ok⟩, ⟨cell11037, cell11037_ok⟩, ⟨cell11038, cell11038_ok⟩, ⟨cell11039, cell11039_ok⟩],
  #[⟨cell11040, cell11040_ok⟩, ⟨cell11041, cell11041_ok⟩, ⟨cell11042, cell11042_ok⟩, ⟨cell11043, cell11043_ok⟩, ⟨cell11044, cell11044_ok⟩, ⟨cell11045, cell11045_ok⟩, ⟨cell11046, cell11046_ok⟩, ⟨cell11047, cell11047_ok⟩, ⟨cell11048, cell11048_ok⟩, ⟨cell11049, cell11049_ok⟩, ⟨cell11050, cell11050_ok⟩, ⟨cell11051, cell11051_ok⟩],
  #[⟨cell11052, cell11052_ok⟩, ⟨cell11053, cell11053_ok⟩, ⟨cell11054, cell11054_ok⟩, ⟨cell11055, cell11055_ok⟩, ⟨cell11056, cell11056_ok⟩, ⟨cell11057, cell11057_ok⟩, ⟨cell11058, cell11058_ok⟩, ⟨cell11059, cell11059_ok⟩, ⟨cell11060, cell11060_ok⟩, ⟨cell11061, cell11061_ok⟩, ⟨cell11062, cell11062_ok⟩, ⟨cell11063, cell11063_ok⟩],
  #[⟨cell11064, cell11064_ok⟩, ⟨cell11065, cell11065_ok⟩, ⟨cell11066, cell11066_ok⟩, ⟨cell11067, cell11067_ok⟩, ⟨cell11068, cell11068_ok⟩, ⟨cell11069, cell11069_ok⟩, ⟨cell11070, cell11070_ok⟩, ⟨cell11071, cell11071_ok⟩, ⟨cell11072, cell11072_ok⟩, ⟨cell11073, cell11073_ok⟩, ⟨cell11074, cell11074_ok⟩, ⟨cell11075, cell11075_ok⟩],
  #[⟨cell11076, cell11076_ok⟩, ⟨cell11077, cell11077_ok⟩, ⟨cell11078, cell11078_ok⟩, ⟨cell11079, cell11079_ok⟩, ⟨cell11080, cell11080_ok⟩, ⟨cell11081, cell11081_ok⟩, ⟨cell11082, cell11082_ok⟩, ⟨cell11083, cell11083_ok⟩, ⟨cell11084, cell11084_ok⟩, ⟨cell11085, cell11085_ok⟩, ⟨cell11086, cell11086_ok⟩, ⟨cell11087, cell11087_ok⟩],
  #[⟨cell11088, cell11088_ok⟩, ⟨cell11089, cell11089_ok⟩, ⟨cell11090, cell11090_ok⟩, ⟨cell11091, cell11091_ok⟩, ⟨cell11092, cell11092_ok⟩, ⟨cell11093, cell11093_ok⟩, ⟨cell11094, cell11094_ok⟩, ⟨cell11095, cell11095_ok⟩, ⟨cell11096, cell11096_ok⟩, ⟨cell11097, cell11097_ok⟩, ⟨cell11098, cell11098_ok⟩, ⟨cell11099, cell11099_ok⟩],
  #[⟨cell11100, cell11100_ok⟩, ⟨cell11101, cell11101_ok⟩, ⟨cell11102, cell11102_ok⟩, ⟨cell11103, cell11103_ok⟩, ⟨cell11104, cell11104_ok⟩, ⟨cell11105, cell11105_ok⟩, ⟨cell11106, cell11106_ok⟩, ⟨cell11107, cell11107_ok⟩, ⟨cell11108, cell11108_ok⟩, ⟨cell11109, cell11109_ok⟩, ⟨cell11110, cell11110_ok⟩, ⟨cell11111, cell11111_ok⟩],
  #[⟨cell11112, cell11112_ok⟩, ⟨cell11113, cell11113_ok⟩, ⟨cell11114, cell11114_ok⟩, ⟨cell11115, cell11115_ok⟩, ⟨cell11116, cell11116_ok⟩, ⟨cell11117, cell11117_ok⟩, ⟨cell11118, cell11118_ok⟩, ⟨cell11119, cell11119_ok⟩, ⟨cell11120, cell11120_ok⟩, ⟨cell11121, cell11121_ok⟩, ⟨cell11122, cell11122_ok⟩, ⟨cell11123, cell11123_ok⟩],
  #[⟨cell11124, cell11124_ok⟩, ⟨cell11125, cell11125_ok⟩, ⟨cell11126, cell11126_ok⟩, ⟨cell11127, cell11127_ok⟩, ⟨cell11128, cell11128_ok⟩, ⟨cell11129, cell11129_ok⟩, ⟨cell11130, cell11130_ok⟩, ⟨cell11131, cell11131_ok⟩, ⟨cell11132, cell11132_ok⟩, ⟨cell11133, cell11133_ok⟩, ⟨cell11134, cell11134_ok⟩, ⟨cell11135, cell11135_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-10752
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell10752, cell10752_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok10752 : checkRange 10752 agrees 32 = true := by decide +kernel

private theorem ok10784 : checkRange 10784 agrees 32 = true := by decide +kernel

private theorem ok10816 : checkRange 10816 agrees 32 = true := by decide +kernel

private theorem ok10848 : checkRange 10848 agrees 32 = true := by decide +kernel

private theorem ok10880 : checkRange 10880 agrees 32 = true := by decide +kernel

private theorem ok10912 : checkRange 10912 agrees 32 = true := by decide +kernel

private theorem ok10944 : checkRange 10944 agrees 32 = true := by decide +kernel

private theorem ok10976 : checkRange 10976 agrees 32 = true := by decide +kernel

private theorem ok11008 : checkRange 11008 agrees 32 = true := by decide +kernel

private theorem ok11040 : checkRange 11040 agrees 32 = true := by decide +kernel

private theorem ok11072 : checkRange 11072 agrees 32 = true := by decide +kernel

private theorem ok11104 : checkRange 11104 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 10752 agrees 384 = true :=
  (checked_append 10752 agrees 192 192
    (checked_append 10752 agrees 96 96
    (checked_append 10752 agrees 32 64
    ok10752 (checked_append 10784 agrees 32 32
    ok10784 ok10816)) (checked_append 10848 agrees 32 64
    ok10848 (checked_append 10880 agrees 32 32
    ok10880 ok10912))) (checked_append 10944 agrees 96 96
    (checked_append 10944 agrees 32 64
    ok10944 (checked_append 10976 agrees 32 32
    ok10976 ok11008)) (checked_append 11040 agrees 32 64
    ok11040 (checked_append 11072 agrees 32 32
    ok11072 ok11104))))

theorem supply (j : Nat) (hlo : 10752 ≤ j) (hhi : j < 11136) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 10752 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From10752
end QatlibOpenQuestions.MUB6.TaoRefined
