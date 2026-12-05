module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From9984
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [9984,10368)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From9984

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_9984_10368

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell9984, cell9984_ok⟩, ⟨cell9985, cell9985_ok⟩, ⟨cell9986, cell9986_ok⟩, ⟨cell9987, cell9987_ok⟩, ⟨cell9988, cell9988_ok⟩, ⟨cell9989, cell9989_ok⟩, ⟨cell9990, cell9990_ok⟩, ⟨cell9991, cell9991_ok⟩, ⟨cell9992, cell9992_ok⟩, ⟨cell9993, cell9993_ok⟩, ⟨cell9994, cell9994_ok⟩, ⟨cell9995, cell9995_ok⟩],
  #[⟨cell9996, cell9996_ok⟩, ⟨cell9997, cell9997_ok⟩, ⟨cell9998, cell9998_ok⟩, ⟨cell9999, cell9999_ok⟩, ⟨cell10000, cell10000_ok⟩, ⟨cell10001, cell10001_ok⟩, ⟨cell10002, cell10002_ok⟩, ⟨cell10003, cell10003_ok⟩, ⟨cell10004, cell10004_ok⟩, ⟨cell10005, cell10005_ok⟩, ⟨cell10006, cell10006_ok⟩, ⟨cell10007, cell10007_ok⟩],
  #[⟨cell10008, cell10008_ok⟩, ⟨cell10009, cell10009_ok⟩, ⟨cell10010, cell10010_ok⟩, ⟨cell10011, cell10011_ok⟩, ⟨cell10012, cell10012_ok⟩, ⟨cell10013, cell10013_ok⟩, ⟨cell10014, cell10014_ok⟩, ⟨cell10015, cell10015_ok⟩, ⟨cell10016, cell10016_ok⟩, ⟨cell10017, cell10017_ok⟩, ⟨cell10018, cell10018_ok⟩, ⟨cell10019, cell10019_ok⟩],
  #[⟨cell10020, cell10020_ok⟩, ⟨cell10021, cell10021_ok⟩, ⟨cell10022, cell10022_ok⟩, ⟨cell10023, cell10023_ok⟩, ⟨cell10024, cell10024_ok⟩, ⟨cell10025, cell10025_ok⟩, ⟨cell10026, cell10026_ok⟩, ⟨cell10027, cell10027_ok⟩, ⟨cell10028, cell10028_ok⟩, ⟨cell10029, cell10029_ok⟩, ⟨cell10030, cell10030_ok⟩, ⟨cell10031, cell10031_ok⟩],
  #[⟨cell10032, cell10032_ok⟩, ⟨cell10033, cell10033_ok⟩, ⟨cell10034, cell10034_ok⟩, ⟨cell10035, cell10035_ok⟩, ⟨cell10036, cell10036_ok⟩, ⟨cell10037, cell10037_ok⟩, ⟨cell10038, cell10038_ok⟩, ⟨cell10039, cell10039_ok⟩, ⟨cell10040, cell10040_ok⟩, ⟨cell10041, cell10041_ok⟩, ⟨cell10042, cell10042_ok⟩, ⟨cell10043, cell10043_ok⟩],
  #[⟨cell10044, cell10044_ok⟩, ⟨cell10045, cell10045_ok⟩, ⟨cell10046, cell10046_ok⟩, ⟨cell10047, cell10047_ok⟩, ⟨cell10048, cell10048_ok⟩, ⟨cell10049, cell10049_ok⟩, ⟨cell10050, cell10050_ok⟩, ⟨cell10051, cell10051_ok⟩, ⟨cell10052, cell10052_ok⟩, ⟨cell10053, cell10053_ok⟩, ⟨cell10054, cell10054_ok⟩, ⟨cell10055, cell10055_ok⟩],
  #[⟨cell10056, cell10056_ok⟩, ⟨cell10057, cell10057_ok⟩, ⟨cell10058, cell10058_ok⟩, ⟨cell10059, cell10059_ok⟩, ⟨cell10060, cell10060_ok⟩, ⟨cell10061, cell10061_ok⟩, ⟨cell10062, cell10062_ok⟩, ⟨cell10063, cell10063_ok⟩, ⟨cell10064, cell10064_ok⟩, ⟨cell10065, cell10065_ok⟩, ⟨cell10066, cell10066_ok⟩, ⟨cell10067, cell10067_ok⟩],
  #[⟨cell10068, cell10068_ok⟩, ⟨cell10069, cell10069_ok⟩, ⟨cell10070, cell10070_ok⟩, ⟨cell10071, cell10071_ok⟩, ⟨cell10072, cell10072_ok⟩, ⟨cell10073, cell10073_ok⟩, ⟨cell10074, cell10074_ok⟩, ⟨cell10075, cell10075_ok⟩, ⟨cell10076, cell10076_ok⟩, ⟨cell10077, cell10077_ok⟩, ⟨cell10078, cell10078_ok⟩, ⟨cell10079, cell10079_ok⟩],
  #[⟨cell10080, cell10080_ok⟩, ⟨cell10081, cell10081_ok⟩, ⟨cell10082, cell10082_ok⟩, ⟨cell10083, cell10083_ok⟩, ⟨cell10084, cell10084_ok⟩, ⟨cell10085, cell10085_ok⟩, ⟨cell10086, cell10086_ok⟩, ⟨cell10087, cell10087_ok⟩, ⟨cell10088, cell10088_ok⟩, ⟨cell10089, cell10089_ok⟩, ⟨cell10090, cell10090_ok⟩, ⟨cell10091, cell10091_ok⟩],
  #[⟨cell10092, cell10092_ok⟩, ⟨cell10093, cell10093_ok⟩, ⟨cell10094, cell10094_ok⟩, ⟨cell10095, cell10095_ok⟩, ⟨cell10096, cell10096_ok⟩, ⟨cell10097, cell10097_ok⟩, ⟨cell10098, cell10098_ok⟩, ⟨cell10099, cell10099_ok⟩, ⟨cell10100, cell10100_ok⟩, ⟨cell10101, cell10101_ok⟩, ⟨cell10102, cell10102_ok⟩, ⟨cell10103, cell10103_ok⟩],
  #[⟨cell10104, cell10104_ok⟩, ⟨cell10105, cell10105_ok⟩, ⟨cell10106, cell10106_ok⟩, ⟨cell10107, cell10107_ok⟩, ⟨cell10108, cell10108_ok⟩, ⟨cell10109, cell10109_ok⟩, ⟨cell10110, cell10110_ok⟩, ⟨cell10111, cell10111_ok⟩, ⟨cell10112, cell10112_ok⟩, ⟨cell10113, cell10113_ok⟩, ⟨cell10114, cell10114_ok⟩, ⟨cell10115, cell10115_ok⟩],
  #[⟨cell10116, cell10116_ok⟩, ⟨cell10117, cell10117_ok⟩, ⟨cell10118, cell10118_ok⟩, ⟨cell10119, cell10119_ok⟩, ⟨cell10120, cell10120_ok⟩, ⟨cell10121, cell10121_ok⟩, ⟨cell10122, cell10122_ok⟩, ⟨cell10123, cell10123_ok⟩, ⟨cell10124, cell10124_ok⟩, ⟨cell10125, cell10125_ok⟩, ⟨cell10126, cell10126_ok⟩, ⟨cell10127, cell10127_ok⟩],
  #[⟨cell10128, cell10128_ok⟩, ⟨cell10129, cell10129_ok⟩, ⟨cell10130, cell10130_ok⟩, ⟨cell10131, cell10131_ok⟩, ⟨cell10132, cell10132_ok⟩, ⟨cell10133, cell10133_ok⟩, ⟨cell10134, cell10134_ok⟩, ⟨cell10135, cell10135_ok⟩, ⟨cell10136, cell10136_ok⟩, ⟨cell10137, cell10137_ok⟩, ⟨cell10138, cell10138_ok⟩, ⟨cell10139, cell10139_ok⟩],
  #[⟨cell10140, cell10140_ok⟩, ⟨cell10141, cell10141_ok⟩, ⟨cell10142, cell10142_ok⟩, ⟨cell10143, cell10143_ok⟩, ⟨cell10144, cell10144_ok⟩, ⟨cell10145, cell10145_ok⟩, ⟨cell10146, cell10146_ok⟩, ⟨cell10147, cell10147_ok⟩, ⟨cell10148, cell10148_ok⟩, ⟨cell10149, cell10149_ok⟩, ⟨cell10150, cell10150_ok⟩, ⟨cell10151, cell10151_ok⟩],
  #[⟨cell10152, cell10152_ok⟩, ⟨cell10153, cell10153_ok⟩, ⟨cell10154, cell10154_ok⟩, ⟨cell10155, cell10155_ok⟩, ⟨cell10156, cell10156_ok⟩, ⟨cell10157, cell10157_ok⟩, ⟨cell10158, cell10158_ok⟩, ⟨cell10159, cell10159_ok⟩, ⟨cell10160, cell10160_ok⟩, ⟨cell10161, cell10161_ok⟩, ⟨cell10162, cell10162_ok⟩, ⟨cell10163, cell10163_ok⟩],
  #[⟨cell10164, cell10164_ok⟩, ⟨cell10165, cell10165_ok⟩, ⟨cell10166, cell10166_ok⟩, ⟨cell10167, cell10167_ok⟩, ⟨cell10168, cell10168_ok⟩, ⟨cell10169, cell10169_ok⟩, ⟨cell10170, cell10170_ok⟩, ⟨cell10171, cell10171_ok⟩, ⟨cell10172, cell10172_ok⟩, ⟨cell10173, cell10173_ok⟩, ⟨cell10174, cell10174_ok⟩, ⟨cell10175, cell10175_ok⟩],
  #[⟨cell10176, cell10176_ok⟩, ⟨cell10177, cell10177_ok⟩, ⟨cell10178, cell10178_ok⟩, ⟨cell10179, cell10179_ok⟩, ⟨cell10180, cell10180_ok⟩, ⟨cell10181, cell10181_ok⟩, ⟨cell10182, cell10182_ok⟩, ⟨cell10183, cell10183_ok⟩, ⟨cell10184, cell10184_ok⟩, ⟨cell10185, cell10185_ok⟩, ⟨cell10186, cell10186_ok⟩, ⟨cell10187, cell10187_ok⟩],
  #[⟨cell10188, cell10188_ok⟩, ⟨cell10189, cell10189_ok⟩, ⟨cell10190, cell10190_ok⟩, ⟨cell10191, cell10191_ok⟩, ⟨cell10192, cell10192_ok⟩, ⟨cell10193, cell10193_ok⟩, ⟨cell10194, cell10194_ok⟩, ⟨cell10195, cell10195_ok⟩, ⟨cell10196, cell10196_ok⟩, ⟨cell10197, cell10197_ok⟩, ⟨cell10198, cell10198_ok⟩, ⟨cell10199, cell10199_ok⟩],
  #[⟨cell10200, cell10200_ok⟩, ⟨cell10201, cell10201_ok⟩, ⟨cell10202, cell10202_ok⟩, ⟨cell10203, cell10203_ok⟩, ⟨cell10204, cell10204_ok⟩, ⟨cell10205, cell10205_ok⟩, ⟨cell10206, cell10206_ok⟩, ⟨cell10207, cell10207_ok⟩, ⟨cell10208, cell10208_ok⟩, ⟨cell10209, cell10209_ok⟩, ⟨cell10210, cell10210_ok⟩, ⟨cell10211, cell10211_ok⟩],
  #[⟨cell10212, cell10212_ok⟩, ⟨cell10213, cell10213_ok⟩, ⟨cell10214, cell10214_ok⟩, ⟨cell10215, cell10215_ok⟩, ⟨cell10216, cell10216_ok⟩, ⟨cell10217, cell10217_ok⟩, ⟨cell10218, cell10218_ok⟩, ⟨cell10219, cell10219_ok⟩, ⟨cell10220, cell10220_ok⟩, ⟨cell10221, cell10221_ok⟩, ⟨cell10222, cell10222_ok⟩, ⟨cell10223, cell10223_ok⟩],
  #[⟨cell10224, cell10224_ok⟩, ⟨cell10225, cell10225_ok⟩, ⟨cell10226, cell10226_ok⟩, ⟨cell10227, cell10227_ok⟩, ⟨cell10228, cell10228_ok⟩, ⟨cell10229, cell10229_ok⟩, ⟨cell10230, cell10230_ok⟩, ⟨cell10231, cell10231_ok⟩, ⟨cell10232, cell10232_ok⟩, ⟨cell10233, cell10233_ok⟩, ⟨cell10234, cell10234_ok⟩, ⟨cell10235, cell10235_ok⟩],
  #[⟨cell10236, cell10236_ok⟩, ⟨cell10237, cell10237_ok⟩, ⟨cell10238, cell10238_ok⟩, ⟨cell10239, cell10239_ok⟩, ⟨cell10240, cell10240_ok⟩, ⟨cell10241, cell10241_ok⟩, ⟨cell10242, cell10242_ok⟩, ⟨cell10243, cell10243_ok⟩, ⟨cell10244, cell10244_ok⟩, ⟨cell10245, cell10245_ok⟩, ⟨cell10246, cell10246_ok⟩, ⟨cell10247, cell10247_ok⟩],
  #[⟨cell10248, cell10248_ok⟩, ⟨cell10249, cell10249_ok⟩, ⟨cell10250, cell10250_ok⟩, ⟨cell10251, cell10251_ok⟩, ⟨cell10252, cell10252_ok⟩, ⟨cell10253, cell10253_ok⟩, ⟨cell10254, cell10254_ok⟩, ⟨cell10255, cell10255_ok⟩, ⟨cell10256, cell10256_ok⟩, ⟨cell10257, cell10257_ok⟩, ⟨cell10258, cell10258_ok⟩, ⟨cell10259, cell10259_ok⟩],
  #[⟨cell10260, cell10260_ok⟩, ⟨cell10261, cell10261_ok⟩, ⟨cell10262, cell10262_ok⟩, ⟨cell10263, cell10263_ok⟩, ⟨cell10264, cell10264_ok⟩, ⟨cell10265, cell10265_ok⟩, ⟨cell10266, cell10266_ok⟩, ⟨cell10267, cell10267_ok⟩, ⟨cell10268, cell10268_ok⟩, ⟨cell10269, cell10269_ok⟩, ⟨cell10270, cell10270_ok⟩, ⟨cell10271, cell10271_ok⟩],
  #[⟨cell10272, cell10272_ok⟩, ⟨cell10273, cell10273_ok⟩, ⟨cell10274, cell10274_ok⟩, ⟨cell10275, cell10275_ok⟩, ⟨cell10276, cell10276_ok⟩, ⟨cell10277, cell10277_ok⟩, ⟨cell10278, cell10278_ok⟩, ⟨cell10279, cell10279_ok⟩, ⟨cell10280, cell10280_ok⟩, ⟨cell10281, cell10281_ok⟩, ⟨cell10282, cell10282_ok⟩, ⟨cell10283, cell10283_ok⟩],
  #[⟨cell10284, cell10284_ok⟩, ⟨cell10285, cell10285_ok⟩, ⟨cell10286, cell10286_ok⟩, ⟨cell10287, cell10287_ok⟩, ⟨cell10288, cell10288_ok⟩, ⟨cell10289, cell10289_ok⟩, ⟨cell10290, cell10290_ok⟩, ⟨cell10291, cell10291_ok⟩, ⟨cell10292, cell10292_ok⟩, ⟨cell10293, cell10293_ok⟩, ⟨cell10294, cell10294_ok⟩, ⟨cell10295, cell10295_ok⟩],
  #[⟨cell10296, cell10296_ok⟩, ⟨cell10297, cell10297_ok⟩, ⟨cell10298, cell10298_ok⟩, ⟨cell10299, cell10299_ok⟩, ⟨cell10300, cell10300_ok⟩, ⟨cell10301, cell10301_ok⟩, ⟨cell10302, cell10302_ok⟩, ⟨cell10303, cell10303_ok⟩, ⟨cell10304, cell10304_ok⟩, ⟨cell10305, cell10305_ok⟩, ⟨cell10306, cell10306_ok⟩, ⟨cell10307, cell10307_ok⟩],
  #[⟨cell10308, cell10308_ok⟩, ⟨cell10309, cell10309_ok⟩, ⟨cell10310, cell10310_ok⟩, ⟨cell10311, cell10311_ok⟩, ⟨cell10312, cell10312_ok⟩, ⟨cell10313, cell10313_ok⟩, ⟨cell10314, cell10314_ok⟩, ⟨cell10315, cell10315_ok⟩, ⟨cell10316, cell10316_ok⟩, ⟨cell10317, cell10317_ok⟩, ⟨cell10318, cell10318_ok⟩, ⟨cell10319, cell10319_ok⟩],
  #[⟨cell10320, cell10320_ok⟩, ⟨cell10321, cell10321_ok⟩, ⟨cell10322, cell10322_ok⟩, ⟨cell10323, cell10323_ok⟩, ⟨cell10324, cell10324_ok⟩, ⟨cell10325, cell10325_ok⟩, ⟨cell10326, cell10326_ok⟩, ⟨cell10327, cell10327_ok⟩, ⟨cell10328, cell10328_ok⟩, ⟨cell10329, cell10329_ok⟩, ⟨cell10330, cell10330_ok⟩, ⟨cell10331, cell10331_ok⟩],
  #[⟨cell10332, cell10332_ok⟩, ⟨cell10333, cell10333_ok⟩, ⟨cell10334, cell10334_ok⟩, ⟨cell10335, cell10335_ok⟩, ⟨cell10336, cell10336_ok⟩, ⟨cell10337, cell10337_ok⟩, ⟨cell10338, cell10338_ok⟩, ⟨cell10339, cell10339_ok⟩, ⟨cell10340, cell10340_ok⟩, ⟨cell10341, cell10341_ok⟩, ⟨cell10342, cell10342_ok⟩, ⟨cell10343, cell10343_ok⟩],
  #[⟨cell10344, cell10344_ok⟩, ⟨cell10345, cell10345_ok⟩, ⟨cell10346, cell10346_ok⟩, ⟨cell10347, cell10347_ok⟩, ⟨cell10348, cell10348_ok⟩, ⟨cell10349, cell10349_ok⟩, ⟨cell10350, cell10350_ok⟩, ⟨cell10351, cell10351_ok⟩, ⟨cell10352, cell10352_ok⟩, ⟨cell10353, cell10353_ok⟩, ⟨cell10354, cell10354_ok⟩, ⟨cell10355, cell10355_ok⟩],
  #[⟨cell10356, cell10356_ok⟩, ⟨cell10357, cell10357_ok⟩, ⟨cell10358, cell10358_ok⟩, ⟨cell10359, cell10359_ok⟩, ⟨cell10360, cell10360_ok⟩, ⟨cell10361, cell10361_ok⟩, ⟨cell10362, cell10362_ok⟩, ⟨cell10363, cell10363_ok⟩, ⟨cell10364, cell10364_ok⟩, ⟨cell10365, cell10365_ok⟩, ⟨cell10366, cell10366_ok⟩, ⟨cell10367, cell10367_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-9984
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell9984, cell9984_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok9984 : checkRange 9984 agrees 32 = true := by decide +kernel

private theorem ok10016 : checkRange 10016 agrees 32 = true := by decide +kernel

private theorem ok10048 : checkRange 10048 agrees 32 = true := by decide +kernel

private theorem ok10080 : checkRange 10080 agrees 32 = true := by decide +kernel

private theorem ok10112 : checkRange 10112 agrees 32 = true := by decide +kernel

private theorem ok10144 : checkRange 10144 agrees 32 = true := by decide +kernel

private theorem ok10176 : checkRange 10176 agrees 32 = true := by decide +kernel

private theorem ok10208 : checkRange 10208 agrees 32 = true := by decide +kernel

private theorem ok10240 : checkRange 10240 agrees 32 = true := by decide +kernel

private theorem ok10272 : checkRange 10272 agrees 32 = true := by decide +kernel

private theorem ok10304 : checkRange 10304 agrees 32 = true := by decide +kernel

private theorem ok10336 : checkRange 10336 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 9984 agrees 384 = true :=
  (checked_append 9984 agrees 192 192
    (checked_append 9984 agrees 96 96
    (checked_append 9984 agrees 32 64
    ok9984 (checked_append 10016 agrees 32 32
    ok10016 ok10048)) (checked_append 10080 agrees 32 64
    ok10080 (checked_append 10112 agrees 32 32
    ok10112 ok10144))) (checked_append 10176 agrees 96 96
    (checked_append 10176 agrees 32 64
    ok10176 (checked_append 10208 agrees 32 32
    ok10208 ok10240)) (checked_append 10272 agrees 32 64
    ok10272 (checked_append 10304 agrees 32 32
    ok10304 ok10336))))

theorem supply (j : Nat) (hlo : 9984 ≤ j) (hhi : j < 10368) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 9984 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From9984
end QatlibOpenQuestions.MUB6.TaoRefined
