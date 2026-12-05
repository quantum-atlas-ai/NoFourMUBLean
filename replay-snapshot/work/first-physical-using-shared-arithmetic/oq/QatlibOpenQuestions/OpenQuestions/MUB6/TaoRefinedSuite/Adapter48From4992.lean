module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From4992
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [4992,5376)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From4992

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_4992_5376

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell4992, cell4992_ok⟩, ⟨cell4993, cell4993_ok⟩, ⟨cell4994, cell4994_ok⟩, ⟨cell4995, cell4995_ok⟩, ⟨cell4996, cell4996_ok⟩, ⟨cell4997, cell4997_ok⟩, ⟨cell4998, cell4998_ok⟩, ⟨cell4999, cell4999_ok⟩, ⟨cell5000, cell5000_ok⟩, ⟨cell5001, cell5001_ok⟩, ⟨cell5002, cell5002_ok⟩, ⟨cell5003, cell5003_ok⟩],
  #[⟨cell5004, cell5004_ok⟩, ⟨cell5005, cell5005_ok⟩, ⟨cell5006, cell5006_ok⟩, ⟨cell5007, cell5007_ok⟩, ⟨cell5008, cell5008_ok⟩, ⟨cell5009, cell5009_ok⟩, ⟨cell5010, cell5010_ok⟩, ⟨cell5011, cell5011_ok⟩, ⟨cell5012, cell5012_ok⟩, ⟨cell5013, cell5013_ok⟩, ⟨cell5014, cell5014_ok⟩, ⟨cell5015, cell5015_ok⟩],
  #[⟨cell5016, cell5016_ok⟩, ⟨cell5017, cell5017_ok⟩, ⟨cell5018, cell5018_ok⟩, ⟨cell5019, cell5019_ok⟩, ⟨cell5020, cell5020_ok⟩, ⟨cell5021, cell5021_ok⟩, ⟨cell5022, cell5022_ok⟩, ⟨cell5023, cell5023_ok⟩, ⟨cell5024, cell5024_ok⟩, ⟨cell5025, cell5025_ok⟩, ⟨cell5026, cell5026_ok⟩, ⟨cell5027, cell5027_ok⟩],
  #[⟨cell5028, cell5028_ok⟩, ⟨cell5029, cell5029_ok⟩, ⟨cell5030, cell5030_ok⟩, ⟨cell5031, cell5031_ok⟩, ⟨cell5032, cell5032_ok⟩, ⟨cell5033, cell5033_ok⟩, ⟨cell5034, cell5034_ok⟩, ⟨cell5035, cell5035_ok⟩, ⟨cell5036, cell5036_ok⟩, ⟨cell5037, cell5037_ok⟩, ⟨cell5038, cell5038_ok⟩, ⟨cell5039, cell5039_ok⟩],
  #[⟨cell5040, cell5040_ok⟩, ⟨cell5041, cell5041_ok⟩, ⟨cell5042, cell5042_ok⟩, ⟨cell5043, cell5043_ok⟩, ⟨cell5044, cell5044_ok⟩, ⟨cell5045, cell5045_ok⟩, ⟨cell5046, cell5046_ok⟩, ⟨cell5047, cell5047_ok⟩, ⟨cell5048, cell5048_ok⟩, ⟨cell5049, cell5049_ok⟩, ⟨cell5050, cell5050_ok⟩, ⟨cell5051, cell5051_ok⟩],
  #[⟨cell5052, cell5052_ok⟩, ⟨cell5053, cell5053_ok⟩, ⟨cell5054, cell5054_ok⟩, ⟨cell5055, cell5055_ok⟩, ⟨cell5056, cell5056_ok⟩, ⟨cell5057, cell5057_ok⟩, ⟨cell5058, cell5058_ok⟩, ⟨cell5059, cell5059_ok⟩, ⟨cell5060, cell5060_ok⟩, ⟨cell5061, cell5061_ok⟩, ⟨cell5062, cell5062_ok⟩, ⟨cell5063, cell5063_ok⟩],
  #[⟨cell5064, cell5064_ok⟩, ⟨cell5065, cell5065_ok⟩, ⟨cell5066, cell5066_ok⟩, ⟨cell5067, cell5067_ok⟩, ⟨cell5068, cell5068_ok⟩, ⟨cell5069, cell5069_ok⟩, ⟨cell5070, cell5070_ok⟩, ⟨cell5071, cell5071_ok⟩, ⟨cell5072, cell5072_ok⟩, ⟨cell5073, cell5073_ok⟩, ⟨cell5074, cell5074_ok⟩, ⟨cell5075, cell5075_ok⟩],
  #[⟨cell5076, cell5076_ok⟩, ⟨cell5077, cell5077_ok⟩, ⟨cell5078, cell5078_ok⟩, ⟨cell5079, cell5079_ok⟩, ⟨cell5080, cell5080_ok⟩, ⟨cell5081, cell5081_ok⟩, ⟨cell5082, cell5082_ok⟩, ⟨cell5083, cell5083_ok⟩, ⟨cell5084, cell5084_ok⟩, ⟨cell5085, cell5085_ok⟩, ⟨cell5086, cell5086_ok⟩, ⟨cell5087, cell5087_ok⟩],
  #[⟨cell5088, cell5088_ok⟩, ⟨cell5089, cell5089_ok⟩, ⟨cell5090, cell5090_ok⟩, ⟨cell5091, cell5091_ok⟩, ⟨cell5092, cell5092_ok⟩, ⟨cell5093, cell5093_ok⟩, ⟨cell5094, cell5094_ok⟩, ⟨cell5095, cell5095_ok⟩, ⟨cell5096, cell5096_ok⟩, ⟨cell5097, cell5097_ok⟩, ⟨cell5098, cell5098_ok⟩, ⟨cell5099, cell5099_ok⟩],
  #[⟨cell5100, cell5100_ok⟩, ⟨cell5101, cell5101_ok⟩, ⟨cell5102, cell5102_ok⟩, ⟨cell5103, cell5103_ok⟩, ⟨cell5104, cell5104_ok⟩, ⟨cell5105, cell5105_ok⟩, ⟨cell5106, cell5106_ok⟩, ⟨cell5107, cell5107_ok⟩, ⟨cell5108, cell5108_ok⟩, ⟨cell5109, cell5109_ok⟩, ⟨cell5110, cell5110_ok⟩, ⟨cell5111, cell5111_ok⟩],
  #[⟨cell5112, cell5112_ok⟩, ⟨cell5113, cell5113_ok⟩, ⟨cell5114, cell5114_ok⟩, ⟨cell5115, cell5115_ok⟩, ⟨cell5116, cell5116_ok⟩, ⟨cell5117, cell5117_ok⟩, ⟨cell5118, cell5118_ok⟩, ⟨cell5119, cell5119_ok⟩, ⟨cell5120, cell5120_ok⟩, ⟨cell5121, cell5121_ok⟩, ⟨cell5122, cell5122_ok⟩, ⟨cell5123, cell5123_ok⟩],
  #[⟨cell5124, cell5124_ok⟩, ⟨cell5125, cell5125_ok⟩, ⟨cell5126, cell5126_ok⟩, ⟨cell5127, cell5127_ok⟩, ⟨cell5128, cell5128_ok⟩, ⟨cell5129, cell5129_ok⟩, ⟨cell5130, cell5130_ok⟩, ⟨cell5131, cell5131_ok⟩, ⟨cell5132, cell5132_ok⟩, ⟨cell5133, cell5133_ok⟩, ⟨cell5134, cell5134_ok⟩, ⟨cell5135, cell5135_ok⟩],
  #[⟨cell5136, cell5136_ok⟩, ⟨cell5137, cell5137_ok⟩, ⟨cell5138, cell5138_ok⟩, ⟨cell5139, cell5139_ok⟩, ⟨cell5140, cell5140_ok⟩, ⟨cell5141, cell5141_ok⟩, ⟨cell5142, cell5142_ok⟩, ⟨cell5143, cell5143_ok⟩, ⟨cell5144, cell5144_ok⟩, ⟨cell5145, cell5145_ok⟩, ⟨cell5146, cell5146_ok⟩, ⟨cell5147, cell5147_ok⟩],
  #[⟨cell5148, cell5148_ok⟩, ⟨cell5149, cell5149_ok⟩, ⟨cell5150, cell5150_ok⟩, ⟨cell5151, cell5151_ok⟩, ⟨cell5152, cell5152_ok⟩, ⟨cell5153, cell5153_ok⟩, ⟨cell5154, cell5154_ok⟩, ⟨cell5155, cell5155_ok⟩, ⟨cell5156, cell5156_ok⟩, ⟨cell5157, cell5157_ok⟩, ⟨cell5158, cell5158_ok⟩, ⟨cell5159, cell5159_ok⟩],
  #[⟨cell5160, cell5160_ok⟩, ⟨cell5161, cell5161_ok⟩, ⟨cell5162, cell5162_ok⟩, ⟨cell5163, cell5163_ok⟩, ⟨cell5164, cell5164_ok⟩, ⟨cell5165, cell5165_ok⟩, ⟨cell5166, cell5166_ok⟩, ⟨cell5167, cell5167_ok⟩, ⟨cell5168, cell5168_ok⟩, ⟨cell5169, cell5169_ok⟩, ⟨cell5170, cell5170_ok⟩, ⟨cell5171, cell5171_ok⟩],
  #[⟨cell5172, cell5172_ok⟩, ⟨cell5173, cell5173_ok⟩, ⟨cell5174, cell5174_ok⟩, ⟨cell5175, cell5175_ok⟩, ⟨cell5176, cell5176_ok⟩, ⟨cell5177, cell5177_ok⟩, ⟨cell5178, cell5178_ok⟩, ⟨cell5179, cell5179_ok⟩, ⟨cell5180, cell5180_ok⟩, ⟨cell5181, cell5181_ok⟩, ⟨cell5182, cell5182_ok⟩, ⟨cell5183, cell5183_ok⟩],
  #[⟨cell5184, cell5184_ok⟩, ⟨cell5185, cell5185_ok⟩, ⟨cell5186, cell5186_ok⟩, ⟨cell5187, cell5187_ok⟩, ⟨cell5188, cell5188_ok⟩, ⟨cell5189, cell5189_ok⟩, ⟨cell5190, cell5190_ok⟩, ⟨cell5191, cell5191_ok⟩, ⟨cell5192, cell5192_ok⟩, ⟨cell5193, cell5193_ok⟩, ⟨cell5194, cell5194_ok⟩, ⟨cell5195, cell5195_ok⟩],
  #[⟨cell5196, cell5196_ok⟩, ⟨cell5197, cell5197_ok⟩, ⟨cell5198, cell5198_ok⟩, ⟨cell5199, cell5199_ok⟩, ⟨cell5200, cell5200_ok⟩, ⟨cell5201, cell5201_ok⟩, ⟨cell5202, cell5202_ok⟩, ⟨cell5203, cell5203_ok⟩, ⟨cell5204, cell5204_ok⟩, ⟨cell5205, cell5205_ok⟩, ⟨cell5206, cell5206_ok⟩, ⟨cell5207, cell5207_ok⟩],
  #[⟨cell5208, cell5208_ok⟩, ⟨cell5209, cell5209_ok⟩, ⟨cell5210, cell5210_ok⟩, ⟨cell5211, cell5211_ok⟩, ⟨cell5212, cell5212_ok⟩, ⟨cell5213, cell5213_ok⟩, ⟨cell5214, cell5214_ok⟩, ⟨cell5215, cell5215_ok⟩, ⟨cell5216, cell5216_ok⟩, ⟨cell5217, cell5217_ok⟩, ⟨cell5218, cell5218_ok⟩, ⟨cell5219, cell5219_ok⟩],
  #[⟨cell5220, cell5220_ok⟩, ⟨cell5221, cell5221_ok⟩, ⟨cell5222, cell5222_ok⟩, ⟨cell5223, cell5223_ok⟩, ⟨cell5224, cell5224_ok⟩, ⟨cell5225, cell5225_ok⟩, ⟨cell5226, cell5226_ok⟩, ⟨cell5227, cell5227_ok⟩, ⟨cell5228, cell5228_ok⟩, ⟨cell5229, cell5229_ok⟩, ⟨cell5230, cell5230_ok⟩, ⟨cell5231, cell5231_ok⟩],
  #[⟨cell5232, cell5232_ok⟩, ⟨cell5233, cell5233_ok⟩, ⟨cell5234, cell5234_ok⟩, ⟨cell5235, cell5235_ok⟩, ⟨cell5236, cell5236_ok⟩, ⟨cell5237, cell5237_ok⟩, ⟨cell5238, cell5238_ok⟩, ⟨cell5239, cell5239_ok⟩, ⟨cell5240, cell5240_ok⟩, ⟨cell5241, cell5241_ok⟩, ⟨cell5242, cell5242_ok⟩, ⟨cell5243, cell5243_ok⟩],
  #[⟨cell5244, cell5244_ok⟩, ⟨cell5245, cell5245_ok⟩, ⟨cell5246, cell5246_ok⟩, ⟨cell5247, cell5247_ok⟩, ⟨cell5248, cell5248_ok⟩, ⟨cell5249, cell5249_ok⟩, ⟨cell5250, cell5250_ok⟩, ⟨cell5251, cell5251_ok⟩, ⟨cell5252, cell5252_ok⟩, ⟨cell5253, cell5253_ok⟩, ⟨cell5254, cell5254_ok⟩, ⟨cell5255, cell5255_ok⟩],
  #[⟨cell5256, cell5256_ok⟩, ⟨cell5257, cell5257_ok⟩, ⟨cell5258, cell5258_ok⟩, ⟨cell5259, cell5259_ok⟩, ⟨cell5260, cell5260_ok⟩, ⟨cell5261, cell5261_ok⟩, ⟨cell5262, cell5262_ok⟩, ⟨cell5263, cell5263_ok⟩, ⟨cell5264, cell5264_ok⟩, ⟨cell5265, cell5265_ok⟩, ⟨cell5266, cell5266_ok⟩, ⟨cell5267, cell5267_ok⟩],
  #[⟨cell5268, cell5268_ok⟩, ⟨cell5269, cell5269_ok⟩, ⟨cell5270, cell5270_ok⟩, ⟨cell5271, cell5271_ok⟩, ⟨cell5272, cell5272_ok⟩, ⟨cell5273, cell5273_ok⟩, ⟨cell5274, cell5274_ok⟩, ⟨cell5275, cell5275_ok⟩, ⟨cell5276, cell5276_ok⟩, ⟨cell5277, cell5277_ok⟩, ⟨cell5278, cell5278_ok⟩, ⟨cell5279, cell5279_ok⟩],
  #[⟨cell5280, cell5280_ok⟩, ⟨cell5281, cell5281_ok⟩, ⟨cell5282, cell5282_ok⟩, ⟨cell5283, cell5283_ok⟩, ⟨cell5284, cell5284_ok⟩, ⟨cell5285, cell5285_ok⟩, ⟨cell5286, cell5286_ok⟩, ⟨cell5287, cell5287_ok⟩, ⟨cell5288, cell5288_ok⟩, ⟨cell5289, cell5289_ok⟩, ⟨cell5290, cell5290_ok⟩, ⟨cell5291, cell5291_ok⟩],
  #[⟨cell5292, cell5292_ok⟩, ⟨cell5293, cell5293_ok⟩, ⟨cell5294, cell5294_ok⟩, ⟨cell5295, cell5295_ok⟩, ⟨cell5296, cell5296_ok⟩, ⟨cell5297, cell5297_ok⟩, ⟨cell5298, cell5298_ok⟩, ⟨cell5299, cell5299_ok⟩, ⟨cell5300, cell5300_ok⟩, ⟨cell5301, cell5301_ok⟩, ⟨cell5302, cell5302_ok⟩, ⟨cell5303, cell5303_ok⟩],
  #[⟨cell5304, cell5304_ok⟩, ⟨cell5305, cell5305_ok⟩, ⟨cell5306, cell5306_ok⟩, ⟨cell5307, cell5307_ok⟩, ⟨cell5308, cell5308_ok⟩, ⟨cell5309, cell5309_ok⟩, ⟨cell5310, cell5310_ok⟩, ⟨cell5311, cell5311_ok⟩, ⟨cell5312, cell5312_ok⟩, ⟨cell5313, cell5313_ok⟩, ⟨cell5314, cell5314_ok⟩, ⟨cell5315, cell5315_ok⟩],
  #[⟨cell5316, cell5316_ok⟩, ⟨cell5317, cell5317_ok⟩, ⟨cell5318, cell5318_ok⟩, ⟨cell5319, cell5319_ok⟩, ⟨cell5320, cell5320_ok⟩, ⟨cell5321, cell5321_ok⟩, ⟨cell5322, cell5322_ok⟩, ⟨cell5323, cell5323_ok⟩, ⟨cell5324, cell5324_ok⟩, ⟨cell5325, cell5325_ok⟩, ⟨cell5326, cell5326_ok⟩, ⟨cell5327, cell5327_ok⟩],
  #[⟨cell5328, cell5328_ok⟩, ⟨cell5329, cell5329_ok⟩, ⟨cell5330, cell5330_ok⟩, ⟨cell5331, cell5331_ok⟩, ⟨cell5332, cell5332_ok⟩, ⟨cell5333, cell5333_ok⟩, ⟨cell5334, cell5334_ok⟩, ⟨cell5335, cell5335_ok⟩, ⟨cell5336, cell5336_ok⟩, ⟨cell5337, cell5337_ok⟩, ⟨cell5338, cell5338_ok⟩, ⟨cell5339, cell5339_ok⟩],
  #[⟨cell5340, cell5340_ok⟩, ⟨cell5341, cell5341_ok⟩, ⟨cell5342, cell5342_ok⟩, ⟨cell5343, cell5343_ok⟩, ⟨cell5344, cell5344_ok⟩, ⟨cell5345, cell5345_ok⟩, ⟨cell5346, cell5346_ok⟩, ⟨cell5347, cell5347_ok⟩, ⟨cell5348, cell5348_ok⟩, ⟨cell5349, cell5349_ok⟩, ⟨cell5350, cell5350_ok⟩, ⟨cell5351, cell5351_ok⟩],
  #[⟨cell5352, cell5352_ok⟩, ⟨cell5353, cell5353_ok⟩, ⟨cell5354, cell5354_ok⟩, ⟨cell5355, cell5355_ok⟩, ⟨cell5356, cell5356_ok⟩, ⟨cell5357, cell5357_ok⟩, ⟨cell5358, cell5358_ok⟩, ⟨cell5359, cell5359_ok⟩, ⟨cell5360, cell5360_ok⟩, ⟨cell5361, cell5361_ok⟩, ⟨cell5362, cell5362_ok⟩, ⟨cell5363, cell5363_ok⟩],
  #[⟨cell5364, cell5364_ok⟩, ⟨cell5365, cell5365_ok⟩, ⟨cell5366, cell5366_ok⟩, ⟨cell5367, cell5367_ok⟩, ⟨cell5368, cell5368_ok⟩, ⟨cell5369, cell5369_ok⟩, ⟨cell5370, cell5370_ok⟩, ⟨cell5371, cell5371_ok⟩, ⟨cell5372, cell5372_ok⟩, ⟨cell5373, cell5373_ok⟩, ⟨cell5374, cell5374_ok⟩, ⟨cell5375, cell5375_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-4992
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell4992, cell4992_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok4992 : checkRange 4992 agrees 32 = true := by decide +kernel

private theorem ok5024 : checkRange 5024 agrees 32 = true := by decide +kernel

private theorem ok5056 : checkRange 5056 agrees 32 = true := by decide +kernel

private theorem ok5088 : checkRange 5088 agrees 32 = true := by decide +kernel

private theorem ok5120 : checkRange 5120 agrees 32 = true := by decide +kernel

private theorem ok5152 : checkRange 5152 agrees 32 = true := by decide +kernel

private theorem ok5184 : checkRange 5184 agrees 32 = true := by decide +kernel

private theorem ok5216 : checkRange 5216 agrees 32 = true := by decide +kernel

private theorem ok5248 : checkRange 5248 agrees 32 = true := by decide +kernel

private theorem ok5280 : checkRange 5280 agrees 32 = true := by decide +kernel

private theorem ok5312 : checkRange 5312 agrees 32 = true := by decide +kernel

private theorem ok5344 : checkRange 5344 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 4992 agrees 384 = true :=
  (checked_append 4992 agrees 192 192
    (checked_append 4992 agrees 96 96
    (checked_append 4992 agrees 32 64
    ok4992 (checked_append 5024 agrees 32 32
    ok5024 ok5056)) (checked_append 5088 agrees 32 64
    ok5088 (checked_append 5120 agrees 32 32
    ok5120 ok5152))) (checked_append 5184 agrees 96 96
    (checked_append 5184 agrees 32 64
    ok5184 (checked_append 5216 agrees 32 32
    ok5216 ok5248)) (checked_append 5280 agrees 32 64
    ok5280 (checked_append 5312 agrees 32 32
    ok5312 ok5344))))

theorem supply (j : Nat) (hlo : 4992 ≤ j) (hhi : j < 5376) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 4992 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From4992
end QatlibOpenQuestions.MUB6.TaoRefined
