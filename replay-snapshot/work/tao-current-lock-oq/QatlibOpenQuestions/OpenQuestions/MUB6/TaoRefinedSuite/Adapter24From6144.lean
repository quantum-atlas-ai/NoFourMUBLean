module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From6144
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [6144,6528)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From6144

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_6144_6528

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell6144, cell6144_ok⟩, ⟨cell6145, cell6145_ok⟩, ⟨cell6146, cell6146_ok⟩, ⟨cell6147, cell6147_ok⟩, ⟨cell6148, cell6148_ok⟩, ⟨cell6149, cell6149_ok⟩, ⟨cell6150, cell6150_ok⟩, ⟨cell6151, cell6151_ok⟩, ⟨cell6152, cell6152_ok⟩, ⟨cell6153, cell6153_ok⟩, ⟨cell6154, cell6154_ok⟩, ⟨cell6155, cell6155_ok⟩],
  #[⟨cell6156, cell6156_ok⟩, ⟨cell6157, cell6157_ok⟩, ⟨cell6158, cell6158_ok⟩, ⟨cell6159, cell6159_ok⟩, ⟨cell6160, cell6160_ok⟩, ⟨cell6161, cell6161_ok⟩, ⟨cell6162, cell6162_ok⟩, ⟨cell6163, cell6163_ok⟩, ⟨cell6164, cell6164_ok⟩, ⟨cell6165, cell6165_ok⟩, ⟨cell6166, cell6166_ok⟩, ⟨cell6167, cell6167_ok⟩],
  #[⟨cell6168, cell6168_ok⟩, ⟨cell6169, cell6169_ok⟩, ⟨cell6170, cell6170_ok⟩, ⟨cell6171, cell6171_ok⟩, ⟨cell6172, cell6172_ok⟩, ⟨cell6173, cell6173_ok⟩, ⟨cell6174, cell6174_ok⟩, ⟨cell6175, cell6175_ok⟩, ⟨cell6176, cell6176_ok⟩, ⟨cell6177, cell6177_ok⟩, ⟨cell6178, cell6178_ok⟩, ⟨cell6179, cell6179_ok⟩],
  #[⟨cell6180, cell6180_ok⟩, ⟨cell6181, cell6181_ok⟩, ⟨cell6182, cell6182_ok⟩, ⟨cell6183, cell6183_ok⟩, ⟨cell6184, cell6184_ok⟩, ⟨cell6185, cell6185_ok⟩, ⟨cell6186, cell6186_ok⟩, ⟨cell6187, cell6187_ok⟩, ⟨cell6188, cell6188_ok⟩, ⟨cell6189, cell6189_ok⟩, ⟨cell6190, cell6190_ok⟩, ⟨cell6191, cell6191_ok⟩],
  #[⟨cell6192, cell6192_ok⟩, ⟨cell6193, cell6193_ok⟩, ⟨cell6194, cell6194_ok⟩, ⟨cell6195, cell6195_ok⟩, ⟨cell6196, cell6196_ok⟩, ⟨cell6197, cell6197_ok⟩, ⟨cell6198, cell6198_ok⟩, ⟨cell6199, cell6199_ok⟩, ⟨cell6200, cell6200_ok⟩, ⟨cell6201, cell6201_ok⟩, ⟨cell6202, cell6202_ok⟩, ⟨cell6203, cell6203_ok⟩],
  #[⟨cell6204, cell6204_ok⟩, ⟨cell6205, cell6205_ok⟩, ⟨cell6206, cell6206_ok⟩, ⟨cell6207, cell6207_ok⟩, ⟨cell6208, cell6208_ok⟩, ⟨cell6209, cell6209_ok⟩, ⟨cell6210, cell6210_ok⟩, ⟨cell6211, cell6211_ok⟩, ⟨cell6212, cell6212_ok⟩, ⟨cell6213, cell6213_ok⟩, ⟨cell6214, cell6214_ok⟩, ⟨cell6215, cell6215_ok⟩],
  #[⟨cell6216, cell6216_ok⟩, ⟨cell6217, cell6217_ok⟩, ⟨cell6218, cell6218_ok⟩, ⟨cell6219, cell6219_ok⟩, ⟨cell6220, cell6220_ok⟩, ⟨cell6221, cell6221_ok⟩, ⟨cell6222, cell6222_ok⟩, ⟨cell6223, cell6223_ok⟩, ⟨cell6224, cell6224_ok⟩, ⟨cell6225, cell6225_ok⟩, ⟨cell6226, cell6226_ok⟩, ⟨cell6227, cell6227_ok⟩],
  #[⟨cell6228, cell6228_ok⟩, ⟨cell6229, cell6229_ok⟩, ⟨cell6230, cell6230_ok⟩, ⟨cell6231, cell6231_ok⟩, ⟨cell6232, cell6232_ok⟩, ⟨cell6233, cell6233_ok⟩, ⟨cell6234, cell6234_ok⟩, ⟨cell6235, cell6235_ok⟩, ⟨cell6236, cell6236_ok⟩, ⟨cell6237, cell6237_ok⟩, ⟨cell6238, cell6238_ok⟩, ⟨cell6239, cell6239_ok⟩],
  #[⟨cell6240, cell6240_ok⟩, ⟨cell6241, cell6241_ok⟩, ⟨cell6242, cell6242_ok⟩, ⟨cell6243, cell6243_ok⟩, ⟨cell6244, cell6244_ok⟩, ⟨cell6245, cell6245_ok⟩, ⟨cell6246, cell6246_ok⟩, ⟨cell6247, cell6247_ok⟩, ⟨cell6248, cell6248_ok⟩, ⟨cell6249, cell6249_ok⟩, ⟨cell6250, cell6250_ok⟩, ⟨cell6251, cell6251_ok⟩],
  #[⟨cell6252, cell6252_ok⟩, ⟨cell6253, cell6253_ok⟩, ⟨cell6254, cell6254_ok⟩, ⟨cell6255, cell6255_ok⟩, ⟨cell6256, cell6256_ok⟩, ⟨cell6257, cell6257_ok⟩, ⟨cell6258, cell6258_ok⟩, ⟨cell6259, cell6259_ok⟩, ⟨cell6260, cell6260_ok⟩, ⟨cell6261, cell6261_ok⟩, ⟨cell6262, cell6262_ok⟩, ⟨cell6263, cell6263_ok⟩],
  #[⟨cell6264, cell6264_ok⟩, ⟨cell6265, cell6265_ok⟩, ⟨cell6266, cell6266_ok⟩, ⟨cell6267, cell6267_ok⟩, ⟨cell6268, cell6268_ok⟩, ⟨cell6269, cell6269_ok⟩, ⟨cell6270, cell6270_ok⟩, ⟨cell6271, cell6271_ok⟩, ⟨cell6272, cell6272_ok⟩, ⟨cell6273, cell6273_ok⟩, ⟨cell6274, cell6274_ok⟩, ⟨cell6275, cell6275_ok⟩],
  #[⟨cell6276, cell6276_ok⟩, ⟨cell6277, cell6277_ok⟩, ⟨cell6278, cell6278_ok⟩, ⟨cell6279, cell6279_ok⟩, ⟨cell6280, cell6280_ok⟩, ⟨cell6281, cell6281_ok⟩, ⟨cell6282, cell6282_ok⟩, ⟨cell6283, cell6283_ok⟩, ⟨cell6284, cell6284_ok⟩, ⟨cell6285, cell6285_ok⟩, ⟨cell6286, cell6286_ok⟩, ⟨cell6287, cell6287_ok⟩],
  #[⟨cell6288, cell6288_ok⟩, ⟨cell6289, cell6289_ok⟩, ⟨cell6290, cell6290_ok⟩, ⟨cell6291, cell6291_ok⟩, ⟨cell6292, cell6292_ok⟩, ⟨cell6293, cell6293_ok⟩, ⟨cell6294, cell6294_ok⟩, ⟨cell6295, cell6295_ok⟩, ⟨cell6296, cell6296_ok⟩, ⟨cell6297, cell6297_ok⟩, ⟨cell6298, cell6298_ok⟩, ⟨cell6299, cell6299_ok⟩],
  #[⟨cell6300, cell6300_ok⟩, ⟨cell6301, cell6301_ok⟩, ⟨cell6302, cell6302_ok⟩, ⟨cell6303, cell6303_ok⟩, ⟨cell6304, cell6304_ok⟩, ⟨cell6305, cell6305_ok⟩, ⟨cell6306, cell6306_ok⟩, ⟨cell6307, cell6307_ok⟩, ⟨cell6308, cell6308_ok⟩, ⟨cell6309, cell6309_ok⟩, ⟨cell6310, cell6310_ok⟩, ⟨cell6311, cell6311_ok⟩],
  #[⟨cell6312, cell6312_ok⟩, ⟨cell6313, cell6313_ok⟩, ⟨cell6314, cell6314_ok⟩, ⟨cell6315, cell6315_ok⟩, ⟨cell6316, cell6316_ok⟩, ⟨cell6317, cell6317_ok⟩, ⟨cell6318, cell6318_ok⟩, ⟨cell6319, cell6319_ok⟩, ⟨cell6320, cell6320_ok⟩, ⟨cell6321, cell6321_ok⟩, ⟨cell6322, cell6322_ok⟩, ⟨cell6323, cell6323_ok⟩],
  #[⟨cell6324, cell6324_ok⟩, ⟨cell6325, cell6325_ok⟩, ⟨cell6326, cell6326_ok⟩, ⟨cell6327, cell6327_ok⟩, ⟨cell6328, cell6328_ok⟩, ⟨cell6329, cell6329_ok⟩, ⟨cell6330, cell6330_ok⟩, ⟨cell6331, cell6331_ok⟩, ⟨cell6332, cell6332_ok⟩, ⟨cell6333, cell6333_ok⟩, ⟨cell6334, cell6334_ok⟩, ⟨cell6335, cell6335_ok⟩],
  #[⟨cell6336, cell6336_ok⟩, ⟨cell6337, cell6337_ok⟩, ⟨cell6338, cell6338_ok⟩, ⟨cell6339, cell6339_ok⟩, ⟨cell6340, cell6340_ok⟩, ⟨cell6341, cell6341_ok⟩, ⟨cell6342, cell6342_ok⟩, ⟨cell6343, cell6343_ok⟩, ⟨cell6344, cell6344_ok⟩, ⟨cell6345, cell6345_ok⟩, ⟨cell6346, cell6346_ok⟩, ⟨cell6347, cell6347_ok⟩],
  #[⟨cell6348, cell6348_ok⟩, ⟨cell6349, cell6349_ok⟩, ⟨cell6350, cell6350_ok⟩, ⟨cell6351, cell6351_ok⟩, ⟨cell6352, cell6352_ok⟩, ⟨cell6353, cell6353_ok⟩, ⟨cell6354, cell6354_ok⟩, ⟨cell6355, cell6355_ok⟩, ⟨cell6356, cell6356_ok⟩, ⟨cell6357, cell6357_ok⟩, ⟨cell6358, cell6358_ok⟩, ⟨cell6359, cell6359_ok⟩],
  #[⟨cell6360, cell6360_ok⟩, ⟨cell6361, cell6361_ok⟩, ⟨cell6362, cell6362_ok⟩, ⟨cell6363, cell6363_ok⟩, ⟨cell6364, cell6364_ok⟩, ⟨cell6365, cell6365_ok⟩, ⟨cell6366, cell6366_ok⟩, ⟨cell6367, cell6367_ok⟩, ⟨cell6368, cell6368_ok⟩, ⟨cell6369, cell6369_ok⟩, ⟨cell6370, cell6370_ok⟩, ⟨cell6371, cell6371_ok⟩],
  #[⟨cell6372, cell6372_ok⟩, ⟨cell6373, cell6373_ok⟩, ⟨cell6374, cell6374_ok⟩, ⟨cell6375, cell6375_ok⟩, ⟨cell6376, cell6376_ok⟩, ⟨cell6377, cell6377_ok⟩, ⟨cell6378, cell6378_ok⟩, ⟨cell6379, cell6379_ok⟩, ⟨cell6380, cell6380_ok⟩, ⟨cell6381, cell6381_ok⟩, ⟨cell6382, cell6382_ok⟩, ⟨cell6383, cell6383_ok⟩],
  #[⟨cell6384, cell6384_ok⟩, ⟨cell6385, cell6385_ok⟩, ⟨cell6386, cell6386_ok⟩, ⟨cell6387, cell6387_ok⟩, ⟨cell6388, cell6388_ok⟩, ⟨cell6389, cell6389_ok⟩, ⟨cell6390, cell6390_ok⟩, ⟨cell6391, cell6391_ok⟩, ⟨cell6392, cell6392_ok⟩, ⟨cell6393, cell6393_ok⟩, ⟨cell6394, cell6394_ok⟩, ⟨cell6395, cell6395_ok⟩],
  #[⟨cell6396, cell6396_ok⟩, ⟨cell6397, cell6397_ok⟩, ⟨cell6398, cell6398_ok⟩, ⟨cell6399, cell6399_ok⟩, ⟨cell6400, cell6400_ok⟩, ⟨cell6401, cell6401_ok⟩, ⟨cell6402, cell6402_ok⟩, ⟨cell6403, cell6403_ok⟩, ⟨cell6404, cell6404_ok⟩, ⟨cell6405, cell6405_ok⟩, ⟨cell6406, cell6406_ok⟩, ⟨cell6407, cell6407_ok⟩],
  #[⟨cell6408, cell6408_ok⟩, ⟨cell6409, cell6409_ok⟩, ⟨cell6410, cell6410_ok⟩, ⟨cell6411, cell6411_ok⟩, ⟨cell6412, cell6412_ok⟩, ⟨cell6413, cell6413_ok⟩, ⟨cell6414, cell6414_ok⟩, ⟨cell6415, cell6415_ok⟩, ⟨cell6416, cell6416_ok⟩, ⟨cell6417, cell6417_ok⟩, ⟨cell6418, cell6418_ok⟩, ⟨cell6419, cell6419_ok⟩],
  #[⟨cell6420, cell6420_ok⟩, ⟨cell6421, cell6421_ok⟩, ⟨cell6422, cell6422_ok⟩, ⟨cell6423, cell6423_ok⟩, ⟨cell6424, cell6424_ok⟩, ⟨cell6425, cell6425_ok⟩, ⟨cell6426, cell6426_ok⟩, ⟨cell6427, cell6427_ok⟩, ⟨cell6428, cell6428_ok⟩, ⟨cell6429, cell6429_ok⟩, ⟨cell6430, cell6430_ok⟩, ⟨cell6431, cell6431_ok⟩],
  #[⟨cell6432, cell6432_ok⟩, ⟨cell6433, cell6433_ok⟩, ⟨cell6434, cell6434_ok⟩, ⟨cell6435, cell6435_ok⟩, ⟨cell6436, cell6436_ok⟩, ⟨cell6437, cell6437_ok⟩, ⟨cell6438, cell6438_ok⟩, ⟨cell6439, cell6439_ok⟩, ⟨cell6440, cell6440_ok⟩, ⟨cell6441, cell6441_ok⟩, ⟨cell6442, cell6442_ok⟩, ⟨cell6443, cell6443_ok⟩],
  #[⟨cell6444, cell6444_ok⟩, ⟨cell6445, cell6445_ok⟩, ⟨cell6446, cell6446_ok⟩, ⟨cell6447, cell6447_ok⟩, ⟨cell6448, cell6448_ok⟩, ⟨cell6449, cell6449_ok⟩, ⟨cell6450, cell6450_ok⟩, ⟨cell6451, cell6451_ok⟩, ⟨cell6452, cell6452_ok⟩, ⟨cell6453, cell6453_ok⟩, ⟨cell6454, cell6454_ok⟩, ⟨cell6455, cell6455_ok⟩],
  #[⟨cell6456, cell6456_ok⟩, ⟨cell6457, cell6457_ok⟩, ⟨cell6458, cell6458_ok⟩, ⟨cell6459, cell6459_ok⟩, ⟨cell6460, cell6460_ok⟩, ⟨cell6461, cell6461_ok⟩, ⟨cell6462, cell6462_ok⟩, ⟨cell6463, cell6463_ok⟩, ⟨cell6464, cell6464_ok⟩, ⟨cell6465, cell6465_ok⟩, ⟨cell6466, cell6466_ok⟩, ⟨cell6467, cell6467_ok⟩],
  #[⟨cell6468, cell6468_ok⟩, ⟨cell6469, cell6469_ok⟩, ⟨cell6470, cell6470_ok⟩, ⟨cell6471, cell6471_ok⟩, ⟨cell6472, cell6472_ok⟩, ⟨cell6473, cell6473_ok⟩, ⟨cell6474, cell6474_ok⟩, ⟨cell6475, cell6475_ok⟩, ⟨cell6476, cell6476_ok⟩, ⟨cell6477, cell6477_ok⟩, ⟨cell6478, cell6478_ok⟩, ⟨cell6479, cell6479_ok⟩],
  #[⟨cell6480, cell6480_ok⟩, ⟨cell6481, cell6481_ok⟩, ⟨cell6482, cell6482_ok⟩, ⟨cell6483, cell6483_ok⟩, ⟨cell6484, cell6484_ok⟩, ⟨cell6485, cell6485_ok⟩, ⟨cell6486, cell6486_ok⟩, ⟨cell6487, cell6487_ok⟩, ⟨cell6488, cell6488_ok⟩, ⟨cell6489, cell6489_ok⟩, ⟨cell6490, cell6490_ok⟩, ⟨cell6491, cell6491_ok⟩],
  #[⟨cell6492, cell6492_ok⟩, ⟨cell6493, cell6493_ok⟩, ⟨cell6494, cell6494_ok⟩, ⟨cell6495, cell6495_ok⟩, ⟨cell6496, cell6496_ok⟩, ⟨cell6497, cell6497_ok⟩, ⟨cell6498, cell6498_ok⟩, ⟨cell6499, cell6499_ok⟩, ⟨cell6500, cell6500_ok⟩, ⟨cell6501, cell6501_ok⟩, ⟨cell6502, cell6502_ok⟩, ⟨cell6503, cell6503_ok⟩],
  #[⟨cell6504, cell6504_ok⟩, ⟨cell6505, cell6505_ok⟩, ⟨cell6506, cell6506_ok⟩, ⟨cell6507, cell6507_ok⟩, ⟨cell6508, cell6508_ok⟩, ⟨cell6509, cell6509_ok⟩, ⟨cell6510, cell6510_ok⟩, ⟨cell6511, cell6511_ok⟩, ⟨cell6512, cell6512_ok⟩, ⟨cell6513, cell6513_ok⟩, ⟨cell6514, cell6514_ok⟩, ⟨cell6515, cell6515_ok⟩],
  #[⟨cell6516, cell6516_ok⟩, ⟨cell6517, cell6517_ok⟩, ⟨cell6518, cell6518_ok⟩, ⟨cell6519, cell6519_ok⟩, ⟨cell6520, cell6520_ok⟩, ⟨cell6521, cell6521_ok⟩, ⟨cell6522, cell6522_ok⟩, ⟨cell6523, cell6523_ok⟩, ⟨cell6524, cell6524_ok⟩, ⟨cell6525, cell6525_ok⟩, ⟨cell6526, cell6526_ok⟩, ⟨cell6527, cell6527_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-6144
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell6144, cell6144_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok6144 : checkRange 6144 agrees 32 = true := by decide +kernel

private theorem ok6176 : checkRange 6176 agrees 32 = true := by decide +kernel

private theorem ok6208 : checkRange 6208 agrees 32 = true := by decide +kernel

private theorem ok6240 : checkRange 6240 agrees 32 = true := by decide +kernel

private theorem ok6272 : checkRange 6272 agrees 32 = true := by decide +kernel

private theorem ok6304 : checkRange 6304 agrees 32 = true := by decide +kernel

private theorem ok6336 : checkRange 6336 agrees 32 = true := by decide +kernel

private theorem ok6368 : checkRange 6368 agrees 32 = true := by decide +kernel

private theorem ok6400 : checkRange 6400 agrees 32 = true := by decide +kernel

private theorem ok6432 : checkRange 6432 agrees 32 = true := by decide +kernel

private theorem ok6464 : checkRange 6464 agrees 32 = true := by decide +kernel

private theorem ok6496 : checkRange 6496 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 6144 agrees 384 = true :=
  (checked_append 6144 agrees 192 192
    (checked_append 6144 agrees 96 96
    (checked_append 6144 agrees 32 64
    ok6144 (checked_append 6176 agrees 32 32
    ok6176 ok6208)) (checked_append 6240 agrees 32 64
    ok6240 (checked_append 6272 agrees 32 32
    ok6272 ok6304))) (checked_append 6336 agrees 96 96
    (checked_append 6336 agrees 32 64
    ok6336 (checked_append 6368 agrees 32 32
    ok6368 ok6400)) (checked_append 6432 agrees 32 64
    ok6432 (checked_append 6464 agrees 32 32
    ok6464 ok6496))))

theorem supply (j : Nat) (hlo : 6144 ≤ j) (hhi : j < 6528) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 6144 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From6144
end QatlibOpenQuestions.MUB6.TaoRefined
