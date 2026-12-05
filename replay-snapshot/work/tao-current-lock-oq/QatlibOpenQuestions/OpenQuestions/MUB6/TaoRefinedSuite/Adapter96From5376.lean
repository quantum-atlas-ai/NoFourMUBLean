module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From5376
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [5376,5631)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From5376

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_5376_5631

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell5376, cell5376_ok⟩, ⟨cell5377, cell5377_ok⟩, ⟨cell5378, cell5378_ok⟩, ⟨cell5379, cell5379_ok⟩, ⟨cell5380, cell5380_ok⟩, ⟨cell5381, cell5381_ok⟩, ⟨cell5382, cell5382_ok⟩, ⟨cell5383, cell5383_ok⟩, ⟨cell5384, cell5384_ok⟩, ⟨cell5385, cell5385_ok⟩, ⟨cell5386, cell5386_ok⟩, ⟨cell5387, cell5387_ok⟩],
  #[⟨cell5388, cell5388_ok⟩, ⟨cell5389, cell5389_ok⟩, ⟨cell5390, cell5390_ok⟩, ⟨cell5391, cell5391_ok⟩, ⟨cell5392, cell5392_ok⟩, ⟨cell5393, cell5393_ok⟩, ⟨cell5394, cell5394_ok⟩, ⟨cell5395, cell5395_ok⟩, ⟨cell5396, cell5396_ok⟩, ⟨cell5397, cell5397_ok⟩, ⟨cell5398, cell5398_ok⟩, ⟨cell5399, cell5399_ok⟩],
  #[⟨cell5400, cell5400_ok⟩, ⟨cell5401, cell5401_ok⟩, ⟨cell5402, cell5402_ok⟩, ⟨cell5403, cell5403_ok⟩, ⟨cell5404, cell5404_ok⟩, ⟨cell5405, cell5405_ok⟩, ⟨cell5406, cell5406_ok⟩, ⟨cell5407, cell5407_ok⟩, ⟨cell5408, cell5408_ok⟩, ⟨cell5409, cell5409_ok⟩, ⟨cell5410, cell5410_ok⟩, ⟨cell5411, cell5411_ok⟩],
  #[⟨cell5412, cell5412_ok⟩, ⟨cell5413, cell5413_ok⟩, ⟨cell5414, cell5414_ok⟩, ⟨cell5415, cell5415_ok⟩, ⟨cell5416, cell5416_ok⟩, ⟨cell5417, cell5417_ok⟩, ⟨cell5418, cell5418_ok⟩, ⟨cell5419, cell5419_ok⟩, ⟨cell5420, cell5420_ok⟩, ⟨cell5421, cell5421_ok⟩, ⟨cell5422, cell5422_ok⟩, ⟨cell5423, cell5423_ok⟩],
  #[⟨cell5424, cell5424_ok⟩, ⟨cell5425, cell5425_ok⟩, ⟨cell5426, cell5426_ok⟩, ⟨cell5427, cell5427_ok⟩, ⟨cell5428, cell5428_ok⟩, ⟨cell5429, cell5429_ok⟩, ⟨cell5430, cell5430_ok⟩, ⟨cell5431, cell5431_ok⟩, ⟨cell5432, cell5432_ok⟩, ⟨cell5433, cell5433_ok⟩, ⟨cell5434, cell5434_ok⟩, ⟨cell5435, cell5435_ok⟩],
  #[⟨cell5436, cell5436_ok⟩, ⟨cell5437, cell5437_ok⟩, ⟨cell5438, cell5438_ok⟩, ⟨cell5439, cell5439_ok⟩, ⟨cell5440, cell5440_ok⟩, ⟨cell5441, cell5441_ok⟩, ⟨cell5442, cell5442_ok⟩, ⟨cell5443, cell5443_ok⟩, ⟨cell5444, cell5444_ok⟩, ⟨cell5445, cell5445_ok⟩, ⟨cell5446, cell5446_ok⟩, ⟨cell5447, cell5447_ok⟩],
  #[⟨cell5448, cell5448_ok⟩, ⟨cell5449, cell5449_ok⟩, ⟨cell5450, cell5450_ok⟩, ⟨cell5451, cell5451_ok⟩, ⟨cell5452, cell5452_ok⟩, ⟨cell5453, cell5453_ok⟩, ⟨cell5454, cell5454_ok⟩, ⟨cell5455, cell5455_ok⟩, ⟨cell5456, cell5456_ok⟩, ⟨cell5457, cell5457_ok⟩, ⟨cell5458, cell5458_ok⟩, ⟨cell5459, cell5459_ok⟩],
  #[⟨cell5460, cell5460_ok⟩, ⟨cell5461, cell5461_ok⟩, ⟨cell5462, cell5462_ok⟩, ⟨cell5463, cell5463_ok⟩, ⟨cell5464, cell5464_ok⟩, ⟨cell5465, cell5465_ok⟩, ⟨cell5466, cell5466_ok⟩, ⟨cell5467, cell5467_ok⟩, ⟨cell5468, cell5468_ok⟩, ⟨cell5469, cell5469_ok⟩, ⟨cell5470, cell5470_ok⟩, ⟨cell5471, cell5471_ok⟩],
  #[⟨cell5472, cell5472_ok⟩, ⟨cell5473, cell5473_ok⟩, ⟨cell5474, cell5474_ok⟩, ⟨cell5475, cell5475_ok⟩, ⟨cell5476, cell5476_ok⟩, ⟨cell5477, cell5477_ok⟩, ⟨cell5478, cell5478_ok⟩, ⟨cell5479, cell5479_ok⟩, ⟨cell5480, cell5480_ok⟩, ⟨cell5481, cell5481_ok⟩, ⟨cell5482, cell5482_ok⟩, ⟨cell5483, cell5483_ok⟩],
  #[⟨cell5484, cell5484_ok⟩, ⟨cell5485, cell5485_ok⟩, ⟨cell5486, cell5486_ok⟩, ⟨cell5487, cell5487_ok⟩, ⟨cell5488, cell5488_ok⟩, ⟨cell5489, cell5489_ok⟩, ⟨cell5490, cell5490_ok⟩, ⟨cell5491, cell5491_ok⟩, ⟨cell5492, cell5492_ok⟩, ⟨cell5493, cell5493_ok⟩, ⟨cell5494, cell5494_ok⟩, ⟨cell5495, cell5495_ok⟩],
  #[⟨cell5496, cell5496_ok⟩, ⟨cell5497, cell5497_ok⟩, ⟨cell5498, cell5498_ok⟩, ⟨cell5499, cell5499_ok⟩, ⟨cell5500, cell5500_ok⟩, ⟨cell5501, cell5501_ok⟩, ⟨cell5502, cell5502_ok⟩, ⟨cell5503, cell5503_ok⟩, ⟨cell5504, cell5504_ok⟩, ⟨cell5505, cell5505_ok⟩, ⟨cell5506, cell5506_ok⟩, ⟨cell5507, cell5507_ok⟩],
  #[⟨cell5508, cell5508_ok⟩, ⟨cell5509, cell5509_ok⟩, ⟨cell5510, cell5510_ok⟩, ⟨cell5511, cell5511_ok⟩, ⟨cell5512, cell5512_ok⟩, ⟨cell5513, cell5513_ok⟩, ⟨cell5514, cell5514_ok⟩, ⟨cell5515, cell5515_ok⟩, ⟨cell5516, cell5516_ok⟩, ⟨cell5517, cell5517_ok⟩, ⟨cell5518, cell5518_ok⟩, ⟨cell5519, cell5519_ok⟩],
  #[⟨cell5520, cell5520_ok⟩, ⟨cell5521, cell5521_ok⟩, ⟨cell5522, cell5522_ok⟩, ⟨cell5523, cell5523_ok⟩, ⟨cell5524, cell5524_ok⟩, ⟨cell5525, cell5525_ok⟩, ⟨cell5526, cell5526_ok⟩, ⟨cell5527, cell5527_ok⟩, ⟨cell5528, cell5528_ok⟩, ⟨cell5529, cell5529_ok⟩, ⟨cell5530, cell5530_ok⟩, ⟨cell5531, cell5531_ok⟩],
  #[⟨cell5532, cell5532_ok⟩, ⟨cell5533, cell5533_ok⟩, ⟨cell5534, cell5534_ok⟩, ⟨cell5535, cell5535_ok⟩, ⟨cell5536, cell5536_ok⟩, ⟨cell5537, cell5537_ok⟩, ⟨cell5538, cell5538_ok⟩, ⟨cell5539, cell5539_ok⟩, ⟨cell5540, cell5540_ok⟩, ⟨cell5541, cell5541_ok⟩, ⟨cell5542, cell5542_ok⟩, ⟨cell5543, cell5543_ok⟩],
  #[⟨cell5544, cell5544_ok⟩, ⟨cell5545, cell5545_ok⟩, ⟨cell5546, cell5546_ok⟩, ⟨cell5547, cell5547_ok⟩, ⟨cell5548, cell5548_ok⟩, ⟨cell5549, cell5549_ok⟩, ⟨cell5550, cell5550_ok⟩, ⟨cell5551, cell5551_ok⟩, ⟨cell5552, cell5552_ok⟩, ⟨cell5553, cell5553_ok⟩, ⟨cell5554, cell5554_ok⟩, ⟨cell5555, cell5555_ok⟩],
  #[⟨cell5556, cell5556_ok⟩, ⟨cell5557, cell5557_ok⟩, ⟨cell5558, cell5558_ok⟩, ⟨cell5559, cell5559_ok⟩, ⟨cell5560, cell5560_ok⟩, ⟨cell5561, cell5561_ok⟩, ⟨cell5562, cell5562_ok⟩, ⟨cell5563, cell5563_ok⟩, ⟨cell5564, cell5564_ok⟩, ⟨cell5565, cell5565_ok⟩, ⟨cell5566, cell5566_ok⟩, ⟨cell5567, cell5567_ok⟩],
  #[⟨cell5568, cell5568_ok⟩, ⟨cell5569, cell5569_ok⟩, ⟨cell5570, cell5570_ok⟩, ⟨cell5571, cell5571_ok⟩, ⟨cell5572, cell5572_ok⟩, ⟨cell5573, cell5573_ok⟩, ⟨cell5574, cell5574_ok⟩, ⟨cell5575, cell5575_ok⟩, ⟨cell5576, cell5576_ok⟩, ⟨cell5577, cell5577_ok⟩, ⟨cell5578, cell5578_ok⟩, ⟨cell5579, cell5579_ok⟩],
  #[⟨cell5580, cell5580_ok⟩, ⟨cell5581, cell5581_ok⟩, ⟨cell5582, cell5582_ok⟩, ⟨cell5583, cell5583_ok⟩, ⟨cell5584, cell5584_ok⟩, ⟨cell5585, cell5585_ok⟩, ⟨cell5586, cell5586_ok⟩, ⟨cell5587, cell5587_ok⟩, ⟨cell5588, cell5588_ok⟩, ⟨cell5589, cell5589_ok⟩, ⟨cell5590, cell5590_ok⟩, ⟨cell5591, cell5591_ok⟩],
  #[⟨cell5592, cell5592_ok⟩, ⟨cell5593, cell5593_ok⟩, ⟨cell5594, cell5594_ok⟩, ⟨cell5595, cell5595_ok⟩, ⟨cell5596, cell5596_ok⟩, ⟨cell5597, cell5597_ok⟩, ⟨cell5598, cell5598_ok⟩, ⟨cell5599, cell5599_ok⟩, ⟨cell5600, cell5600_ok⟩, ⟨cell5601, cell5601_ok⟩, ⟨cell5602, cell5602_ok⟩, ⟨cell5603, cell5603_ok⟩],
  #[⟨cell5604, cell5604_ok⟩, ⟨cell5605, cell5605_ok⟩, ⟨cell5606, cell5606_ok⟩, ⟨cell5607, cell5607_ok⟩, ⟨cell5608, cell5608_ok⟩, ⟨cell5609, cell5609_ok⟩, ⟨cell5610, cell5610_ok⟩, ⟨cell5611, cell5611_ok⟩, ⟨cell5612, cell5612_ok⟩, ⟨cell5613, cell5613_ok⟩, ⟨cell5614, cell5614_ok⟩, ⟨cell5615, cell5615_ok⟩],
  #[⟨cell5616, cell5616_ok⟩, ⟨cell5617, cell5617_ok⟩, ⟨cell5618, cell5618_ok⟩, ⟨cell5619, cell5619_ok⟩, ⟨cell5620, cell5620_ok⟩, ⟨cell5621, cell5621_ok⟩, ⟨cell5622, cell5622_ok⟩, ⟨cell5623, cell5623_ok⟩, ⟨cell5624, cell5624_ok⟩, ⟨cell5625, cell5625_ok⟩, ⟨cell5626, cell5626_ok⟩, ⟨cell5627, cell5627_ok⟩],
  #[⟨cell5628, cell5628_ok⟩, ⟨cell5629, cell5629_ok⟩, ⟨cell5630, cell5630_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-5376
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell5376, cell5376_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok5376 : checkRange 5376 agrees 32 = true := by decide +kernel

private theorem ok5408 : checkRange 5408 agrees 32 = true := by decide +kernel

private theorem ok5440 : checkRange 5440 agrees 32 = true := by decide +kernel

private theorem ok5472 : checkRange 5472 agrees 32 = true := by decide +kernel

private theorem ok5504 : checkRange 5504 agrees 32 = true := by decide +kernel

private theorem ok5536 : checkRange 5536 agrees 32 = true := by decide +kernel

private theorem ok5568 : checkRange 5568 agrees 32 = true := by decide +kernel

private theorem ok5600 : checkRange 5600 agrees 31 = true := by decide +kernel

private theorem allOk : checkRange 5376 agrees 255 = true :=
  (checked_append 5376 agrees 128 127
    (checked_append 5376 agrees 64 64
    (checked_append 5376 agrees 32 32
    ok5376 ok5408) (checked_append 5440 agrees 32 32
    ok5440 ok5472)) (checked_append 5504 agrees 64 63
    (checked_append 5504 agrees 32 32
    ok5504 ok5536) (checked_append 5568 agrees 32 31
    ok5568 ok5600)))

theorem supply (j : Nat) (hlo : 5376 ≤ j) (hhi : j < 5631) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 5376 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From5376
end QatlibOpenQuestions.MUB6.TaoRefined
