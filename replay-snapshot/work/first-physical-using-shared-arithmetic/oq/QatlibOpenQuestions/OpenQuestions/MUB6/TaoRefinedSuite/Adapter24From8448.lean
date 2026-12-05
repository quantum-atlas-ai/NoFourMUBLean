module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From8448
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [8448,8832)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From8448

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_8448_8832

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell8448, cell8448_ok⟩, ⟨cell8449, cell8449_ok⟩, ⟨cell8450, cell8450_ok⟩, ⟨cell8451, cell8451_ok⟩, ⟨cell8452, cell8452_ok⟩, ⟨cell8453, cell8453_ok⟩, ⟨cell8454, cell8454_ok⟩, ⟨cell8455, cell8455_ok⟩, ⟨cell8456, cell8456_ok⟩, ⟨cell8457, cell8457_ok⟩, ⟨cell8458, cell8458_ok⟩, ⟨cell8459, cell8459_ok⟩],
  #[⟨cell8460, cell8460_ok⟩, ⟨cell8461, cell8461_ok⟩, ⟨cell8462, cell8462_ok⟩, ⟨cell8463, cell8463_ok⟩, ⟨cell8464, cell8464_ok⟩, ⟨cell8465, cell8465_ok⟩, ⟨cell8466, cell8466_ok⟩, ⟨cell8467, cell8467_ok⟩, ⟨cell8468, cell8468_ok⟩, ⟨cell8469, cell8469_ok⟩, ⟨cell8470, cell8470_ok⟩, ⟨cell8471, cell8471_ok⟩],
  #[⟨cell8472, cell8472_ok⟩, ⟨cell8473, cell8473_ok⟩, ⟨cell8474, cell8474_ok⟩, ⟨cell8475, cell8475_ok⟩, ⟨cell8476, cell8476_ok⟩, ⟨cell8477, cell8477_ok⟩, ⟨cell8478, cell8478_ok⟩, ⟨cell8479, cell8479_ok⟩, ⟨cell8480, cell8480_ok⟩, ⟨cell8481, cell8481_ok⟩, ⟨cell8482, cell8482_ok⟩, ⟨cell8483, cell8483_ok⟩],
  #[⟨cell8484, cell8484_ok⟩, ⟨cell8485, cell8485_ok⟩, ⟨cell8486, cell8486_ok⟩, ⟨cell8487, cell8487_ok⟩, ⟨cell8488, cell8488_ok⟩, ⟨cell8489, cell8489_ok⟩, ⟨cell8490, cell8490_ok⟩, ⟨cell8491, cell8491_ok⟩, ⟨cell8492, cell8492_ok⟩, ⟨cell8493, cell8493_ok⟩, ⟨cell8494, cell8494_ok⟩, ⟨cell8495, cell8495_ok⟩],
  #[⟨cell8496, cell8496_ok⟩, ⟨cell8497, cell8497_ok⟩, ⟨cell8498, cell8498_ok⟩, ⟨cell8499, cell8499_ok⟩, ⟨cell8500, cell8500_ok⟩, ⟨cell8501, cell8501_ok⟩, ⟨cell8502, cell8502_ok⟩, ⟨cell8503, cell8503_ok⟩, ⟨cell8504, cell8504_ok⟩, ⟨cell8505, cell8505_ok⟩, ⟨cell8506, cell8506_ok⟩, ⟨cell8507, cell8507_ok⟩],
  #[⟨cell8508, cell8508_ok⟩, ⟨cell8509, cell8509_ok⟩, ⟨cell8510, cell8510_ok⟩, ⟨cell8511, cell8511_ok⟩, ⟨cell8512, cell8512_ok⟩, ⟨cell8513, cell8513_ok⟩, ⟨cell8514, cell8514_ok⟩, ⟨cell8515, cell8515_ok⟩, ⟨cell8516, cell8516_ok⟩, ⟨cell8517, cell8517_ok⟩, ⟨cell8518, cell8518_ok⟩, ⟨cell8519, cell8519_ok⟩],
  #[⟨cell8520, cell8520_ok⟩, ⟨cell8521, cell8521_ok⟩, ⟨cell8522, cell8522_ok⟩, ⟨cell8523, cell8523_ok⟩, ⟨cell8524, cell8524_ok⟩, ⟨cell8525, cell8525_ok⟩, ⟨cell8526, cell8526_ok⟩, ⟨cell8527, cell8527_ok⟩, ⟨cell8528, cell8528_ok⟩, ⟨cell8529, cell8529_ok⟩, ⟨cell8530, cell8530_ok⟩, ⟨cell8531, cell8531_ok⟩],
  #[⟨cell8532, cell8532_ok⟩, ⟨cell8533, cell8533_ok⟩, ⟨cell8534, cell8534_ok⟩, ⟨cell8535, cell8535_ok⟩, ⟨cell8536, cell8536_ok⟩, ⟨cell8537, cell8537_ok⟩, ⟨cell8538, cell8538_ok⟩, ⟨cell8539, cell8539_ok⟩, ⟨cell8540, cell8540_ok⟩, ⟨cell8541, cell8541_ok⟩, ⟨cell8542, cell8542_ok⟩, ⟨cell8543, cell8543_ok⟩],
  #[⟨cell8544, cell8544_ok⟩, ⟨cell8545, cell8545_ok⟩, ⟨cell8546, cell8546_ok⟩, ⟨cell8547, cell8547_ok⟩, ⟨cell8548, cell8548_ok⟩, ⟨cell8549, cell8549_ok⟩, ⟨cell8550, cell8550_ok⟩, ⟨cell8551, cell8551_ok⟩, ⟨cell8552, cell8552_ok⟩, ⟨cell8553, cell8553_ok⟩, ⟨cell8554, cell8554_ok⟩, ⟨cell8555, cell8555_ok⟩],
  #[⟨cell8556, cell8556_ok⟩, ⟨cell8557, cell8557_ok⟩, ⟨cell8558, cell8558_ok⟩, ⟨cell8559, cell8559_ok⟩, ⟨cell8560, cell8560_ok⟩, ⟨cell8561, cell8561_ok⟩, ⟨cell8562, cell8562_ok⟩, ⟨cell8563, cell8563_ok⟩, ⟨cell8564, cell8564_ok⟩, ⟨cell8565, cell8565_ok⟩, ⟨cell8566, cell8566_ok⟩, ⟨cell8567, cell8567_ok⟩],
  #[⟨cell8568, cell8568_ok⟩, ⟨cell8569, cell8569_ok⟩, ⟨cell8570, cell8570_ok⟩, ⟨cell8571, cell8571_ok⟩, ⟨cell8572, cell8572_ok⟩, ⟨cell8573, cell8573_ok⟩, ⟨cell8574, cell8574_ok⟩, ⟨cell8575, cell8575_ok⟩, ⟨cell8576, cell8576_ok⟩, ⟨cell8577, cell8577_ok⟩, ⟨cell8578, cell8578_ok⟩, ⟨cell8579, cell8579_ok⟩],
  #[⟨cell8580, cell8580_ok⟩, ⟨cell8581, cell8581_ok⟩, ⟨cell8582, cell8582_ok⟩, ⟨cell8583, cell8583_ok⟩, ⟨cell8584, cell8584_ok⟩, ⟨cell8585, cell8585_ok⟩, ⟨cell8586, cell8586_ok⟩, ⟨cell8587, cell8587_ok⟩, ⟨cell8588, cell8588_ok⟩, ⟨cell8589, cell8589_ok⟩, ⟨cell8590, cell8590_ok⟩, ⟨cell8591, cell8591_ok⟩],
  #[⟨cell8592, cell8592_ok⟩, ⟨cell8593, cell8593_ok⟩, ⟨cell8594, cell8594_ok⟩, ⟨cell8595, cell8595_ok⟩, ⟨cell8596, cell8596_ok⟩, ⟨cell8597, cell8597_ok⟩, ⟨cell8598, cell8598_ok⟩, ⟨cell8599, cell8599_ok⟩, ⟨cell8600, cell8600_ok⟩, ⟨cell8601, cell8601_ok⟩, ⟨cell8602, cell8602_ok⟩, ⟨cell8603, cell8603_ok⟩],
  #[⟨cell8604, cell8604_ok⟩, ⟨cell8605, cell8605_ok⟩, ⟨cell8606, cell8606_ok⟩, ⟨cell8607, cell8607_ok⟩, ⟨cell8608, cell8608_ok⟩, ⟨cell8609, cell8609_ok⟩, ⟨cell8610, cell8610_ok⟩, ⟨cell8611, cell8611_ok⟩, ⟨cell8612, cell8612_ok⟩, ⟨cell8613, cell8613_ok⟩, ⟨cell8614, cell8614_ok⟩, ⟨cell8615, cell8615_ok⟩],
  #[⟨cell8616, cell8616_ok⟩, ⟨cell8617, cell8617_ok⟩, ⟨cell8618, cell8618_ok⟩, ⟨cell8619, cell8619_ok⟩, ⟨cell8620, cell8620_ok⟩, ⟨cell8621, cell8621_ok⟩, ⟨cell8622, cell8622_ok⟩, ⟨cell8623, cell8623_ok⟩, ⟨cell8624, cell8624_ok⟩, ⟨cell8625, cell8625_ok⟩, ⟨cell8626, cell8626_ok⟩, ⟨cell8627, cell8627_ok⟩],
  #[⟨cell8628, cell8628_ok⟩, ⟨cell8629, cell8629_ok⟩, ⟨cell8630, cell8630_ok⟩, ⟨cell8631, cell8631_ok⟩, ⟨cell8632, cell8632_ok⟩, ⟨cell8633, cell8633_ok⟩, ⟨cell8634, cell8634_ok⟩, ⟨cell8635, cell8635_ok⟩, ⟨cell8636, cell8636_ok⟩, ⟨cell8637, cell8637_ok⟩, ⟨cell8638, cell8638_ok⟩, ⟨cell8639, cell8639_ok⟩],
  #[⟨cell8640, cell8640_ok⟩, ⟨cell8641, cell8641_ok⟩, ⟨cell8642, cell8642_ok⟩, ⟨cell8643, cell8643_ok⟩, ⟨cell8644, cell8644_ok⟩, ⟨cell8645, cell8645_ok⟩, ⟨cell8646, cell8646_ok⟩, ⟨cell8647, cell8647_ok⟩, ⟨cell8648, cell8648_ok⟩, ⟨cell8649, cell8649_ok⟩, ⟨cell8650, cell8650_ok⟩, ⟨cell8651, cell8651_ok⟩],
  #[⟨cell8652, cell8652_ok⟩, ⟨cell8653, cell8653_ok⟩, ⟨cell8654, cell8654_ok⟩, ⟨cell8655, cell8655_ok⟩, ⟨cell8656, cell8656_ok⟩, ⟨cell8657, cell8657_ok⟩, ⟨cell8658, cell8658_ok⟩, ⟨cell8659, cell8659_ok⟩, ⟨cell8660, cell8660_ok⟩, ⟨cell8661, cell8661_ok⟩, ⟨cell8662, cell8662_ok⟩, ⟨cell8663, cell8663_ok⟩],
  #[⟨cell8664, cell8664_ok⟩, ⟨cell8665, cell8665_ok⟩, ⟨cell8666, cell8666_ok⟩, ⟨cell8667, cell8667_ok⟩, ⟨cell8668, cell8668_ok⟩, ⟨cell8669, cell8669_ok⟩, ⟨cell8670, cell8670_ok⟩, ⟨cell8671, cell8671_ok⟩, ⟨cell8672, cell8672_ok⟩, ⟨cell8673, cell8673_ok⟩, ⟨cell8674, cell8674_ok⟩, ⟨cell8675, cell8675_ok⟩],
  #[⟨cell8676, cell8676_ok⟩, ⟨cell8677, cell8677_ok⟩, ⟨cell8678, cell8678_ok⟩, ⟨cell8679, cell8679_ok⟩, ⟨cell8680, cell8680_ok⟩, ⟨cell8681, cell8681_ok⟩, ⟨cell8682, cell8682_ok⟩, ⟨cell8683, cell8683_ok⟩, ⟨cell8684, cell8684_ok⟩, ⟨cell8685, cell8685_ok⟩, ⟨cell8686, cell8686_ok⟩, ⟨cell8687, cell8687_ok⟩],
  #[⟨cell8688, cell8688_ok⟩, ⟨cell8689, cell8689_ok⟩, ⟨cell8690, cell8690_ok⟩, ⟨cell8691, cell8691_ok⟩, ⟨cell8692, cell8692_ok⟩, ⟨cell8693, cell8693_ok⟩, ⟨cell8694, cell8694_ok⟩, ⟨cell8695, cell8695_ok⟩, ⟨cell8696, cell8696_ok⟩, ⟨cell8697, cell8697_ok⟩, ⟨cell8698, cell8698_ok⟩, ⟨cell8699, cell8699_ok⟩],
  #[⟨cell8700, cell8700_ok⟩, ⟨cell8701, cell8701_ok⟩, ⟨cell8702, cell8702_ok⟩, ⟨cell8703, cell8703_ok⟩, ⟨cell8704, cell8704_ok⟩, ⟨cell8705, cell8705_ok⟩, ⟨cell8706, cell8706_ok⟩, ⟨cell8707, cell8707_ok⟩, ⟨cell8708, cell8708_ok⟩, ⟨cell8709, cell8709_ok⟩, ⟨cell8710, cell8710_ok⟩, ⟨cell8711, cell8711_ok⟩],
  #[⟨cell8712, cell8712_ok⟩, ⟨cell8713, cell8713_ok⟩, ⟨cell8714, cell8714_ok⟩, ⟨cell8715, cell8715_ok⟩, ⟨cell8716, cell8716_ok⟩, ⟨cell8717, cell8717_ok⟩, ⟨cell8718, cell8718_ok⟩, ⟨cell8719, cell8719_ok⟩, ⟨cell8720, cell8720_ok⟩, ⟨cell8721, cell8721_ok⟩, ⟨cell8722, cell8722_ok⟩, ⟨cell8723, cell8723_ok⟩],
  #[⟨cell8724, cell8724_ok⟩, ⟨cell8725, cell8725_ok⟩, ⟨cell8726, cell8726_ok⟩, ⟨cell8727, cell8727_ok⟩, ⟨cell8728, cell8728_ok⟩, ⟨cell8729, cell8729_ok⟩, ⟨cell8730, cell8730_ok⟩, ⟨cell8731, cell8731_ok⟩, ⟨cell8732, cell8732_ok⟩, ⟨cell8733, cell8733_ok⟩, ⟨cell8734, cell8734_ok⟩, ⟨cell8735, cell8735_ok⟩],
  #[⟨cell8736, cell8736_ok⟩, ⟨cell8737, cell8737_ok⟩, ⟨cell8738, cell8738_ok⟩, ⟨cell8739, cell8739_ok⟩, ⟨cell8740, cell8740_ok⟩, ⟨cell8741, cell8741_ok⟩, ⟨cell8742, cell8742_ok⟩, ⟨cell8743, cell8743_ok⟩, ⟨cell8744, cell8744_ok⟩, ⟨cell8745, cell8745_ok⟩, ⟨cell8746, cell8746_ok⟩, ⟨cell8747, cell8747_ok⟩],
  #[⟨cell8748, cell8748_ok⟩, ⟨cell8749, cell8749_ok⟩, ⟨cell8750, cell8750_ok⟩, ⟨cell8751, cell8751_ok⟩, ⟨cell8752, cell8752_ok⟩, ⟨cell8753, cell8753_ok⟩, ⟨cell8754, cell8754_ok⟩, ⟨cell8755, cell8755_ok⟩, ⟨cell8756, cell8756_ok⟩, ⟨cell8757, cell8757_ok⟩, ⟨cell8758, cell8758_ok⟩, ⟨cell8759, cell8759_ok⟩],
  #[⟨cell8760, cell8760_ok⟩, ⟨cell8761, cell8761_ok⟩, ⟨cell8762, cell8762_ok⟩, ⟨cell8763, cell8763_ok⟩, ⟨cell8764, cell8764_ok⟩, ⟨cell8765, cell8765_ok⟩, ⟨cell8766, cell8766_ok⟩, ⟨cell8767, cell8767_ok⟩, ⟨cell8768, cell8768_ok⟩, ⟨cell8769, cell8769_ok⟩, ⟨cell8770, cell8770_ok⟩, ⟨cell8771, cell8771_ok⟩],
  #[⟨cell8772, cell8772_ok⟩, ⟨cell8773, cell8773_ok⟩, ⟨cell8774, cell8774_ok⟩, ⟨cell8775, cell8775_ok⟩, ⟨cell8776, cell8776_ok⟩, ⟨cell8777, cell8777_ok⟩, ⟨cell8778, cell8778_ok⟩, ⟨cell8779, cell8779_ok⟩, ⟨cell8780, cell8780_ok⟩, ⟨cell8781, cell8781_ok⟩, ⟨cell8782, cell8782_ok⟩, ⟨cell8783, cell8783_ok⟩],
  #[⟨cell8784, cell8784_ok⟩, ⟨cell8785, cell8785_ok⟩, ⟨cell8786, cell8786_ok⟩, ⟨cell8787, cell8787_ok⟩, ⟨cell8788, cell8788_ok⟩, ⟨cell8789, cell8789_ok⟩, ⟨cell8790, cell8790_ok⟩, ⟨cell8791, cell8791_ok⟩, ⟨cell8792, cell8792_ok⟩, ⟨cell8793, cell8793_ok⟩, ⟨cell8794, cell8794_ok⟩, ⟨cell8795, cell8795_ok⟩],
  #[⟨cell8796, cell8796_ok⟩, ⟨cell8797, cell8797_ok⟩, ⟨cell8798, cell8798_ok⟩, ⟨cell8799, cell8799_ok⟩, ⟨cell8800, cell8800_ok⟩, ⟨cell8801, cell8801_ok⟩, ⟨cell8802, cell8802_ok⟩, ⟨cell8803, cell8803_ok⟩, ⟨cell8804, cell8804_ok⟩, ⟨cell8805, cell8805_ok⟩, ⟨cell8806, cell8806_ok⟩, ⟨cell8807, cell8807_ok⟩],
  #[⟨cell8808, cell8808_ok⟩, ⟨cell8809, cell8809_ok⟩, ⟨cell8810, cell8810_ok⟩, ⟨cell8811, cell8811_ok⟩, ⟨cell8812, cell8812_ok⟩, ⟨cell8813, cell8813_ok⟩, ⟨cell8814, cell8814_ok⟩, ⟨cell8815, cell8815_ok⟩, ⟨cell8816, cell8816_ok⟩, ⟨cell8817, cell8817_ok⟩, ⟨cell8818, cell8818_ok⟩, ⟨cell8819, cell8819_ok⟩],
  #[⟨cell8820, cell8820_ok⟩, ⟨cell8821, cell8821_ok⟩, ⟨cell8822, cell8822_ok⟩, ⟨cell8823, cell8823_ok⟩, ⟨cell8824, cell8824_ok⟩, ⟨cell8825, cell8825_ok⟩, ⟨cell8826, cell8826_ok⟩, ⟨cell8827, cell8827_ok⟩, ⟨cell8828, cell8828_ok⟩, ⟨cell8829, cell8829_ok⟩, ⟨cell8830, cell8830_ok⟩, ⟨cell8831, cell8831_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-8448
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell8448, cell8448_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok8448 : checkRange 8448 agrees 32 = true := by decide +kernel

private theorem ok8480 : checkRange 8480 agrees 32 = true := by decide +kernel

private theorem ok8512 : checkRange 8512 agrees 32 = true := by decide +kernel

private theorem ok8544 : checkRange 8544 agrees 32 = true := by decide +kernel

private theorem ok8576 : checkRange 8576 agrees 32 = true := by decide +kernel

private theorem ok8608 : checkRange 8608 agrees 32 = true := by decide +kernel

private theorem ok8640 : checkRange 8640 agrees 32 = true := by decide +kernel

private theorem ok8672 : checkRange 8672 agrees 32 = true := by decide +kernel

private theorem ok8704 : checkRange 8704 agrees 32 = true := by decide +kernel

private theorem ok8736 : checkRange 8736 agrees 32 = true := by decide +kernel

private theorem ok8768 : checkRange 8768 agrees 32 = true := by decide +kernel

private theorem ok8800 : checkRange 8800 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 8448 agrees 384 = true :=
  (checked_append 8448 agrees 192 192
    (checked_append 8448 agrees 96 96
    (checked_append 8448 agrees 32 64
    ok8448 (checked_append 8480 agrees 32 32
    ok8480 ok8512)) (checked_append 8544 agrees 32 64
    ok8544 (checked_append 8576 agrees 32 32
    ok8576 ok8608))) (checked_append 8640 agrees 96 96
    (checked_append 8640 agrees 32 64
    ok8640 (checked_append 8672 agrees 32 32
    ok8672 ok8704)) (checked_append 8736 agrees 32 64
    ok8736 (checked_append 8768 agrees 32 32
    ok8768 ok8800))))

theorem supply (j : Nat) (hlo : 8448 ≤ j) (hhi : j < 8832) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 8448 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From8448
end QatlibOpenQuestions.MUB6.TaoRefined
