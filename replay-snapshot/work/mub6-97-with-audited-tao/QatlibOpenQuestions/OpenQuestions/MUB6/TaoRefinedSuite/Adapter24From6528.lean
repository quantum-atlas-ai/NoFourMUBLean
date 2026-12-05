module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From6528
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [6528,6912)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From6528

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_6528_6912

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell6528, cell6528_ok⟩, ⟨cell6529, cell6529_ok⟩, ⟨cell6530, cell6530_ok⟩, ⟨cell6531, cell6531_ok⟩, ⟨cell6532, cell6532_ok⟩, ⟨cell6533, cell6533_ok⟩, ⟨cell6534, cell6534_ok⟩, ⟨cell6535, cell6535_ok⟩, ⟨cell6536, cell6536_ok⟩, ⟨cell6537, cell6537_ok⟩, ⟨cell6538, cell6538_ok⟩, ⟨cell6539, cell6539_ok⟩],
  #[⟨cell6540, cell6540_ok⟩, ⟨cell6541, cell6541_ok⟩, ⟨cell6542, cell6542_ok⟩, ⟨cell6543, cell6543_ok⟩, ⟨cell6544, cell6544_ok⟩, ⟨cell6545, cell6545_ok⟩, ⟨cell6546, cell6546_ok⟩, ⟨cell6547, cell6547_ok⟩, ⟨cell6548, cell6548_ok⟩, ⟨cell6549, cell6549_ok⟩, ⟨cell6550, cell6550_ok⟩, ⟨cell6551, cell6551_ok⟩],
  #[⟨cell6552, cell6552_ok⟩, ⟨cell6553, cell6553_ok⟩, ⟨cell6554, cell6554_ok⟩, ⟨cell6555, cell6555_ok⟩, ⟨cell6556, cell6556_ok⟩, ⟨cell6557, cell6557_ok⟩, ⟨cell6558, cell6558_ok⟩, ⟨cell6559, cell6559_ok⟩, ⟨cell6560, cell6560_ok⟩, ⟨cell6561, cell6561_ok⟩, ⟨cell6562, cell6562_ok⟩, ⟨cell6563, cell6563_ok⟩],
  #[⟨cell6564, cell6564_ok⟩, ⟨cell6565, cell6565_ok⟩, ⟨cell6566, cell6566_ok⟩, ⟨cell6567, cell6567_ok⟩, ⟨cell6568, cell6568_ok⟩, ⟨cell6569, cell6569_ok⟩, ⟨cell6570, cell6570_ok⟩, ⟨cell6571, cell6571_ok⟩, ⟨cell6572, cell6572_ok⟩, ⟨cell6573, cell6573_ok⟩, ⟨cell6574, cell6574_ok⟩, ⟨cell6575, cell6575_ok⟩],
  #[⟨cell6576, cell6576_ok⟩, ⟨cell6577, cell6577_ok⟩, ⟨cell6578, cell6578_ok⟩, ⟨cell6579, cell6579_ok⟩, ⟨cell6580, cell6580_ok⟩, ⟨cell6581, cell6581_ok⟩, ⟨cell6582, cell6582_ok⟩, ⟨cell6583, cell6583_ok⟩, ⟨cell6584, cell6584_ok⟩, ⟨cell6585, cell6585_ok⟩, ⟨cell6586, cell6586_ok⟩, ⟨cell6587, cell6587_ok⟩],
  #[⟨cell6588, cell6588_ok⟩, ⟨cell6589, cell6589_ok⟩, ⟨cell6590, cell6590_ok⟩, ⟨cell6591, cell6591_ok⟩, ⟨cell6592, cell6592_ok⟩, ⟨cell6593, cell6593_ok⟩, ⟨cell6594, cell6594_ok⟩, ⟨cell6595, cell6595_ok⟩, ⟨cell6596, cell6596_ok⟩, ⟨cell6597, cell6597_ok⟩, ⟨cell6598, cell6598_ok⟩, ⟨cell6599, cell6599_ok⟩],
  #[⟨cell6600, cell6600_ok⟩, ⟨cell6601, cell6601_ok⟩, ⟨cell6602, cell6602_ok⟩, ⟨cell6603, cell6603_ok⟩, ⟨cell6604, cell6604_ok⟩, ⟨cell6605, cell6605_ok⟩, ⟨cell6606, cell6606_ok⟩, ⟨cell6607, cell6607_ok⟩, ⟨cell6608, cell6608_ok⟩, ⟨cell6609, cell6609_ok⟩, ⟨cell6610, cell6610_ok⟩, ⟨cell6611, cell6611_ok⟩],
  #[⟨cell6612, cell6612_ok⟩, ⟨cell6613, cell6613_ok⟩, ⟨cell6614, cell6614_ok⟩, ⟨cell6615, cell6615_ok⟩, ⟨cell6616, cell6616_ok⟩, ⟨cell6617, cell6617_ok⟩, ⟨cell6618, cell6618_ok⟩, ⟨cell6619, cell6619_ok⟩, ⟨cell6620, cell6620_ok⟩, ⟨cell6621, cell6621_ok⟩, ⟨cell6622, cell6622_ok⟩, ⟨cell6623, cell6623_ok⟩],
  #[⟨cell6624, cell6624_ok⟩, ⟨cell6625, cell6625_ok⟩, ⟨cell6626, cell6626_ok⟩, ⟨cell6627, cell6627_ok⟩, ⟨cell6628, cell6628_ok⟩, ⟨cell6629, cell6629_ok⟩, ⟨cell6630, cell6630_ok⟩, ⟨cell6631, cell6631_ok⟩, ⟨cell6632, cell6632_ok⟩, ⟨cell6633, cell6633_ok⟩, ⟨cell6634, cell6634_ok⟩, ⟨cell6635, cell6635_ok⟩],
  #[⟨cell6636, cell6636_ok⟩, ⟨cell6637, cell6637_ok⟩, ⟨cell6638, cell6638_ok⟩, ⟨cell6639, cell6639_ok⟩, ⟨cell6640, cell6640_ok⟩, ⟨cell6641, cell6641_ok⟩, ⟨cell6642, cell6642_ok⟩, ⟨cell6643, cell6643_ok⟩, ⟨cell6644, cell6644_ok⟩, ⟨cell6645, cell6645_ok⟩, ⟨cell6646, cell6646_ok⟩, ⟨cell6647, cell6647_ok⟩],
  #[⟨cell6648, cell6648_ok⟩, ⟨cell6649, cell6649_ok⟩, ⟨cell6650, cell6650_ok⟩, ⟨cell6651, cell6651_ok⟩, ⟨cell6652, cell6652_ok⟩, ⟨cell6653, cell6653_ok⟩, ⟨cell6654, cell6654_ok⟩, ⟨cell6655, cell6655_ok⟩, ⟨cell6656, cell6656_ok⟩, ⟨cell6657, cell6657_ok⟩, ⟨cell6658, cell6658_ok⟩, ⟨cell6659, cell6659_ok⟩],
  #[⟨cell6660, cell6660_ok⟩, ⟨cell6661, cell6661_ok⟩, ⟨cell6662, cell6662_ok⟩, ⟨cell6663, cell6663_ok⟩, ⟨cell6664, cell6664_ok⟩, ⟨cell6665, cell6665_ok⟩, ⟨cell6666, cell6666_ok⟩, ⟨cell6667, cell6667_ok⟩, ⟨cell6668, cell6668_ok⟩, ⟨cell6669, cell6669_ok⟩, ⟨cell6670, cell6670_ok⟩, ⟨cell6671, cell6671_ok⟩],
  #[⟨cell6672, cell6672_ok⟩, ⟨cell6673, cell6673_ok⟩, ⟨cell6674, cell6674_ok⟩, ⟨cell6675, cell6675_ok⟩, ⟨cell6676, cell6676_ok⟩, ⟨cell6677, cell6677_ok⟩, ⟨cell6678, cell6678_ok⟩, ⟨cell6679, cell6679_ok⟩, ⟨cell6680, cell6680_ok⟩, ⟨cell6681, cell6681_ok⟩, ⟨cell6682, cell6682_ok⟩, ⟨cell6683, cell6683_ok⟩],
  #[⟨cell6684, cell6684_ok⟩, ⟨cell6685, cell6685_ok⟩, ⟨cell6686, cell6686_ok⟩, ⟨cell6687, cell6687_ok⟩, ⟨cell6688, cell6688_ok⟩, ⟨cell6689, cell6689_ok⟩, ⟨cell6690, cell6690_ok⟩, ⟨cell6691, cell6691_ok⟩, ⟨cell6692, cell6692_ok⟩, ⟨cell6693, cell6693_ok⟩, ⟨cell6694, cell6694_ok⟩, ⟨cell6695, cell6695_ok⟩],
  #[⟨cell6696, cell6696_ok⟩, ⟨cell6697, cell6697_ok⟩, ⟨cell6698, cell6698_ok⟩, ⟨cell6699, cell6699_ok⟩, ⟨cell6700, cell6700_ok⟩, ⟨cell6701, cell6701_ok⟩, ⟨cell6702, cell6702_ok⟩, ⟨cell6703, cell6703_ok⟩, ⟨cell6704, cell6704_ok⟩, ⟨cell6705, cell6705_ok⟩, ⟨cell6706, cell6706_ok⟩, ⟨cell6707, cell6707_ok⟩],
  #[⟨cell6708, cell6708_ok⟩, ⟨cell6709, cell6709_ok⟩, ⟨cell6710, cell6710_ok⟩, ⟨cell6711, cell6711_ok⟩, ⟨cell6712, cell6712_ok⟩, ⟨cell6713, cell6713_ok⟩, ⟨cell6714, cell6714_ok⟩, ⟨cell6715, cell6715_ok⟩, ⟨cell6716, cell6716_ok⟩, ⟨cell6717, cell6717_ok⟩, ⟨cell6718, cell6718_ok⟩, ⟨cell6719, cell6719_ok⟩],
  #[⟨cell6720, cell6720_ok⟩, ⟨cell6721, cell6721_ok⟩, ⟨cell6722, cell6722_ok⟩, ⟨cell6723, cell6723_ok⟩, ⟨cell6724, cell6724_ok⟩, ⟨cell6725, cell6725_ok⟩, ⟨cell6726, cell6726_ok⟩, ⟨cell6727, cell6727_ok⟩, ⟨cell6728, cell6728_ok⟩, ⟨cell6729, cell6729_ok⟩, ⟨cell6730, cell6730_ok⟩, ⟨cell6731, cell6731_ok⟩],
  #[⟨cell6732, cell6732_ok⟩, ⟨cell6733, cell6733_ok⟩, ⟨cell6734, cell6734_ok⟩, ⟨cell6735, cell6735_ok⟩, ⟨cell6736, cell6736_ok⟩, ⟨cell6737, cell6737_ok⟩, ⟨cell6738, cell6738_ok⟩, ⟨cell6739, cell6739_ok⟩, ⟨cell6740, cell6740_ok⟩, ⟨cell6741, cell6741_ok⟩, ⟨cell6742, cell6742_ok⟩, ⟨cell6743, cell6743_ok⟩],
  #[⟨cell6744, cell6744_ok⟩, ⟨cell6745, cell6745_ok⟩, ⟨cell6746, cell6746_ok⟩, ⟨cell6747, cell6747_ok⟩, ⟨cell6748, cell6748_ok⟩, ⟨cell6749, cell6749_ok⟩, ⟨cell6750, cell6750_ok⟩, ⟨cell6751, cell6751_ok⟩, ⟨cell6752, cell6752_ok⟩, ⟨cell6753, cell6753_ok⟩, ⟨cell6754, cell6754_ok⟩, ⟨cell6755, cell6755_ok⟩],
  #[⟨cell6756, cell6756_ok⟩, ⟨cell6757, cell6757_ok⟩, ⟨cell6758, cell6758_ok⟩, ⟨cell6759, cell6759_ok⟩, ⟨cell6760, cell6760_ok⟩, ⟨cell6761, cell6761_ok⟩, ⟨cell6762, cell6762_ok⟩, ⟨cell6763, cell6763_ok⟩, ⟨cell6764, cell6764_ok⟩, ⟨cell6765, cell6765_ok⟩, ⟨cell6766, cell6766_ok⟩, ⟨cell6767, cell6767_ok⟩],
  #[⟨cell6768, cell6768_ok⟩, ⟨cell6769, cell6769_ok⟩, ⟨cell6770, cell6770_ok⟩, ⟨cell6771, cell6771_ok⟩, ⟨cell6772, cell6772_ok⟩, ⟨cell6773, cell6773_ok⟩, ⟨cell6774, cell6774_ok⟩, ⟨cell6775, cell6775_ok⟩, ⟨cell6776, cell6776_ok⟩, ⟨cell6777, cell6777_ok⟩, ⟨cell6778, cell6778_ok⟩, ⟨cell6779, cell6779_ok⟩],
  #[⟨cell6780, cell6780_ok⟩, ⟨cell6781, cell6781_ok⟩, ⟨cell6782, cell6782_ok⟩, ⟨cell6783, cell6783_ok⟩, ⟨cell6784, cell6784_ok⟩, ⟨cell6785, cell6785_ok⟩, ⟨cell6786, cell6786_ok⟩, ⟨cell6787, cell6787_ok⟩, ⟨cell6788, cell6788_ok⟩, ⟨cell6789, cell6789_ok⟩, ⟨cell6790, cell6790_ok⟩, ⟨cell6791, cell6791_ok⟩],
  #[⟨cell6792, cell6792_ok⟩, ⟨cell6793, cell6793_ok⟩, ⟨cell6794, cell6794_ok⟩, ⟨cell6795, cell6795_ok⟩, ⟨cell6796, cell6796_ok⟩, ⟨cell6797, cell6797_ok⟩, ⟨cell6798, cell6798_ok⟩, ⟨cell6799, cell6799_ok⟩, ⟨cell6800, cell6800_ok⟩, ⟨cell6801, cell6801_ok⟩, ⟨cell6802, cell6802_ok⟩, ⟨cell6803, cell6803_ok⟩],
  #[⟨cell6804, cell6804_ok⟩, ⟨cell6805, cell6805_ok⟩, ⟨cell6806, cell6806_ok⟩, ⟨cell6807, cell6807_ok⟩, ⟨cell6808, cell6808_ok⟩, ⟨cell6809, cell6809_ok⟩, ⟨cell6810, cell6810_ok⟩, ⟨cell6811, cell6811_ok⟩, ⟨cell6812, cell6812_ok⟩, ⟨cell6813, cell6813_ok⟩, ⟨cell6814, cell6814_ok⟩, ⟨cell6815, cell6815_ok⟩],
  #[⟨cell6816, cell6816_ok⟩, ⟨cell6817, cell6817_ok⟩, ⟨cell6818, cell6818_ok⟩, ⟨cell6819, cell6819_ok⟩, ⟨cell6820, cell6820_ok⟩, ⟨cell6821, cell6821_ok⟩, ⟨cell6822, cell6822_ok⟩, ⟨cell6823, cell6823_ok⟩, ⟨cell6824, cell6824_ok⟩, ⟨cell6825, cell6825_ok⟩, ⟨cell6826, cell6826_ok⟩, ⟨cell6827, cell6827_ok⟩],
  #[⟨cell6828, cell6828_ok⟩, ⟨cell6829, cell6829_ok⟩, ⟨cell6830, cell6830_ok⟩, ⟨cell6831, cell6831_ok⟩, ⟨cell6832, cell6832_ok⟩, ⟨cell6833, cell6833_ok⟩, ⟨cell6834, cell6834_ok⟩, ⟨cell6835, cell6835_ok⟩, ⟨cell6836, cell6836_ok⟩, ⟨cell6837, cell6837_ok⟩, ⟨cell6838, cell6838_ok⟩, ⟨cell6839, cell6839_ok⟩],
  #[⟨cell6840, cell6840_ok⟩, ⟨cell6841, cell6841_ok⟩, ⟨cell6842, cell6842_ok⟩, ⟨cell6843, cell6843_ok⟩, ⟨cell6844, cell6844_ok⟩, ⟨cell6845, cell6845_ok⟩, ⟨cell6846, cell6846_ok⟩, ⟨cell6847, cell6847_ok⟩, ⟨cell6848, cell6848_ok⟩, ⟨cell6849, cell6849_ok⟩, ⟨cell6850, cell6850_ok⟩, ⟨cell6851, cell6851_ok⟩],
  #[⟨cell6852, cell6852_ok⟩, ⟨cell6853, cell6853_ok⟩, ⟨cell6854, cell6854_ok⟩, ⟨cell6855, cell6855_ok⟩, ⟨cell6856, cell6856_ok⟩, ⟨cell6857, cell6857_ok⟩, ⟨cell6858, cell6858_ok⟩, ⟨cell6859, cell6859_ok⟩, ⟨cell6860, cell6860_ok⟩, ⟨cell6861, cell6861_ok⟩, ⟨cell6862, cell6862_ok⟩, ⟨cell6863, cell6863_ok⟩],
  #[⟨cell6864, cell6864_ok⟩, ⟨cell6865, cell6865_ok⟩, ⟨cell6866, cell6866_ok⟩, ⟨cell6867, cell6867_ok⟩, ⟨cell6868, cell6868_ok⟩, ⟨cell6869, cell6869_ok⟩, ⟨cell6870, cell6870_ok⟩, ⟨cell6871, cell6871_ok⟩, ⟨cell6872, cell6872_ok⟩, ⟨cell6873, cell6873_ok⟩, ⟨cell6874, cell6874_ok⟩, ⟨cell6875, cell6875_ok⟩],
  #[⟨cell6876, cell6876_ok⟩, ⟨cell6877, cell6877_ok⟩, ⟨cell6878, cell6878_ok⟩, ⟨cell6879, cell6879_ok⟩, ⟨cell6880, cell6880_ok⟩, ⟨cell6881, cell6881_ok⟩, ⟨cell6882, cell6882_ok⟩, ⟨cell6883, cell6883_ok⟩, ⟨cell6884, cell6884_ok⟩, ⟨cell6885, cell6885_ok⟩, ⟨cell6886, cell6886_ok⟩, ⟨cell6887, cell6887_ok⟩],
  #[⟨cell6888, cell6888_ok⟩, ⟨cell6889, cell6889_ok⟩, ⟨cell6890, cell6890_ok⟩, ⟨cell6891, cell6891_ok⟩, ⟨cell6892, cell6892_ok⟩, ⟨cell6893, cell6893_ok⟩, ⟨cell6894, cell6894_ok⟩, ⟨cell6895, cell6895_ok⟩, ⟨cell6896, cell6896_ok⟩, ⟨cell6897, cell6897_ok⟩, ⟨cell6898, cell6898_ok⟩, ⟨cell6899, cell6899_ok⟩],
  #[⟨cell6900, cell6900_ok⟩, ⟨cell6901, cell6901_ok⟩, ⟨cell6902, cell6902_ok⟩, ⟨cell6903, cell6903_ok⟩, ⟨cell6904, cell6904_ok⟩, ⟨cell6905, cell6905_ok⟩, ⟨cell6906, cell6906_ok⟩, ⟨cell6907, cell6907_ok⟩, ⟨cell6908, cell6908_ok⟩, ⟨cell6909, cell6909_ok⟩, ⟨cell6910, cell6910_ok⟩, ⟨cell6911, cell6911_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-6528
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell6528, cell6528_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok6528 : checkRange 6528 agrees 32 = true := by decide +kernel

private theorem ok6560 : checkRange 6560 agrees 32 = true := by decide +kernel

private theorem ok6592 : checkRange 6592 agrees 32 = true := by decide +kernel

private theorem ok6624 : checkRange 6624 agrees 32 = true := by decide +kernel

private theorem ok6656 : checkRange 6656 agrees 32 = true := by decide +kernel

private theorem ok6688 : checkRange 6688 agrees 32 = true := by decide +kernel

private theorem ok6720 : checkRange 6720 agrees 32 = true := by decide +kernel

private theorem ok6752 : checkRange 6752 agrees 32 = true := by decide +kernel

private theorem ok6784 : checkRange 6784 agrees 32 = true := by decide +kernel

private theorem ok6816 : checkRange 6816 agrees 32 = true := by decide +kernel

private theorem ok6848 : checkRange 6848 agrees 32 = true := by decide +kernel

private theorem ok6880 : checkRange 6880 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 6528 agrees 384 = true :=
  (checked_append 6528 agrees 192 192
    (checked_append 6528 agrees 96 96
    (checked_append 6528 agrees 32 64
    ok6528 (checked_append 6560 agrees 32 32
    ok6560 ok6592)) (checked_append 6624 agrees 32 64
    ok6624 (checked_append 6656 agrees 32 32
    ok6656 ok6688))) (checked_append 6720 agrees 96 96
    (checked_append 6720 agrees 32 64
    ok6720 (checked_append 6752 agrees 32 32
    ok6752 ok6784)) (checked_append 6816 agrees 32 64
    ok6816 (checked_append 6848 agrees 32 32
    ok6848 ok6880))))

theorem supply (j : Nat) (hlo : 6528 ≤ j) (hhi : j < 6912) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 6528 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From6528
end QatlibOpenQuestions.MUB6.TaoRefined
