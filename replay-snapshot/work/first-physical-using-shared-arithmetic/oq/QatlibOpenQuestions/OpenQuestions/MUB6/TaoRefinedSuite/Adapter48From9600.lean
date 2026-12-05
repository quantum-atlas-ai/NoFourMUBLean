module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From9600
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [9600,9984)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From9600

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_9600_9984

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell9600, cell9600_ok⟩, ⟨cell9601, cell9601_ok⟩, ⟨cell9602, cell9602_ok⟩, ⟨cell9603, cell9603_ok⟩, ⟨cell9604, cell9604_ok⟩, ⟨cell9605, cell9605_ok⟩, ⟨cell9606, cell9606_ok⟩, ⟨cell9607, cell9607_ok⟩, ⟨cell9608, cell9608_ok⟩, ⟨cell9609, cell9609_ok⟩, ⟨cell9610, cell9610_ok⟩, ⟨cell9611, cell9611_ok⟩],
  #[⟨cell9612, cell9612_ok⟩, ⟨cell9613, cell9613_ok⟩, ⟨cell9614, cell9614_ok⟩, ⟨cell9615, cell9615_ok⟩, ⟨cell9616, cell9616_ok⟩, ⟨cell9617, cell9617_ok⟩, ⟨cell9618, cell9618_ok⟩, ⟨cell9619, cell9619_ok⟩, ⟨cell9620, cell9620_ok⟩, ⟨cell9621, cell9621_ok⟩, ⟨cell9622, cell9622_ok⟩, ⟨cell9623, cell9623_ok⟩],
  #[⟨cell9624, cell9624_ok⟩, ⟨cell9625, cell9625_ok⟩, ⟨cell9626, cell9626_ok⟩, ⟨cell9627, cell9627_ok⟩, ⟨cell9628, cell9628_ok⟩, ⟨cell9629, cell9629_ok⟩, ⟨cell9630, cell9630_ok⟩, ⟨cell9631, cell9631_ok⟩, ⟨cell9632, cell9632_ok⟩, ⟨cell9633, cell9633_ok⟩, ⟨cell9634, cell9634_ok⟩, ⟨cell9635, cell9635_ok⟩],
  #[⟨cell9636, cell9636_ok⟩, ⟨cell9637, cell9637_ok⟩, ⟨cell9638, cell9638_ok⟩, ⟨cell9639, cell9639_ok⟩, ⟨cell9640, cell9640_ok⟩, ⟨cell9641, cell9641_ok⟩, ⟨cell9642, cell9642_ok⟩, ⟨cell9643, cell9643_ok⟩, ⟨cell9644, cell9644_ok⟩, ⟨cell9645, cell9645_ok⟩, ⟨cell9646, cell9646_ok⟩, ⟨cell9647, cell9647_ok⟩],
  #[⟨cell9648, cell9648_ok⟩, ⟨cell9649, cell9649_ok⟩, ⟨cell9650, cell9650_ok⟩, ⟨cell9651, cell9651_ok⟩, ⟨cell9652, cell9652_ok⟩, ⟨cell9653, cell9653_ok⟩, ⟨cell9654, cell9654_ok⟩, ⟨cell9655, cell9655_ok⟩, ⟨cell9656, cell9656_ok⟩, ⟨cell9657, cell9657_ok⟩, ⟨cell9658, cell9658_ok⟩, ⟨cell9659, cell9659_ok⟩],
  #[⟨cell9660, cell9660_ok⟩, ⟨cell9661, cell9661_ok⟩, ⟨cell9662, cell9662_ok⟩, ⟨cell9663, cell9663_ok⟩, ⟨cell9664, cell9664_ok⟩, ⟨cell9665, cell9665_ok⟩, ⟨cell9666, cell9666_ok⟩, ⟨cell9667, cell9667_ok⟩, ⟨cell9668, cell9668_ok⟩, ⟨cell9669, cell9669_ok⟩, ⟨cell9670, cell9670_ok⟩, ⟨cell9671, cell9671_ok⟩],
  #[⟨cell9672, cell9672_ok⟩, ⟨cell9673, cell9673_ok⟩, ⟨cell9674, cell9674_ok⟩, ⟨cell9675, cell9675_ok⟩, ⟨cell9676, cell9676_ok⟩, ⟨cell9677, cell9677_ok⟩, ⟨cell9678, cell9678_ok⟩, ⟨cell9679, cell9679_ok⟩, ⟨cell9680, cell9680_ok⟩, ⟨cell9681, cell9681_ok⟩, ⟨cell9682, cell9682_ok⟩, ⟨cell9683, cell9683_ok⟩],
  #[⟨cell9684, cell9684_ok⟩, ⟨cell9685, cell9685_ok⟩, ⟨cell9686, cell9686_ok⟩, ⟨cell9687, cell9687_ok⟩, ⟨cell9688, cell9688_ok⟩, ⟨cell9689, cell9689_ok⟩, ⟨cell9690, cell9690_ok⟩, ⟨cell9691, cell9691_ok⟩, ⟨cell9692, cell9692_ok⟩, ⟨cell9693, cell9693_ok⟩, ⟨cell9694, cell9694_ok⟩, ⟨cell9695, cell9695_ok⟩],
  #[⟨cell9696, cell9696_ok⟩, ⟨cell9697, cell9697_ok⟩, ⟨cell9698, cell9698_ok⟩, ⟨cell9699, cell9699_ok⟩, ⟨cell9700, cell9700_ok⟩, ⟨cell9701, cell9701_ok⟩, ⟨cell9702, cell9702_ok⟩, ⟨cell9703, cell9703_ok⟩, ⟨cell9704, cell9704_ok⟩, ⟨cell9705, cell9705_ok⟩, ⟨cell9706, cell9706_ok⟩, ⟨cell9707, cell9707_ok⟩],
  #[⟨cell9708, cell9708_ok⟩, ⟨cell9709, cell9709_ok⟩, ⟨cell9710, cell9710_ok⟩, ⟨cell9711, cell9711_ok⟩, ⟨cell9712, cell9712_ok⟩, ⟨cell9713, cell9713_ok⟩, ⟨cell9714, cell9714_ok⟩, ⟨cell9715, cell9715_ok⟩, ⟨cell9716, cell9716_ok⟩, ⟨cell9717, cell9717_ok⟩, ⟨cell9718, cell9718_ok⟩, ⟨cell9719, cell9719_ok⟩],
  #[⟨cell9720, cell9720_ok⟩, ⟨cell9721, cell9721_ok⟩, ⟨cell9722, cell9722_ok⟩, ⟨cell9723, cell9723_ok⟩, ⟨cell9724, cell9724_ok⟩, ⟨cell9725, cell9725_ok⟩, ⟨cell9726, cell9726_ok⟩, ⟨cell9727, cell9727_ok⟩, ⟨cell9728, cell9728_ok⟩, ⟨cell9729, cell9729_ok⟩, ⟨cell9730, cell9730_ok⟩, ⟨cell9731, cell9731_ok⟩],
  #[⟨cell9732, cell9732_ok⟩, ⟨cell9733, cell9733_ok⟩, ⟨cell9734, cell9734_ok⟩, ⟨cell9735, cell9735_ok⟩, ⟨cell9736, cell9736_ok⟩, ⟨cell9737, cell9737_ok⟩, ⟨cell9738, cell9738_ok⟩, ⟨cell9739, cell9739_ok⟩, ⟨cell9740, cell9740_ok⟩, ⟨cell9741, cell9741_ok⟩, ⟨cell9742, cell9742_ok⟩, ⟨cell9743, cell9743_ok⟩],
  #[⟨cell9744, cell9744_ok⟩, ⟨cell9745, cell9745_ok⟩, ⟨cell9746, cell9746_ok⟩, ⟨cell9747, cell9747_ok⟩, ⟨cell9748, cell9748_ok⟩, ⟨cell9749, cell9749_ok⟩, ⟨cell9750, cell9750_ok⟩, ⟨cell9751, cell9751_ok⟩, ⟨cell9752, cell9752_ok⟩, ⟨cell9753, cell9753_ok⟩, ⟨cell9754, cell9754_ok⟩, ⟨cell9755, cell9755_ok⟩],
  #[⟨cell9756, cell9756_ok⟩, ⟨cell9757, cell9757_ok⟩, ⟨cell9758, cell9758_ok⟩, ⟨cell9759, cell9759_ok⟩, ⟨cell9760, cell9760_ok⟩, ⟨cell9761, cell9761_ok⟩, ⟨cell9762, cell9762_ok⟩, ⟨cell9763, cell9763_ok⟩, ⟨cell9764, cell9764_ok⟩, ⟨cell9765, cell9765_ok⟩, ⟨cell9766, cell9766_ok⟩, ⟨cell9767, cell9767_ok⟩],
  #[⟨cell9768, cell9768_ok⟩, ⟨cell9769, cell9769_ok⟩, ⟨cell9770, cell9770_ok⟩, ⟨cell9771, cell9771_ok⟩, ⟨cell9772, cell9772_ok⟩, ⟨cell9773, cell9773_ok⟩, ⟨cell9774, cell9774_ok⟩, ⟨cell9775, cell9775_ok⟩, ⟨cell9776, cell9776_ok⟩, ⟨cell9777, cell9777_ok⟩, ⟨cell9778, cell9778_ok⟩, ⟨cell9779, cell9779_ok⟩],
  #[⟨cell9780, cell9780_ok⟩, ⟨cell9781, cell9781_ok⟩, ⟨cell9782, cell9782_ok⟩, ⟨cell9783, cell9783_ok⟩, ⟨cell9784, cell9784_ok⟩, ⟨cell9785, cell9785_ok⟩, ⟨cell9786, cell9786_ok⟩, ⟨cell9787, cell9787_ok⟩, ⟨cell9788, cell9788_ok⟩, ⟨cell9789, cell9789_ok⟩, ⟨cell9790, cell9790_ok⟩, ⟨cell9791, cell9791_ok⟩],
  #[⟨cell9792, cell9792_ok⟩, ⟨cell9793, cell9793_ok⟩, ⟨cell9794, cell9794_ok⟩, ⟨cell9795, cell9795_ok⟩, ⟨cell9796, cell9796_ok⟩, ⟨cell9797, cell9797_ok⟩, ⟨cell9798, cell9798_ok⟩, ⟨cell9799, cell9799_ok⟩, ⟨cell9800, cell9800_ok⟩, ⟨cell9801, cell9801_ok⟩, ⟨cell9802, cell9802_ok⟩, ⟨cell9803, cell9803_ok⟩],
  #[⟨cell9804, cell9804_ok⟩, ⟨cell9805, cell9805_ok⟩, ⟨cell9806, cell9806_ok⟩, ⟨cell9807, cell9807_ok⟩, ⟨cell9808, cell9808_ok⟩, ⟨cell9809, cell9809_ok⟩, ⟨cell9810, cell9810_ok⟩, ⟨cell9811, cell9811_ok⟩, ⟨cell9812, cell9812_ok⟩, ⟨cell9813, cell9813_ok⟩, ⟨cell9814, cell9814_ok⟩, ⟨cell9815, cell9815_ok⟩],
  #[⟨cell9816, cell9816_ok⟩, ⟨cell9817, cell9817_ok⟩, ⟨cell9818, cell9818_ok⟩, ⟨cell9819, cell9819_ok⟩, ⟨cell9820, cell9820_ok⟩, ⟨cell9821, cell9821_ok⟩, ⟨cell9822, cell9822_ok⟩, ⟨cell9823, cell9823_ok⟩, ⟨cell9824, cell9824_ok⟩, ⟨cell9825, cell9825_ok⟩, ⟨cell9826, cell9826_ok⟩, ⟨cell9827, cell9827_ok⟩],
  #[⟨cell9828, cell9828_ok⟩, ⟨cell9829, cell9829_ok⟩, ⟨cell9830, cell9830_ok⟩, ⟨cell9831, cell9831_ok⟩, ⟨cell9832, cell9832_ok⟩, ⟨cell9833, cell9833_ok⟩, ⟨cell9834, cell9834_ok⟩, ⟨cell9835, cell9835_ok⟩, ⟨cell9836, cell9836_ok⟩, ⟨cell9837, cell9837_ok⟩, ⟨cell9838, cell9838_ok⟩, ⟨cell9839, cell9839_ok⟩],
  #[⟨cell9840, cell9840_ok⟩, ⟨cell9841, cell9841_ok⟩, ⟨cell9842, cell9842_ok⟩, ⟨cell9843, cell9843_ok⟩, ⟨cell9844, cell9844_ok⟩, ⟨cell9845, cell9845_ok⟩, ⟨cell9846, cell9846_ok⟩, ⟨cell9847, cell9847_ok⟩, ⟨cell9848, cell9848_ok⟩, ⟨cell9849, cell9849_ok⟩, ⟨cell9850, cell9850_ok⟩, ⟨cell9851, cell9851_ok⟩],
  #[⟨cell9852, cell9852_ok⟩, ⟨cell9853, cell9853_ok⟩, ⟨cell9854, cell9854_ok⟩, ⟨cell9855, cell9855_ok⟩, ⟨cell9856, cell9856_ok⟩, ⟨cell9857, cell9857_ok⟩, ⟨cell9858, cell9858_ok⟩, ⟨cell9859, cell9859_ok⟩, ⟨cell9860, cell9860_ok⟩, ⟨cell9861, cell9861_ok⟩, ⟨cell9862, cell9862_ok⟩, ⟨cell9863, cell9863_ok⟩],
  #[⟨cell9864, cell9864_ok⟩, ⟨cell9865, cell9865_ok⟩, ⟨cell9866, cell9866_ok⟩, ⟨cell9867, cell9867_ok⟩, ⟨cell9868, cell9868_ok⟩, ⟨cell9869, cell9869_ok⟩, ⟨cell9870, cell9870_ok⟩, ⟨cell9871, cell9871_ok⟩, ⟨cell9872, cell9872_ok⟩, ⟨cell9873, cell9873_ok⟩, ⟨cell9874, cell9874_ok⟩, ⟨cell9875, cell9875_ok⟩],
  #[⟨cell9876, cell9876_ok⟩, ⟨cell9877, cell9877_ok⟩, ⟨cell9878, cell9878_ok⟩, ⟨cell9879, cell9879_ok⟩, ⟨cell9880, cell9880_ok⟩, ⟨cell9881, cell9881_ok⟩, ⟨cell9882, cell9882_ok⟩, ⟨cell9883, cell9883_ok⟩, ⟨cell9884, cell9884_ok⟩, ⟨cell9885, cell9885_ok⟩, ⟨cell9886, cell9886_ok⟩, ⟨cell9887, cell9887_ok⟩],
  #[⟨cell9888, cell9888_ok⟩, ⟨cell9889, cell9889_ok⟩, ⟨cell9890, cell9890_ok⟩, ⟨cell9891, cell9891_ok⟩, ⟨cell9892, cell9892_ok⟩, ⟨cell9893, cell9893_ok⟩, ⟨cell9894, cell9894_ok⟩, ⟨cell9895, cell9895_ok⟩, ⟨cell9896, cell9896_ok⟩, ⟨cell9897, cell9897_ok⟩, ⟨cell9898, cell9898_ok⟩, ⟨cell9899, cell9899_ok⟩],
  #[⟨cell9900, cell9900_ok⟩, ⟨cell9901, cell9901_ok⟩, ⟨cell9902, cell9902_ok⟩, ⟨cell9903, cell9903_ok⟩, ⟨cell9904, cell9904_ok⟩, ⟨cell9905, cell9905_ok⟩, ⟨cell9906, cell9906_ok⟩, ⟨cell9907, cell9907_ok⟩, ⟨cell9908, cell9908_ok⟩, ⟨cell9909, cell9909_ok⟩, ⟨cell9910, cell9910_ok⟩, ⟨cell9911, cell9911_ok⟩],
  #[⟨cell9912, cell9912_ok⟩, ⟨cell9913, cell9913_ok⟩, ⟨cell9914, cell9914_ok⟩, ⟨cell9915, cell9915_ok⟩, ⟨cell9916, cell9916_ok⟩, ⟨cell9917, cell9917_ok⟩, ⟨cell9918, cell9918_ok⟩, ⟨cell9919, cell9919_ok⟩, ⟨cell9920, cell9920_ok⟩, ⟨cell9921, cell9921_ok⟩, ⟨cell9922, cell9922_ok⟩, ⟨cell9923, cell9923_ok⟩],
  #[⟨cell9924, cell9924_ok⟩, ⟨cell9925, cell9925_ok⟩, ⟨cell9926, cell9926_ok⟩, ⟨cell9927, cell9927_ok⟩, ⟨cell9928, cell9928_ok⟩, ⟨cell9929, cell9929_ok⟩, ⟨cell9930, cell9930_ok⟩, ⟨cell9931, cell9931_ok⟩, ⟨cell9932, cell9932_ok⟩, ⟨cell9933, cell9933_ok⟩, ⟨cell9934, cell9934_ok⟩, ⟨cell9935, cell9935_ok⟩],
  #[⟨cell9936, cell9936_ok⟩, ⟨cell9937, cell9937_ok⟩, ⟨cell9938, cell9938_ok⟩, ⟨cell9939, cell9939_ok⟩, ⟨cell9940, cell9940_ok⟩, ⟨cell9941, cell9941_ok⟩, ⟨cell9942, cell9942_ok⟩, ⟨cell9943, cell9943_ok⟩, ⟨cell9944, cell9944_ok⟩, ⟨cell9945, cell9945_ok⟩, ⟨cell9946, cell9946_ok⟩, ⟨cell9947, cell9947_ok⟩],
  #[⟨cell9948, cell9948_ok⟩, ⟨cell9949, cell9949_ok⟩, ⟨cell9950, cell9950_ok⟩, ⟨cell9951, cell9951_ok⟩, ⟨cell9952, cell9952_ok⟩, ⟨cell9953, cell9953_ok⟩, ⟨cell9954, cell9954_ok⟩, ⟨cell9955, cell9955_ok⟩, ⟨cell9956, cell9956_ok⟩, ⟨cell9957, cell9957_ok⟩, ⟨cell9958, cell9958_ok⟩, ⟨cell9959, cell9959_ok⟩],
  #[⟨cell9960, cell9960_ok⟩, ⟨cell9961, cell9961_ok⟩, ⟨cell9962, cell9962_ok⟩, ⟨cell9963, cell9963_ok⟩, ⟨cell9964, cell9964_ok⟩, ⟨cell9965, cell9965_ok⟩, ⟨cell9966, cell9966_ok⟩, ⟨cell9967, cell9967_ok⟩, ⟨cell9968, cell9968_ok⟩, ⟨cell9969, cell9969_ok⟩, ⟨cell9970, cell9970_ok⟩, ⟨cell9971, cell9971_ok⟩],
  #[⟨cell9972, cell9972_ok⟩, ⟨cell9973, cell9973_ok⟩, ⟨cell9974, cell9974_ok⟩, ⟨cell9975, cell9975_ok⟩, ⟨cell9976, cell9976_ok⟩, ⟨cell9977, cell9977_ok⟩, ⟨cell9978, cell9978_ok⟩, ⟨cell9979, cell9979_ok⟩, ⟨cell9980, cell9980_ok⟩, ⟨cell9981, cell9981_ok⟩, ⟨cell9982, cell9982_ok⟩, ⟨cell9983, cell9983_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-9600
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell9600, cell9600_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok9600 : checkRange 9600 agrees 32 = true := by decide +kernel

private theorem ok9632 : checkRange 9632 agrees 32 = true := by decide +kernel

private theorem ok9664 : checkRange 9664 agrees 32 = true := by decide +kernel

private theorem ok9696 : checkRange 9696 agrees 32 = true := by decide +kernel

private theorem ok9728 : checkRange 9728 agrees 32 = true := by decide +kernel

private theorem ok9760 : checkRange 9760 agrees 32 = true := by decide +kernel

private theorem ok9792 : checkRange 9792 agrees 32 = true := by decide +kernel

private theorem ok9824 : checkRange 9824 agrees 32 = true := by decide +kernel

private theorem ok9856 : checkRange 9856 agrees 32 = true := by decide +kernel

private theorem ok9888 : checkRange 9888 agrees 32 = true := by decide +kernel

private theorem ok9920 : checkRange 9920 agrees 32 = true := by decide +kernel

private theorem ok9952 : checkRange 9952 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 9600 agrees 384 = true :=
  (checked_append 9600 agrees 192 192
    (checked_append 9600 agrees 96 96
    (checked_append 9600 agrees 32 64
    ok9600 (checked_append 9632 agrees 32 32
    ok9632 ok9664)) (checked_append 9696 agrees 32 64
    ok9696 (checked_append 9728 agrees 32 32
    ok9728 ok9760))) (checked_append 9792 agrees 96 96
    (checked_append 9792 agrees 32 64
    ok9792 (checked_append 9824 agrees 32 32
    ok9824 ok9856)) (checked_append 9888 agrees 32 64
    ok9888 (checked_append 9920 agrees 32 32
    ok9920 ok9952))))

theorem supply (j : Nat) (hlo : 9600 ≤ j) (hhi : j < 9984) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 9600 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From9600
end QatlibOpenQuestions.MUB6.TaoRefined
