module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From4608
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [4608,4992)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From4608

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_4608_4992

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell4608, cell4608_ok⟩, ⟨cell4609, cell4609_ok⟩, ⟨cell4610, cell4610_ok⟩, ⟨cell4611, cell4611_ok⟩, ⟨cell4612, cell4612_ok⟩, ⟨cell4613, cell4613_ok⟩, ⟨cell4614, cell4614_ok⟩, ⟨cell4615, cell4615_ok⟩, ⟨cell4616, cell4616_ok⟩, ⟨cell4617, cell4617_ok⟩, ⟨cell4618, cell4618_ok⟩, ⟨cell4619, cell4619_ok⟩],
  #[⟨cell4620, cell4620_ok⟩, ⟨cell4621, cell4621_ok⟩, ⟨cell4622, cell4622_ok⟩, ⟨cell4623, cell4623_ok⟩, ⟨cell4624, cell4624_ok⟩, ⟨cell4625, cell4625_ok⟩, ⟨cell4626, cell4626_ok⟩, ⟨cell4627, cell4627_ok⟩, ⟨cell4628, cell4628_ok⟩, ⟨cell4629, cell4629_ok⟩, ⟨cell4630, cell4630_ok⟩, ⟨cell4631, cell4631_ok⟩],
  #[⟨cell4632, cell4632_ok⟩, ⟨cell4633, cell4633_ok⟩, ⟨cell4634, cell4634_ok⟩, ⟨cell4635, cell4635_ok⟩, ⟨cell4636, cell4636_ok⟩, ⟨cell4637, cell4637_ok⟩, ⟨cell4638, cell4638_ok⟩, ⟨cell4639, cell4639_ok⟩, ⟨cell4640, cell4640_ok⟩, ⟨cell4641, cell4641_ok⟩, ⟨cell4642, cell4642_ok⟩, ⟨cell4643, cell4643_ok⟩],
  #[⟨cell4644, cell4644_ok⟩, ⟨cell4645, cell4645_ok⟩, ⟨cell4646, cell4646_ok⟩, ⟨cell4647, cell4647_ok⟩, ⟨cell4648, cell4648_ok⟩, ⟨cell4649, cell4649_ok⟩, ⟨cell4650, cell4650_ok⟩, ⟨cell4651, cell4651_ok⟩, ⟨cell4652, cell4652_ok⟩, ⟨cell4653, cell4653_ok⟩, ⟨cell4654, cell4654_ok⟩, ⟨cell4655, cell4655_ok⟩],
  #[⟨cell4656, cell4656_ok⟩, ⟨cell4657, cell4657_ok⟩, ⟨cell4658, cell4658_ok⟩, ⟨cell4659, cell4659_ok⟩, ⟨cell4660, cell4660_ok⟩, ⟨cell4661, cell4661_ok⟩, ⟨cell4662, cell4662_ok⟩, ⟨cell4663, cell4663_ok⟩, ⟨cell4664, cell4664_ok⟩, ⟨cell4665, cell4665_ok⟩, ⟨cell4666, cell4666_ok⟩, ⟨cell4667, cell4667_ok⟩],
  #[⟨cell4668, cell4668_ok⟩, ⟨cell4669, cell4669_ok⟩, ⟨cell4670, cell4670_ok⟩, ⟨cell4671, cell4671_ok⟩, ⟨cell4672, cell4672_ok⟩, ⟨cell4673, cell4673_ok⟩, ⟨cell4674, cell4674_ok⟩, ⟨cell4675, cell4675_ok⟩, ⟨cell4676, cell4676_ok⟩, ⟨cell4677, cell4677_ok⟩, ⟨cell4678, cell4678_ok⟩, ⟨cell4679, cell4679_ok⟩],
  #[⟨cell4680, cell4680_ok⟩, ⟨cell4681, cell4681_ok⟩, ⟨cell4682, cell4682_ok⟩, ⟨cell4683, cell4683_ok⟩, ⟨cell4684, cell4684_ok⟩, ⟨cell4685, cell4685_ok⟩, ⟨cell4686, cell4686_ok⟩, ⟨cell4687, cell4687_ok⟩, ⟨cell4688, cell4688_ok⟩, ⟨cell4689, cell4689_ok⟩, ⟨cell4690, cell4690_ok⟩, ⟨cell4691, cell4691_ok⟩],
  #[⟨cell4692, cell4692_ok⟩, ⟨cell4693, cell4693_ok⟩, ⟨cell4694, cell4694_ok⟩, ⟨cell4695, cell4695_ok⟩, ⟨cell4696, cell4696_ok⟩, ⟨cell4697, cell4697_ok⟩, ⟨cell4698, cell4698_ok⟩, ⟨cell4699, cell4699_ok⟩, ⟨cell4700, cell4700_ok⟩, ⟨cell4701, cell4701_ok⟩, ⟨cell4702, cell4702_ok⟩, ⟨cell4703, cell4703_ok⟩],
  #[⟨cell4704, cell4704_ok⟩, ⟨cell4705, cell4705_ok⟩, ⟨cell4706, cell4706_ok⟩, ⟨cell4707, cell4707_ok⟩, ⟨cell4708, cell4708_ok⟩, ⟨cell4709, cell4709_ok⟩, ⟨cell4710, cell4710_ok⟩, ⟨cell4711, cell4711_ok⟩, ⟨cell4712, cell4712_ok⟩, ⟨cell4713, cell4713_ok⟩, ⟨cell4714, cell4714_ok⟩, ⟨cell4715, cell4715_ok⟩],
  #[⟨cell4716, cell4716_ok⟩, ⟨cell4717, cell4717_ok⟩, ⟨cell4718, cell4718_ok⟩, ⟨cell4719, cell4719_ok⟩, ⟨cell4720, cell4720_ok⟩, ⟨cell4721, cell4721_ok⟩, ⟨cell4722, cell4722_ok⟩, ⟨cell4723, cell4723_ok⟩, ⟨cell4724, cell4724_ok⟩, ⟨cell4725, cell4725_ok⟩, ⟨cell4726, cell4726_ok⟩, ⟨cell4727, cell4727_ok⟩],
  #[⟨cell4728, cell4728_ok⟩, ⟨cell4729, cell4729_ok⟩, ⟨cell4730, cell4730_ok⟩, ⟨cell4731, cell4731_ok⟩, ⟨cell4732, cell4732_ok⟩, ⟨cell4733, cell4733_ok⟩, ⟨cell4734, cell4734_ok⟩, ⟨cell4735, cell4735_ok⟩, ⟨cell4736, cell4736_ok⟩, ⟨cell4737, cell4737_ok⟩, ⟨cell4738, cell4738_ok⟩, ⟨cell4739, cell4739_ok⟩],
  #[⟨cell4740, cell4740_ok⟩, ⟨cell4741, cell4741_ok⟩, ⟨cell4742, cell4742_ok⟩, ⟨cell4743, cell4743_ok⟩, ⟨cell4744, cell4744_ok⟩, ⟨cell4745, cell4745_ok⟩, ⟨cell4746, cell4746_ok⟩, ⟨cell4747, cell4747_ok⟩, ⟨cell4748, cell4748_ok⟩, ⟨cell4749, cell4749_ok⟩, ⟨cell4750, cell4750_ok⟩, ⟨cell4751, cell4751_ok⟩],
  #[⟨cell4752, cell4752_ok⟩, ⟨cell4753, cell4753_ok⟩, ⟨cell4754, cell4754_ok⟩, ⟨cell4755, cell4755_ok⟩, ⟨cell4756, cell4756_ok⟩, ⟨cell4757, cell4757_ok⟩, ⟨cell4758, cell4758_ok⟩, ⟨cell4759, cell4759_ok⟩, ⟨cell4760, cell4760_ok⟩, ⟨cell4761, cell4761_ok⟩, ⟨cell4762, cell4762_ok⟩, ⟨cell4763, cell4763_ok⟩],
  #[⟨cell4764, cell4764_ok⟩, ⟨cell4765, cell4765_ok⟩, ⟨cell4766, cell4766_ok⟩, ⟨cell4767, cell4767_ok⟩, ⟨cell4768, cell4768_ok⟩, ⟨cell4769, cell4769_ok⟩, ⟨cell4770, cell4770_ok⟩, ⟨cell4771, cell4771_ok⟩, ⟨cell4772, cell4772_ok⟩, ⟨cell4773, cell4773_ok⟩, ⟨cell4774, cell4774_ok⟩, ⟨cell4775, cell4775_ok⟩],
  #[⟨cell4776, cell4776_ok⟩, ⟨cell4777, cell4777_ok⟩, ⟨cell4778, cell4778_ok⟩, ⟨cell4779, cell4779_ok⟩, ⟨cell4780, cell4780_ok⟩, ⟨cell4781, cell4781_ok⟩, ⟨cell4782, cell4782_ok⟩, ⟨cell4783, cell4783_ok⟩, ⟨cell4784, cell4784_ok⟩, ⟨cell4785, cell4785_ok⟩, ⟨cell4786, cell4786_ok⟩, ⟨cell4787, cell4787_ok⟩],
  #[⟨cell4788, cell4788_ok⟩, ⟨cell4789, cell4789_ok⟩, ⟨cell4790, cell4790_ok⟩, ⟨cell4791, cell4791_ok⟩, ⟨cell4792, cell4792_ok⟩, ⟨cell4793, cell4793_ok⟩, ⟨cell4794, cell4794_ok⟩, ⟨cell4795, cell4795_ok⟩, ⟨cell4796, cell4796_ok⟩, ⟨cell4797, cell4797_ok⟩, ⟨cell4798, cell4798_ok⟩, ⟨cell4799, cell4799_ok⟩],
  #[⟨cell4800, cell4800_ok⟩, ⟨cell4801, cell4801_ok⟩, ⟨cell4802, cell4802_ok⟩, ⟨cell4803, cell4803_ok⟩, ⟨cell4804, cell4804_ok⟩, ⟨cell4805, cell4805_ok⟩, ⟨cell4806, cell4806_ok⟩, ⟨cell4807, cell4807_ok⟩, ⟨cell4808, cell4808_ok⟩, ⟨cell4809, cell4809_ok⟩, ⟨cell4810, cell4810_ok⟩, ⟨cell4811, cell4811_ok⟩],
  #[⟨cell4812, cell4812_ok⟩, ⟨cell4813, cell4813_ok⟩, ⟨cell4814, cell4814_ok⟩, ⟨cell4815, cell4815_ok⟩, ⟨cell4816, cell4816_ok⟩, ⟨cell4817, cell4817_ok⟩, ⟨cell4818, cell4818_ok⟩, ⟨cell4819, cell4819_ok⟩, ⟨cell4820, cell4820_ok⟩, ⟨cell4821, cell4821_ok⟩, ⟨cell4822, cell4822_ok⟩, ⟨cell4823, cell4823_ok⟩],
  #[⟨cell4824, cell4824_ok⟩, ⟨cell4825, cell4825_ok⟩, ⟨cell4826, cell4826_ok⟩, ⟨cell4827, cell4827_ok⟩, ⟨cell4828, cell4828_ok⟩, ⟨cell4829, cell4829_ok⟩, ⟨cell4830, cell4830_ok⟩, ⟨cell4831, cell4831_ok⟩, ⟨cell4832, cell4832_ok⟩, ⟨cell4833, cell4833_ok⟩, ⟨cell4834, cell4834_ok⟩, ⟨cell4835, cell4835_ok⟩],
  #[⟨cell4836, cell4836_ok⟩, ⟨cell4837, cell4837_ok⟩, ⟨cell4838, cell4838_ok⟩, ⟨cell4839, cell4839_ok⟩, ⟨cell4840, cell4840_ok⟩, ⟨cell4841, cell4841_ok⟩, ⟨cell4842, cell4842_ok⟩, ⟨cell4843, cell4843_ok⟩, ⟨cell4844, cell4844_ok⟩, ⟨cell4845, cell4845_ok⟩, ⟨cell4846, cell4846_ok⟩, ⟨cell4847, cell4847_ok⟩],
  #[⟨cell4848, cell4848_ok⟩, ⟨cell4849, cell4849_ok⟩, ⟨cell4850, cell4850_ok⟩, ⟨cell4851, cell4851_ok⟩, ⟨cell4852, cell4852_ok⟩, ⟨cell4853, cell4853_ok⟩, ⟨cell4854, cell4854_ok⟩, ⟨cell4855, cell4855_ok⟩, ⟨cell4856, cell4856_ok⟩, ⟨cell4857, cell4857_ok⟩, ⟨cell4858, cell4858_ok⟩, ⟨cell4859, cell4859_ok⟩],
  #[⟨cell4860, cell4860_ok⟩, ⟨cell4861, cell4861_ok⟩, ⟨cell4862, cell4862_ok⟩, ⟨cell4863, cell4863_ok⟩, ⟨cell4864, cell4864_ok⟩, ⟨cell4865, cell4865_ok⟩, ⟨cell4866, cell4866_ok⟩, ⟨cell4867, cell4867_ok⟩, ⟨cell4868, cell4868_ok⟩, ⟨cell4869, cell4869_ok⟩, ⟨cell4870, cell4870_ok⟩, ⟨cell4871, cell4871_ok⟩],
  #[⟨cell4872, cell4872_ok⟩, ⟨cell4873, cell4873_ok⟩, ⟨cell4874, cell4874_ok⟩, ⟨cell4875, cell4875_ok⟩, ⟨cell4876, cell4876_ok⟩, ⟨cell4877, cell4877_ok⟩, ⟨cell4878, cell4878_ok⟩, ⟨cell4879, cell4879_ok⟩, ⟨cell4880, cell4880_ok⟩, ⟨cell4881, cell4881_ok⟩, ⟨cell4882, cell4882_ok⟩, ⟨cell4883, cell4883_ok⟩],
  #[⟨cell4884, cell4884_ok⟩, ⟨cell4885, cell4885_ok⟩, ⟨cell4886, cell4886_ok⟩, ⟨cell4887, cell4887_ok⟩, ⟨cell4888, cell4888_ok⟩, ⟨cell4889, cell4889_ok⟩, ⟨cell4890, cell4890_ok⟩, ⟨cell4891, cell4891_ok⟩, ⟨cell4892, cell4892_ok⟩, ⟨cell4893, cell4893_ok⟩, ⟨cell4894, cell4894_ok⟩, ⟨cell4895, cell4895_ok⟩],
  #[⟨cell4896, cell4896_ok⟩, ⟨cell4897, cell4897_ok⟩, ⟨cell4898, cell4898_ok⟩, ⟨cell4899, cell4899_ok⟩, ⟨cell4900, cell4900_ok⟩, ⟨cell4901, cell4901_ok⟩, ⟨cell4902, cell4902_ok⟩, ⟨cell4903, cell4903_ok⟩, ⟨cell4904, cell4904_ok⟩, ⟨cell4905, cell4905_ok⟩, ⟨cell4906, cell4906_ok⟩, ⟨cell4907, cell4907_ok⟩],
  #[⟨cell4908, cell4908_ok⟩, ⟨cell4909, cell4909_ok⟩, ⟨cell4910, cell4910_ok⟩, ⟨cell4911, cell4911_ok⟩, ⟨cell4912, cell4912_ok⟩, ⟨cell4913, cell4913_ok⟩, ⟨cell4914, cell4914_ok⟩, ⟨cell4915, cell4915_ok⟩, ⟨cell4916, cell4916_ok⟩, ⟨cell4917, cell4917_ok⟩, ⟨cell4918, cell4918_ok⟩, ⟨cell4919, cell4919_ok⟩],
  #[⟨cell4920, cell4920_ok⟩, ⟨cell4921, cell4921_ok⟩, ⟨cell4922, cell4922_ok⟩, ⟨cell4923, cell4923_ok⟩, ⟨cell4924, cell4924_ok⟩, ⟨cell4925, cell4925_ok⟩, ⟨cell4926, cell4926_ok⟩, ⟨cell4927, cell4927_ok⟩, ⟨cell4928, cell4928_ok⟩, ⟨cell4929, cell4929_ok⟩, ⟨cell4930, cell4930_ok⟩, ⟨cell4931, cell4931_ok⟩],
  #[⟨cell4932, cell4932_ok⟩, ⟨cell4933, cell4933_ok⟩, ⟨cell4934, cell4934_ok⟩, ⟨cell4935, cell4935_ok⟩, ⟨cell4936, cell4936_ok⟩, ⟨cell4937, cell4937_ok⟩, ⟨cell4938, cell4938_ok⟩, ⟨cell4939, cell4939_ok⟩, ⟨cell4940, cell4940_ok⟩, ⟨cell4941, cell4941_ok⟩, ⟨cell4942, cell4942_ok⟩, ⟨cell4943, cell4943_ok⟩],
  #[⟨cell4944, cell4944_ok⟩, ⟨cell4945, cell4945_ok⟩, ⟨cell4946, cell4946_ok⟩, ⟨cell4947, cell4947_ok⟩, ⟨cell4948, cell4948_ok⟩, ⟨cell4949, cell4949_ok⟩, ⟨cell4950, cell4950_ok⟩, ⟨cell4951, cell4951_ok⟩, ⟨cell4952, cell4952_ok⟩, ⟨cell4953, cell4953_ok⟩, ⟨cell4954, cell4954_ok⟩, ⟨cell4955, cell4955_ok⟩],
  #[⟨cell4956, cell4956_ok⟩, ⟨cell4957, cell4957_ok⟩, ⟨cell4958, cell4958_ok⟩, ⟨cell4959, cell4959_ok⟩, ⟨cell4960, cell4960_ok⟩, ⟨cell4961, cell4961_ok⟩, ⟨cell4962, cell4962_ok⟩, ⟨cell4963, cell4963_ok⟩, ⟨cell4964, cell4964_ok⟩, ⟨cell4965, cell4965_ok⟩, ⟨cell4966, cell4966_ok⟩, ⟨cell4967, cell4967_ok⟩],
  #[⟨cell4968, cell4968_ok⟩, ⟨cell4969, cell4969_ok⟩, ⟨cell4970, cell4970_ok⟩, ⟨cell4971, cell4971_ok⟩, ⟨cell4972, cell4972_ok⟩, ⟨cell4973, cell4973_ok⟩, ⟨cell4974, cell4974_ok⟩, ⟨cell4975, cell4975_ok⟩, ⟨cell4976, cell4976_ok⟩, ⟨cell4977, cell4977_ok⟩, ⟨cell4978, cell4978_ok⟩, ⟨cell4979, cell4979_ok⟩],
  #[⟨cell4980, cell4980_ok⟩, ⟨cell4981, cell4981_ok⟩, ⟨cell4982, cell4982_ok⟩, ⟨cell4983, cell4983_ok⟩, ⟨cell4984, cell4984_ok⟩, ⟨cell4985, cell4985_ok⟩, ⟨cell4986, cell4986_ok⟩, ⟨cell4987, cell4987_ok⟩, ⟨cell4988, cell4988_ok⟩, ⟨cell4989, cell4989_ok⟩, ⟨cell4990, cell4990_ok⟩, ⟨cell4991, cell4991_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-4608
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell4608, cell4608_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok4608 : checkRange 4608 agrees 32 = true := by decide +kernel

private theorem ok4640 : checkRange 4640 agrees 32 = true := by decide +kernel

private theorem ok4672 : checkRange 4672 agrees 32 = true := by decide +kernel

private theorem ok4704 : checkRange 4704 agrees 32 = true := by decide +kernel

private theorem ok4736 : checkRange 4736 agrees 32 = true := by decide +kernel

private theorem ok4768 : checkRange 4768 agrees 32 = true := by decide +kernel

private theorem ok4800 : checkRange 4800 agrees 32 = true := by decide +kernel

private theorem ok4832 : checkRange 4832 agrees 32 = true := by decide +kernel

private theorem ok4864 : checkRange 4864 agrees 32 = true := by decide +kernel

private theorem ok4896 : checkRange 4896 agrees 32 = true := by decide +kernel

private theorem ok4928 : checkRange 4928 agrees 32 = true := by decide +kernel

private theorem ok4960 : checkRange 4960 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 4608 agrees 384 = true :=
  (checked_append 4608 agrees 192 192
    (checked_append 4608 agrees 96 96
    (checked_append 4608 agrees 32 64
    ok4608 (checked_append 4640 agrees 32 32
    ok4640 ok4672)) (checked_append 4704 agrees 32 64
    ok4704 (checked_append 4736 agrees 32 32
    ok4736 ok4768))) (checked_append 4800 agrees 96 96
    (checked_append 4800 agrees 32 64
    ok4800 (checked_append 4832 agrees 32 32
    ok4832 ok4864)) (checked_append 4896 agrees 32 64
    ok4896 (checked_append 4928 agrees 32 32
    ok4928 ok4960))))

theorem supply (j : Nat) (hlo : 4608 ≤ j) (hhi : j < 4992) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 4608 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From4608
end QatlibOpenQuestions.MUB6.TaoRefined
