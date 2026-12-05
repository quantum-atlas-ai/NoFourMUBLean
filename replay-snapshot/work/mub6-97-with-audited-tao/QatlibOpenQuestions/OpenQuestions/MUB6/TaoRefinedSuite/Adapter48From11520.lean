module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From11520
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [11520,11860)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From11520

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_11520_11860

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell11520, cell11520_ok⟩, ⟨cell11521, cell11521_ok⟩, ⟨cell11522, cell11522_ok⟩, ⟨cell11523, cell11523_ok⟩, ⟨cell11524, cell11524_ok⟩, ⟨cell11525, cell11525_ok⟩, ⟨cell11526, cell11526_ok⟩, ⟨cell11527, cell11527_ok⟩, ⟨cell11528, cell11528_ok⟩, ⟨cell11529, cell11529_ok⟩, ⟨cell11530, cell11530_ok⟩, ⟨cell11531, cell11531_ok⟩],
  #[⟨cell11532, cell11532_ok⟩, ⟨cell11533, cell11533_ok⟩, ⟨cell11534, cell11534_ok⟩, ⟨cell11535, cell11535_ok⟩, ⟨cell11536, cell11536_ok⟩, ⟨cell11537, cell11537_ok⟩, ⟨cell11538, cell11538_ok⟩, ⟨cell11539, cell11539_ok⟩, ⟨cell11540, cell11540_ok⟩, ⟨cell11541, cell11541_ok⟩, ⟨cell11542, cell11542_ok⟩, ⟨cell11543, cell11543_ok⟩],
  #[⟨cell11544, cell11544_ok⟩, ⟨cell11545, cell11545_ok⟩, ⟨cell11546, cell11546_ok⟩, ⟨cell11547, cell11547_ok⟩, ⟨cell11548, cell11548_ok⟩, ⟨cell11549, cell11549_ok⟩, ⟨cell11550, cell11550_ok⟩, ⟨cell11551, cell11551_ok⟩, ⟨cell11552, cell11552_ok⟩, ⟨cell11553, cell11553_ok⟩, ⟨cell11554, cell11554_ok⟩, ⟨cell11555, cell11555_ok⟩],
  #[⟨cell11556, cell11556_ok⟩, ⟨cell11557, cell11557_ok⟩, ⟨cell11558, cell11558_ok⟩, ⟨cell11559, cell11559_ok⟩, ⟨cell11560, cell11560_ok⟩, ⟨cell11561, cell11561_ok⟩, ⟨cell11562, cell11562_ok⟩, ⟨cell11563, cell11563_ok⟩, ⟨cell11564, cell11564_ok⟩, ⟨cell11565, cell11565_ok⟩, ⟨cell11566, cell11566_ok⟩, ⟨cell11567, cell11567_ok⟩],
  #[⟨cell11568, cell11568_ok⟩, ⟨cell11569, cell11569_ok⟩, ⟨cell11570, cell11570_ok⟩, ⟨cell11571, cell11571_ok⟩, ⟨cell11572, cell11572_ok⟩, ⟨cell11573, cell11573_ok⟩, ⟨cell11574, cell11574_ok⟩, ⟨cell11575, cell11575_ok⟩, ⟨cell11576, cell11576_ok⟩, ⟨cell11577, cell11577_ok⟩, ⟨cell11578, cell11578_ok⟩, ⟨cell11579, cell11579_ok⟩],
  #[⟨cell11580, cell11580_ok⟩, ⟨cell11581, cell11581_ok⟩, ⟨cell11582, cell11582_ok⟩, ⟨cell11583, cell11583_ok⟩, ⟨cell11584, cell11584_ok⟩, ⟨cell11585, cell11585_ok⟩, ⟨cell11586, cell11586_ok⟩, ⟨cell11587, cell11587_ok⟩, ⟨cell11588, cell11588_ok⟩, ⟨cell11589, cell11589_ok⟩, ⟨cell11590, cell11590_ok⟩, ⟨cell11591, cell11591_ok⟩],
  #[⟨cell11592, cell11592_ok⟩, ⟨cell11593, cell11593_ok⟩, ⟨cell11594, cell11594_ok⟩, ⟨cell11595, cell11595_ok⟩, ⟨cell11596, cell11596_ok⟩, ⟨cell11597, cell11597_ok⟩, ⟨cell11598, cell11598_ok⟩, ⟨cell11599, cell11599_ok⟩, ⟨cell11600, cell11600_ok⟩, ⟨cell11601, cell11601_ok⟩, ⟨cell11602, cell11602_ok⟩, ⟨cell11603, cell11603_ok⟩],
  #[⟨cell11604, cell11604_ok⟩, ⟨cell11605, cell11605_ok⟩, ⟨cell11606, cell11606_ok⟩, ⟨cell11607, cell11607_ok⟩, ⟨cell11608, cell11608_ok⟩, ⟨cell11609, cell11609_ok⟩, ⟨cell11610, cell11610_ok⟩, ⟨cell11611, cell11611_ok⟩, ⟨cell11612, cell11612_ok⟩, ⟨cell11613, cell11613_ok⟩, ⟨cell11614, cell11614_ok⟩, ⟨cell11615, cell11615_ok⟩],
  #[⟨cell11616, cell11616_ok⟩, ⟨cell11617, cell11617_ok⟩, ⟨cell11618, cell11618_ok⟩, ⟨cell11619, cell11619_ok⟩, ⟨cell11620, cell11620_ok⟩, ⟨cell11621, cell11621_ok⟩, ⟨cell11622, cell11622_ok⟩, ⟨cell11623, cell11623_ok⟩, ⟨cell11624, cell11624_ok⟩, ⟨cell11625, cell11625_ok⟩, ⟨cell11626, cell11626_ok⟩, ⟨cell11627, cell11627_ok⟩],
  #[⟨cell11628, cell11628_ok⟩, ⟨cell11629, cell11629_ok⟩, ⟨cell11630, cell11630_ok⟩, ⟨cell11631, cell11631_ok⟩, ⟨cell11632, cell11632_ok⟩, ⟨cell11633, cell11633_ok⟩, ⟨cell11634, cell11634_ok⟩, ⟨cell11635, cell11635_ok⟩, ⟨cell11636, cell11636_ok⟩, ⟨cell11637, cell11637_ok⟩, ⟨cell11638, cell11638_ok⟩, ⟨cell11639, cell11639_ok⟩],
  #[⟨cell11640, cell11640_ok⟩, ⟨cell11641, cell11641_ok⟩, ⟨cell11642, cell11642_ok⟩, ⟨cell11643, cell11643_ok⟩, ⟨cell11644, cell11644_ok⟩, ⟨cell11645, cell11645_ok⟩, ⟨cell11646, cell11646_ok⟩, ⟨cell11647, cell11647_ok⟩, ⟨cell11648, cell11648_ok⟩, ⟨cell11649, cell11649_ok⟩, ⟨cell11650, cell11650_ok⟩, ⟨cell11651, cell11651_ok⟩],
  #[⟨cell11652, cell11652_ok⟩, ⟨cell11653, cell11653_ok⟩, ⟨cell11654, cell11654_ok⟩, ⟨cell11655, cell11655_ok⟩, ⟨cell11656, cell11656_ok⟩, ⟨cell11657, cell11657_ok⟩, ⟨cell11658, cell11658_ok⟩, ⟨cell11659, cell11659_ok⟩, ⟨cell11660, cell11660_ok⟩, ⟨cell11661, cell11661_ok⟩, ⟨cell11662, cell11662_ok⟩, ⟨cell11663, cell11663_ok⟩],
  #[⟨cell11664, cell11664_ok⟩, ⟨cell11665, cell11665_ok⟩, ⟨cell11666, cell11666_ok⟩, ⟨cell11667, cell11667_ok⟩, ⟨cell11668, cell11668_ok⟩, ⟨cell11669, cell11669_ok⟩, ⟨cell11670, cell11670_ok⟩, ⟨cell11671, cell11671_ok⟩, ⟨cell11672, cell11672_ok⟩, ⟨cell11673, cell11673_ok⟩, ⟨cell11674, cell11674_ok⟩, ⟨cell11675, cell11675_ok⟩],
  #[⟨cell11676, cell11676_ok⟩, ⟨cell11677, cell11677_ok⟩, ⟨cell11678, cell11678_ok⟩, ⟨cell11679, cell11679_ok⟩, ⟨cell11680, cell11680_ok⟩, ⟨cell11681, cell11681_ok⟩, ⟨cell11682, cell11682_ok⟩, ⟨cell11683, cell11683_ok⟩, ⟨cell11684, cell11684_ok⟩, ⟨cell11685, cell11685_ok⟩, ⟨cell11686, cell11686_ok⟩, ⟨cell11687, cell11687_ok⟩],
  #[⟨cell11688, cell11688_ok⟩, ⟨cell11689, cell11689_ok⟩, ⟨cell11690, cell11690_ok⟩, ⟨cell11691, cell11691_ok⟩, ⟨cell11692, cell11692_ok⟩, ⟨cell11693, cell11693_ok⟩, ⟨cell11694, cell11694_ok⟩, ⟨cell11695, cell11695_ok⟩, ⟨cell11696, cell11696_ok⟩, ⟨cell11697, cell11697_ok⟩, ⟨cell11698, cell11698_ok⟩, ⟨cell11699, cell11699_ok⟩],
  #[⟨cell11700, cell11700_ok⟩, ⟨cell11701, cell11701_ok⟩, ⟨cell11702, cell11702_ok⟩, ⟨cell11703, cell11703_ok⟩, ⟨cell11704, cell11704_ok⟩, ⟨cell11705, cell11705_ok⟩, ⟨cell11706, cell11706_ok⟩, ⟨cell11707, cell11707_ok⟩, ⟨cell11708, cell11708_ok⟩, ⟨cell11709, cell11709_ok⟩, ⟨cell11710, cell11710_ok⟩, ⟨cell11711, cell11711_ok⟩],
  #[⟨cell11712, cell11712_ok⟩, ⟨cell11713, cell11713_ok⟩, ⟨cell11714, cell11714_ok⟩, ⟨cell11715, cell11715_ok⟩, ⟨cell11716, cell11716_ok⟩, ⟨cell11717, cell11717_ok⟩, ⟨cell11718, cell11718_ok⟩, ⟨cell11719, cell11719_ok⟩, ⟨cell11720, cell11720_ok⟩, ⟨cell11721, cell11721_ok⟩, ⟨cell11722, cell11722_ok⟩, ⟨cell11723, cell11723_ok⟩],
  #[⟨cell11724, cell11724_ok⟩, ⟨cell11725, cell11725_ok⟩, ⟨cell11726, cell11726_ok⟩, ⟨cell11727, cell11727_ok⟩, ⟨cell11728, cell11728_ok⟩, ⟨cell11729, cell11729_ok⟩, ⟨cell11730, cell11730_ok⟩, ⟨cell11731, cell11731_ok⟩, ⟨cell11732, cell11732_ok⟩, ⟨cell11733, cell11733_ok⟩, ⟨cell11734, cell11734_ok⟩, ⟨cell11735, cell11735_ok⟩],
  #[⟨cell11736, cell11736_ok⟩, ⟨cell11737, cell11737_ok⟩, ⟨cell11738, cell11738_ok⟩, ⟨cell11739, cell11739_ok⟩, ⟨cell11740, cell11740_ok⟩, ⟨cell11741, cell11741_ok⟩, ⟨cell11742, cell11742_ok⟩, ⟨cell11743, cell11743_ok⟩, ⟨cell11744, cell11744_ok⟩, ⟨cell11745, cell11745_ok⟩, ⟨cell11746, cell11746_ok⟩, ⟨cell11747, cell11747_ok⟩],
  #[⟨cell11748, cell11748_ok⟩, ⟨cell11749, cell11749_ok⟩, ⟨cell11750, cell11750_ok⟩, ⟨cell11751, cell11751_ok⟩, ⟨cell11752, cell11752_ok⟩, ⟨cell11753, cell11753_ok⟩, ⟨cell11754, cell11754_ok⟩, ⟨cell11755, cell11755_ok⟩, ⟨cell11756, cell11756_ok⟩, ⟨cell11757, cell11757_ok⟩, ⟨cell11758, cell11758_ok⟩, ⟨cell11759, cell11759_ok⟩],
  #[⟨cell11760, cell11760_ok⟩, ⟨cell11761, cell11761_ok⟩, ⟨cell11762, cell11762_ok⟩, ⟨cell11763, cell11763_ok⟩, ⟨cell11764, cell11764_ok⟩, ⟨cell11765, cell11765_ok⟩, ⟨cell11766, cell11766_ok⟩, ⟨cell11767, cell11767_ok⟩, ⟨cell11768, cell11768_ok⟩, ⟨cell11769, cell11769_ok⟩, ⟨cell11770, cell11770_ok⟩, ⟨cell11771, cell11771_ok⟩],
  #[⟨cell11772, cell11772_ok⟩, ⟨cell11773, cell11773_ok⟩, ⟨cell11774, cell11774_ok⟩, ⟨cell11775, cell11775_ok⟩, ⟨cell11776, cell11776_ok⟩, ⟨cell11777, cell11777_ok⟩, ⟨cell11778, cell11778_ok⟩, ⟨cell11779, cell11779_ok⟩, ⟨cell11780, cell11780_ok⟩, ⟨cell11781, cell11781_ok⟩, ⟨cell11782, cell11782_ok⟩, ⟨cell11783, cell11783_ok⟩],
  #[⟨cell11784, cell11784_ok⟩, ⟨cell11785, cell11785_ok⟩, ⟨cell11786, cell11786_ok⟩, ⟨cell11787, cell11787_ok⟩, ⟨cell11788, cell11788_ok⟩, ⟨cell11789, cell11789_ok⟩, ⟨cell11790, cell11790_ok⟩, ⟨cell11791, cell11791_ok⟩, ⟨cell11792, cell11792_ok⟩, ⟨cell11793, cell11793_ok⟩, ⟨cell11794, cell11794_ok⟩, ⟨cell11795, cell11795_ok⟩],
  #[⟨cell11796, cell11796_ok⟩, ⟨cell11797, cell11797_ok⟩, ⟨cell11798, cell11798_ok⟩, ⟨cell11799, cell11799_ok⟩, ⟨cell11800, cell11800_ok⟩, ⟨cell11801, cell11801_ok⟩, ⟨cell11802, cell11802_ok⟩, ⟨cell11803, cell11803_ok⟩, ⟨cell11804, cell11804_ok⟩, ⟨cell11805, cell11805_ok⟩, ⟨cell11806, cell11806_ok⟩, ⟨cell11807, cell11807_ok⟩],
  #[⟨cell11808, cell11808_ok⟩, ⟨cell11809, cell11809_ok⟩, ⟨cell11810, cell11810_ok⟩, ⟨cell11811, cell11811_ok⟩, ⟨cell11812, cell11812_ok⟩, ⟨cell11813, cell11813_ok⟩, ⟨cell11814, cell11814_ok⟩, ⟨cell11815, cell11815_ok⟩, ⟨cell11816, cell11816_ok⟩, ⟨cell11817, cell11817_ok⟩, ⟨cell11818, cell11818_ok⟩, ⟨cell11819, cell11819_ok⟩],
  #[⟨cell11820, cell11820_ok⟩, ⟨cell11821, cell11821_ok⟩, ⟨cell11822, cell11822_ok⟩, ⟨cell11823, cell11823_ok⟩, ⟨cell11824, cell11824_ok⟩, ⟨cell11825, cell11825_ok⟩, ⟨cell11826, cell11826_ok⟩, ⟨cell11827, cell11827_ok⟩, ⟨cell11828, cell11828_ok⟩, ⟨cell11829, cell11829_ok⟩, ⟨cell11830, cell11830_ok⟩, ⟨cell11831, cell11831_ok⟩],
  #[⟨cell11832, cell11832_ok⟩, ⟨cell11833, cell11833_ok⟩, ⟨cell11834, cell11834_ok⟩, ⟨cell11835, cell11835_ok⟩, ⟨cell11836, cell11836_ok⟩, ⟨cell11837, cell11837_ok⟩, ⟨cell11838, cell11838_ok⟩, ⟨cell11839, cell11839_ok⟩, ⟨cell11840, cell11840_ok⟩, ⟨cell11841, cell11841_ok⟩, ⟨cell11842, cell11842_ok⟩, ⟨cell11843, cell11843_ok⟩],
  #[⟨cell11844, cell11844_ok⟩, ⟨cell11845, cell11845_ok⟩, ⟨cell11846, cell11846_ok⟩, ⟨cell11847, cell11847_ok⟩, ⟨cell11848, cell11848_ok⟩, ⟨cell11849, cell11849_ok⟩, ⟨cell11850, cell11850_ok⟩, ⟨cell11851, cell11851_ok⟩, ⟨cell11852, cell11852_ok⟩, ⟨cell11853, cell11853_ok⟩, ⟨cell11854, cell11854_ok⟩, ⟨cell11855, cell11855_ok⟩],
  #[⟨cell11856, cell11856_ok⟩, ⟨cell11857, cell11857_ok⟩, ⟨cell11858, cell11858_ok⟩, ⟨cell11859, cell11859_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-11520
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell11520, cell11520_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok11520 : checkRange 11520 agrees 32 = true := by decide +kernel

private theorem ok11552 : checkRange 11552 agrees 32 = true := by decide +kernel

private theorem ok11584 : checkRange 11584 agrees 32 = true := by decide +kernel

private theorem ok11616 : checkRange 11616 agrees 32 = true := by decide +kernel

private theorem ok11648 : checkRange 11648 agrees 32 = true := by decide +kernel

private theorem ok11680 : checkRange 11680 agrees 32 = true := by decide +kernel

private theorem ok11712 : checkRange 11712 agrees 32 = true := by decide +kernel

private theorem ok11744 : checkRange 11744 agrees 32 = true := by decide +kernel

private theorem ok11776 : checkRange 11776 agrees 32 = true := by decide +kernel

private theorem ok11808 : checkRange 11808 agrees 32 = true := by decide +kernel

private theorem ok11840 : checkRange 11840 agrees 20 = true := by decide +kernel

private theorem allOk : checkRange 11520 agrees 340 = true :=
  (checked_append 11520 agrees 160 180
    (checked_append 11520 agrees 64 96
    (checked_append 11520 agrees 32 32
    ok11520 ok11552) (checked_append 11584 agrees 32 64
    ok11584 (checked_append 11616 agrees 32 32
    ok11616 ok11648))) (checked_append 11680 agrees 96 84
    (checked_append 11680 agrees 32 64
    ok11680 (checked_append 11712 agrees 32 32
    ok11712 ok11744)) (checked_append 11776 agrees 32 52
    ok11776 (checked_append 11808 agrees 32 20
    ok11808 ok11840))))

theorem supply (j : Nat) (hlo : 11520 ≤ j) (hhi : j < 11860) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 11520 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From11520
end QatlibOpenQuestions.MUB6.TaoRefined
