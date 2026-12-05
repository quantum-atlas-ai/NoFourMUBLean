module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From384
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [384,768)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From384

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_384_768

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell384, cell384_ok⟩, ⟨cell385, cell385_ok⟩, ⟨cell386, cell386_ok⟩, ⟨cell387, cell387_ok⟩, ⟨cell388, cell388_ok⟩, ⟨cell389, cell389_ok⟩, ⟨cell390, cell390_ok⟩, ⟨cell391, cell391_ok⟩, ⟨cell392, cell392_ok⟩, ⟨cell393, cell393_ok⟩, ⟨cell394, cell394_ok⟩, ⟨cell395, cell395_ok⟩],
  #[⟨cell396, cell396_ok⟩, ⟨cell397, cell397_ok⟩, ⟨cell398, cell398_ok⟩, ⟨cell399, cell399_ok⟩, ⟨cell400, cell400_ok⟩, ⟨cell401, cell401_ok⟩, ⟨cell402, cell402_ok⟩, ⟨cell403, cell403_ok⟩, ⟨cell404, cell404_ok⟩, ⟨cell405, cell405_ok⟩, ⟨cell406, cell406_ok⟩, ⟨cell407, cell407_ok⟩],
  #[⟨cell408, cell408_ok⟩, ⟨cell409, cell409_ok⟩, ⟨cell410, cell410_ok⟩, ⟨cell411, cell411_ok⟩, ⟨cell412, cell412_ok⟩, ⟨cell413, cell413_ok⟩, ⟨cell414, cell414_ok⟩, ⟨cell415, cell415_ok⟩, ⟨cell416, cell416_ok⟩, ⟨cell417, cell417_ok⟩, ⟨cell418, cell418_ok⟩, ⟨cell419, cell419_ok⟩],
  #[⟨cell420, cell420_ok⟩, ⟨cell421, cell421_ok⟩, ⟨cell422, cell422_ok⟩, ⟨cell423, cell423_ok⟩, ⟨cell424, cell424_ok⟩, ⟨cell425, cell425_ok⟩, ⟨cell426, cell426_ok⟩, ⟨cell427, cell427_ok⟩, ⟨cell428, cell428_ok⟩, ⟨cell429, cell429_ok⟩, ⟨cell430, cell430_ok⟩, ⟨cell431, cell431_ok⟩],
  #[⟨cell432, cell432_ok⟩, ⟨cell433, cell433_ok⟩, ⟨cell434, cell434_ok⟩, ⟨cell435, cell435_ok⟩, ⟨cell436, cell436_ok⟩, ⟨cell437, cell437_ok⟩, ⟨cell438, cell438_ok⟩, ⟨cell439, cell439_ok⟩, ⟨cell440, cell440_ok⟩, ⟨cell441, cell441_ok⟩, ⟨cell442, cell442_ok⟩, ⟨cell443, cell443_ok⟩],
  #[⟨cell444, cell444_ok⟩, ⟨cell445, cell445_ok⟩, ⟨cell446, cell446_ok⟩, ⟨cell447, cell447_ok⟩, ⟨cell448, cell448_ok⟩, ⟨cell449, cell449_ok⟩, ⟨cell450, cell450_ok⟩, ⟨cell451, cell451_ok⟩, ⟨cell452, cell452_ok⟩, ⟨cell453, cell453_ok⟩, ⟨cell454, cell454_ok⟩, ⟨cell455, cell455_ok⟩],
  #[⟨cell456, cell456_ok⟩, ⟨cell457, cell457_ok⟩, ⟨cell458, cell458_ok⟩, ⟨cell459, cell459_ok⟩, ⟨cell460, cell460_ok⟩, ⟨cell461, cell461_ok⟩, ⟨cell462, cell462_ok⟩, ⟨cell463, cell463_ok⟩, ⟨cell464, cell464_ok⟩, ⟨cell465, cell465_ok⟩, ⟨cell466, cell466_ok⟩, ⟨cell467, cell467_ok⟩],
  #[⟨cell468, cell468_ok⟩, ⟨cell469, cell469_ok⟩, ⟨cell470, cell470_ok⟩, ⟨cell471, cell471_ok⟩, ⟨cell472, cell472_ok⟩, ⟨cell473, cell473_ok⟩, ⟨cell474, cell474_ok⟩, ⟨cell475, cell475_ok⟩, ⟨cell476, cell476_ok⟩, ⟨cell477, cell477_ok⟩, ⟨cell478, cell478_ok⟩, ⟨cell479, cell479_ok⟩],
  #[⟨cell480, cell480_ok⟩, ⟨cell481, cell481_ok⟩, ⟨cell482, cell482_ok⟩, ⟨cell483, cell483_ok⟩, ⟨cell484, cell484_ok⟩, ⟨cell485, cell485_ok⟩, ⟨cell486, cell486_ok⟩, ⟨cell487, cell487_ok⟩, ⟨cell488, cell488_ok⟩, ⟨cell489, cell489_ok⟩, ⟨cell490, cell490_ok⟩, ⟨cell491, cell491_ok⟩],
  #[⟨cell492, cell492_ok⟩, ⟨cell493, cell493_ok⟩, ⟨cell494, cell494_ok⟩, ⟨cell495, cell495_ok⟩, ⟨cell496, cell496_ok⟩, ⟨cell497, cell497_ok⟩, ⟨cell498, cell498_ok⟩, ⟨cell499, cell499_ok⟩, ⟨cell500, cell500_ok⟩, ⟨cell501, cell501_ok⟩, ⟨cell502, cell502_ok⟩, ⟨cell503, cell503_ok⟩],
  #[⟨cell504, cell504_ok⟩, ⟨cell505, cell505_ok⟩, ⟨cell506, cell506_ok⟩, ⟨cell507, cell507_ok⟩, ⟨cell508, cell508_ok⟩, ⟨cell509, cell509_ok⟩, ⟨cell510, cell510_ok⟩, ⟨cell511, cell511_ok⟩, ⟨cell512, cell512_ok⟩, ⟨cell513, cell513_ok⟩, ⟨cell514, cell514_ok⟩, ⟨cell515, cell515_ok⟩],
  #[⟨cell516, cell516_ok⟩, ⟨cell517, cell517_ok⟩, ⟨cell518, cell518_ok⟩, ⟨cell519, cell519_ok⟩, ⟨cell520, cell520_ok⟩, ⟨cell521, cell521_ok⟩, ⟨cell522, cell522_ok⟩, ⟨cell523, cell523_ok⟩, ⟨cell524, cell524_ok⟩, ⟨cell525, cell525_ok⟩, ⟨cell526, cell526_ok⟩, ⟨cell527, cell527_ok⟩],
  #[⟨cell528, cell528_ok⟩, ⟨cell529, cell529_ok⟩, ⟨cell530, cell530_ok⟩, ⟨cell531, cell531_ok⟩, ⟨cell532, cell532_ok⟩, ⟨cell533, cell533_ok⟩, ⟨cell534, cell534_ok⟩, ⟨cell535, cell535_ok⟩, ⟨cell536, cell536_ok⟩, ⟨cell537, cell537_ok⟩, ⟨cell538, cell538_ok⟩, ⟨cell539, cell539_ok⟩],
  #[⟨cell540, cell540_ok⟩, ⟨cell541, cell541_ok⟩, ⟨cell542, cell542_ok⟩, ⟨cell543, cell543_ok⟩, ⟨cell544, cell544_ok⟩, ⟨cell545, cell545_ok⟩, ⟨cell546, cell546_ok⟩, ⟨cell547, cell547_ok⟩, ⟨cell548, cell548_ok⟩, ⟨cell549, cell549_ok⟩, ⟨cell550, cell550_ok⟩, ⟨cell551, cell551_ok⟩],
  #[⟨cell552, cell552_ok⟩, ⟨cell553, cell553_ok⟩, ⟨cell554, cell554_ok⟩, ⟨cell555, cell555_ok⟩, ⟨cell556, cell556_ok⟩, ⟨cell557, cell557_ok⟩, ⟨cell558, cell558_ok⟩, ⟨cell559, cell559_ok⟩, ⟨cell560, cell560_ok⟩, ⟨cell561, cell561_ok⟩, ⟨cell562, cell562_ok⟩, ⟨cell563, cell563_ok⟩],
  #[⟨cell564, cell564_ok⟩, ⟨cell565, cell565_ok⟩, ⟨cell566, cell566_ok⟩, ⟨cell567, cell567_ok⟩, ⟨cell568, cell568_ok⟩, ⟨cell569, cell569_ok⟩, ⟨cell570, cell570_ok⟩, ⟨cell571, cell571_ok⟩, ⟨cell572, cell572_ok⟩, ⟨cell573, cell573_ok⟩, ⟨cell574, cell574_ok⟩, ⟨cell575, cell575_ok⟩],
  #[⟨cell576, cell576_ok⟩, ⟨cell577, cell577_ok⟩, ⟨cell578, cell578_ok⟩, ⟨cell579, cell579_ok⟩, ⟨cell580, cell580_ok⟩, ⟨cell581, cell581_ok⟩, ⟨cell582, cell582_ok⟩, ⟨cell583, cell583_ok⟩, ⟨cell584, cell584_ok⟩, ⟨cell585, cell585_ok⟩, ⟨cell586, cell586_ok⟩, ⟨cell587, cell587_ok⟩],
  #[⟨cell588, cell588_ok⟩, ⟨cell589, cell589_ok⟩, ⟨cell590, cell590_ok⟩, ⟨cell591, cell591_ok⟩, ⟨cell592, cell592_ok⟩, ⟨cell593, cell593_ok⟩, ⟨cell594, cell594_ok⟩, ⟨cell595, cell595_ok⟩, ⟨cell596, cell596_ok⟩, ⟨cell597, cell597_ok⟩, ⟨cell598, cell598_ok⟩, ⟨cell599, cell599_ok⟩],
  #[⟨cell600, cell600_ok⟩, ⟨cell601, cell601_ok⟩, ⟨cell602, cell602_ok⟩, ⟨cell603, cell603_ok⟩, ⟨cell604, cell604_ok⟩, ⟨cell605, cell605_ok⟩, ⟨cell606, cell606_ok⟩, ⟨cell607, cell607_ok⟩, ⟨cell608, cell608_ok⟩, ⟨cell609, cell609_ok⟩, ⟨cell610, cell610_ok⟩, ⟨cell611, cell611_ok⟩],
  #[⟨cell612, cell612_ok⟩, ⟨cell613, cell613_ok⟩, ⟨cell614, cell614_ok⟩, ⟨cell615, cell615_ok⟩, ⟨cell616, cell616_ok⟩, ⟨cell617, cell617_ok⟩, ⟨cell618, cell618_ok⟩, ⟨cell619, cell619_ok⟩, ⟨cell620, cell620_ok⟩, ⟨cell621, cell621_ok⟩, ⟨cell622, cell622_ok⟩, ⟨cell623, cell623_ok⟩],
  #[⟨cell624, cell624_ok⟩, ⟨cell625, cell625_ok⟩, ⟨cell626, cell626_ok⟩, ⟨cell627, cell627_ok⟩, ⟨cell628, cell628_ok⟩, ⟨cell629, cell629_ok⟩, ⟨cell630, cell630_ok⟩, ⟨cell631, cell631_ok⟩, ⟨cell632, cell632_ok⟩, ⟨cell633, cell633_ok⟩, ⟨cell634, cell634_ok⟩, ⟨cell635, cell635_ok⟩],
  #[⟨cell636, cell636_ok⟩, ⟨cell637, cell637_ok⟩, ⟨cell638, cell638_ok⟩, ⟨cell639, cell639_ok⟩, ⟨cell640, cell640_ok⟩, ⟨cell641, cell641_ok⟩, ⟨cell642, cell642_ok⟩, ⟨cell643, cell643_ok⟩, ⟨cell644, cell644_ok⟩, ⟨cell645, cell645_ok⟩, ⟨cell646, cell646_ok⟩, ⟨cell647, cell647_ok⟩],
  #[⟨cell648, cell648_ok⟩, ⟨cell649, cell649_ok⟩, ⟨cell650, cell650_ok⟩, ⟨cell651, cell651_ok⟩, ⟨cell652, cell652_ok⟩, ⟨cell653, cell653_ok⟩, ⟨cell654, cell654_ok⟩, ⟨cell655, cell655_ok⟩, ⟨cell656, cell656_ok⟩, ⟨cell657, cell657_ok⟩, ⟨cell658, cell658_ok⟩, ⟨cell659, cell659_ok⟩],
  #[⟨cell660, cell660_ok⟩, ⟨cell661, cell661_ok⟩, ⟨cell662, cell662_ok⟩, ⟨cell663, cell663_ok⟩, ⟨cell664, cell664_ok⟩, ⟨cell665, cell665_ok⟩, ⟨cell666, cell666_ok⟩, ⟨cell667, cell667_ok⟩, ⟨cell668, cell668_ok⟩, ⟨cell669, cell669_ok⟩, ⟨cell670, cell670_ok⟩, ⟨cell671, cell671_ok⟩],
  #[⟨cell672, cell672_ok⟩, ⟨cell673, cell673_ok⟩, ⟨cell674, cell674_ok⟩, ⟨cell675, cell675_ok⟩, ⟨cell676, cell676_ok⟩, ⟨cell677, cell677_ok⟩, ⟨cell678, cell678_ok⟩, ⟨cell679, cell679_ok⟩, ⟨cell680, cell680_ok⟩, ⟨cell681, cell681_ok⟩, ⟨cell682, cell682_ok⟩, ⟨cell683, cell683_ok⟩],
  #[⟨cell684, cell684_ok⟩, ⟨cell685, cell685_ok⟩, ⟨cell686, cell686_ok⟩, ⟨cell687, cell687_ok⟩, ⟨cell688, cell688_ok⟩, ⟨cell689, cell689_ok⟩, ⟨cell690, cell690_ok⟩, ⟨cell691, cell691_ok⟩, ⟨cell692, cell692_ok⟩, ⟨cell693, cell693_ok⟩, ⟨cell694, cell694_ok⟩, ⟨cell695, cell695_ok⟩],
  #[⟨cell696, cell696_ok⟩, ⟨cell697, cell697_ok⟩, ⟨cell698, cell698_ok⟩, ⟨cell699, cell699_ok⟩, ⟨cell700, cell700_ok⟩, ⟨cell701, cell701_ok⟩, ⟨cell702, cell702_ok⟩, ⟨cell703, cell703_ok⟩, ⟨cell704, cell704_ok⟩, ⟨cell705, cell705_ok⟩, ⟨cell706, cell706_ok⟩, ⟨cell707, cell707_ok⟩],
  #[⟨cell708, cell708_ok⟩, ⟨cell709, cell709_ok⟩, ⟨cell710, cell710_ok⟩, ⟨cell711, cell711_ok⟩, ⟨cell712, cell712_ok⟩, ⟨cell713, cell713_ok⟩, ⟨cell714, cell714_ok⟩, ⟨cell715, cell715_ok⟩, ⟨cell716, cell716_ok⟩, ⟨cell717, cell717_ok⟩, ⟨cell718, cell718_ok⟩, ⟨cell719, cell719_ok⟩],
  #[⟨cell720, cell720_ok⟩, ⟨cell721, cell721_ok⟩, ⟨cell722, cell722_ok⟩, ⟨cell723, cell723_ok⟩, ⟨cell724, cell724_ok⟩, ⟨cell725, cell725_ok⟩, ⟨cell726, cell726_ok⟩, ⟨cell727, cell727_ok⟩, ⟨cell728, cell728_ok⟩, ⟨cell729, cell729_ok⟩, ⟨cell730, cell730_ok⟩, ⟨cell731, cell731_ok⟩],
  #[⟨cell732, cell732_ok⟩, ⟨cell733, cell733_ok⟩, ⟨cell734, cell734_ok⟩, ⟨cell735, cell735_ok⟩, ⟨cell736, cell736_ok⟩, ⟨cell737, cell737_ok⟩, ⟨cell738, cell738_ok⟩, ⟨cell739, cell739_ok⟩, ⟨cell740, cell740_ok⟩, ⟨cell741, cell741_ok⟩, ⟨cell742, cell742_ok⟩, ⟨cell743, cell743_ok⟩],
  #[⟨cell744, cell744_ok⟩, ⟨cell745, cell745_ok⟩, ⟨cell746, cell746_ok⟩, ⟨cell747, cell747_ok⟩, ⟨cell748, cell748_ok⟩, ⟨cell749, cell749_ok⟩, ⟨cell750, cell750_ok⟩, ⟨cell751, cell751_ok⟩, ⟨cell752, cell752_ok⟩, ⟨cell753, cell753_ok⟩, ⟨cell754, cell754_ok⟩, ⟨cell755, cell755_ok⟩],
  #[⟨cell756, cell756_ok⟩, ⟨cell757, cell757_ok⟩, ⟨cell758, cell758_ok⟩, ⟨cell759, cell759_ok⟩, ⟨cell760, cell760_ok⟩, ⟨cell761, cell761_ok⟩, ⟨cell762, cell762_ok⟩, ⟨cell763, cell763_ok⟩, ⟨cell764, cell764_ok⟩, ⟨cell765, cell765_ok⟩, ⟨cell766, cell766_ok⟩, ⟨cell767, cell767_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-384
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell384, cell384_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok384 : checkRange 384 agrees 32 = true := by decide +kernel

private theorem ok416 : checkRange 416 agrees 32 = true := by decide +kernel

private theorem ok448 : checkRange 448 agrees 32 = true := by decide +kernel

private theorem ok480 : checkRange 480 agrees 32 = true := by decide +kernel

private theorem ok512 : checkRange 512 agrees 32 = true := by decide +kernel

private theorem ok544 : checkRange 544 agrees 32 = true := by decide +kernel

private theorem ok576 : checkRange 576 agrees 32 = true := by decide +kernel

private theorem ok608 : checkRange 608 agrees 32 = true := by decide +kernel

private theorem ok640 : checkRange 640 agrees 32 = true := by decide +kernel

private theorem ok672 : checkRange 672 agrees 32 = true := by decide +kernel

private theorem ok704 : checkRange 704 agrees 32 = true := by decide +kernel

private theorem ok736 : checkRange 736 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 384 agrees 384 = true :=
  (checked_append 384 agrees 192 192
    (checked_append 384 agrees 96 96
    (checked_append 384 agrees 32 64
    ok384 (checked_append 416 agrees 32 32
    ok416 ok448)) (checked_append 480 agrees 32 64
    ok480 (checked_append 512 agrees 32 32
    ok512 ok544))) (checked_append 576 agrees 96 96
    (checked_append 576 agrees 32 64
    ok576 (checked_append 608 agrees 32 32
    ok608 ok640)) (checked_append 672 agrees 32 64
    ok672 (checked_append 704 agrees 32 32
    ok704 ok736))))

theorem supply (j : Nat) (hlo : 384 ≤ j) (hhi : j < 768) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 384 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From384
end QatlibOpenQuestions.MUB6.TaoRefined
