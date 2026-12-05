module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From10368
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [10368,10752)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From10368

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_10368_10752

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell10368, cell10368_ok⟩, ⟨cell10369, cell10369_ok⟩, ⟨cell10370, cell10370_ok⟩, ⟨cell10371, cell10371_ok⟩, ⟨cell10372, cell10372_ok⟩, ⟨cell10373, cell10373_ok⟩, ⟨cell10374, cell10374_ok⟩, ⟨cell10375, cell10375_ok⟩, ⟨cell10376, cell10376_ok⟩, ⟨cell10377, cell10377_ok⟩, ⟨cell10378, cell10378_ok⟩, ⟨cell10379, cell10379_ok⟩],
  #[⟨cell10380, cell10380_ok⟩, ⟨cell10381, cell10381_ok⟩, ⟨cell10382, cell10382_ok⟩, ⟨cell10383, cell10383_ok⟩, ⟨cell10384, cell10384_ok⟩, ⟨cell10385, cell10385_ok⟩, ⟨cell10386, cell10386_ok⟩, ⟨cell10387, cell10387_ok⟩, ⟨cell10388, cell10388_ok⟩, ⟨cell10389, cell10389_ok⟩, ⟨cell10390, cell10390_ok⟩, ⟨cell10391, cell10391_ok⟩],
  #[⟨cell10392, cell10392_ok⟩, ⟨cell10393, cell10393_ok⟩, ⟨cell10394, cell10394_ok⟩, ⟨cell10395, cell10395_ok⟩, ⟨cell10396, cell10396_ok⟩, ⟨cell10397, cell10397_ok⟩, ⟨cell10398, cell10398_ok⟩, ⟨cell10399, cell10399_ok⟩, ⟨cell10400, cell10400_ok⟩, ⟨cell10401, cell10401_ok⟩, ⟨cell10402, cell10402_ok⟩, ⟨cell10403, cell10403_ok⟩],
  #[⟨cell10404, cell10404_ok⟩, ⟨cell10405, cell10405_ok⟩, ⟨cell10406, cell10406_ok⟩, ⟨cell10407, cell10407_ok⟩, ⟨cell10408, cell10408_ok⟩, ⟨cell10409, cell10409_ok⟩, ⟨cell10410, cell10410_ok⟩, ⟨cell10411, cell10411_ok⟩, ⟨cell10412, cell10412_ok⟩, ⟨cell10413, cell10413_ok⟩, ⟨cell10414, cell10414_ok⟩, ⟨cell10415, cell10415_ok⟩],
  #[⟨cell10416, cell10416_ok⟩, ⟨cell10417, cell10417_ok⟩, ⟨cell10418, cell10418_ok⟩, ⟨cell10419, cell10419_ok⟩, ⟨cell10420, cell10420_ok⟩, ⟨cell10421, cell10421_ok⟩, ⟨cell10422, cell10422_ok⟩, ⟨cell10423, cell10423_ok⟩, ⟨cell10424, cell10424_ok⟩, ⟨cell10425, cell10425_ok⟩, ⟨cell10426, cell10426_ok⟩, ⟨cell10427, cell10427_ok⟩],
  #[⟨cell10428, cell10428_ok⟩, ⟨cell10429, cell10429_ok⟩, ⟨cell10430, cell10430_ok⟩, ⟨cell10431, cell10431_ok⟩, ⟨cell10432, cell10432_ok⟩, ⟨cell10433, cell10433_ok⟩, ⟨cell10434, cell10434_ok⟩, ⟨cell10435, cell10435_ok⟩, ⟨cell10436, cell10436_ok⟩, ⟨cell10437, cell10437_ok⟩, ⟨cell10438, cell10438_ok⟩, ⟨cell10439, cell10439_ok⟩],
  #[⟨cell10440, cell10440_ok⟩, ⟨cell10441, cell10441_ok⟩, ⟨cell10442, cell10442_ok⟩, ⟨cell10443, cell10443_ok⟩, ⟨cell10444, cell10444_ok⟩, ⟨cell10445, cell10445_ok⟩, ⟨cell10446, cell10446_ok⟩, ⟨cell10447, cell10447_ok⟩, ⟨cell10448, cell10448_ok⟩, ⟨cell10449, cell10449_ok⟩, ⟨cell10450, cell10450_ok⟩, ⟨cell10451, cell10451_ok⟩],
  #[⟨cell10452, cell10452_ok⟩, ⟨cell10453, cell10453_ok⟩, ⟨cell10454, cell10454_ok⟩, ⟨cell10455, cell10455_ok⟩, ⟨cell10456, cell10456_ok⟩, ⟨cell10457, cell10457_ok⟩, ⟨cell10458, cell10458_ok⟩, ⟨cell10459, cell10459_ok⟩, ⟨cell10460, cell10460_ok⟩, ⟨cell10461, cell10461_ok⟩, ⟨cell10462, cell10462_ok⟩, ⟨cell10463, cell10463_ok⟩],
  #[⟨cell10464, cell10464_ok⟩, ⟨cell10465, cell10465_ok⟩, ⟨cell10466, cell10466_ok⟩, ⟨cell10467, cell10467_ok⟩, ⟨cell10468, cell10468_ok⟩, ⟨cell10469, cell10469_ok⟩, ⟨cell10470, cell10470_ok⟩, ⟨cell10471, cell10471_ok⟩, ⟨cell10472, cell10472_ok⟩, ⟨cell10473, cell10473_ok⟩, ⟨cell10474, cell10474_ok⟩, ⟨cell10475, cell10475_ok⟩],
  #[⟨cell10476, cell10476_ok⟩, ⟨cell10477, cell10477_ok⟩, ⟨cell10478, cell10478_ok⟩, ⟨cell10479, cell10479_ok⟩, ⟨cell10480, cell10480_ok⟩, ⟨cell10481, cell10481_ok⟩, ⟨cell10482, cell10482_ok⟩, ⟨cell10483, cell10483_ok⟩, ⟨cell10484, cell10484_ok⟩, ⟨cell10485, cell10485_ok⟩, ⟨cell10486, cell10486_ok⟩, ⟨cell10487, cell10487_ok⟩],
  #[⟨cell10488, cell10488_ok⟩, ⟨cell10489, cell10489_ok⟩, ⟨cell10490, cell10490_ok⟩, ⟨cell10491, cell10491_ok⟩, ⟨cell10492, cell10492_ok⟩, ⟨cell10493, cell10493_ok⟩, ⟨cell10494, cell10494_ok⟩, ⟨cell10495, cell10495_ok⟩, ⟨cell10496, cell10496_ok⟩, ⟨cell10497, cell10497_ok⟩, ⟨cell10498, cell10498_ok⟩, ⟨cell10499, cell10499_ok⟩],
  #[⟨cell10500, cell10500_ok⟩, ⟨cell10501, cell10501_ok⟩, ⟨cell10502, cell10502_ok⟩, ⟨cell10503, cell10503_ok⟩, ⟨cell10504, cell10504_ok⟩, ⟨cell10505, cell10505_ok⟩, ⟨cell10506, cell10506_ok⟩, ⟨cell10507, cell10507_ok⟩, ⟨cell10508, cell10508_ok⟩, ⟨cell10509, cell10509_ok⟩, ⟨cell10510, cell10510_ok⟩, ⟨cell10511, cell10511_ok⟩],
  #[⟨cell10512, cell10512_ok⟩, ⟨cell10513, cell10513_ok⟩, ⟨cell10514, cell10514_ok⟩, ⟨cell10515, cell10515_ok⟩, ⟨cell10516, cell10516_ok⟩, ⟨cell10517, cell10517_ok⟩, ⟨cell10518, cell10518_ok⟩, ⟨cell10519, cell10519_ok⟩, ⟨cell10520, cell10520_ok⟩, ⟨cell10521, cell10521_ok⟩, ⟨cell10522, cell10522_ok⟩, ⟨cell10523, cell10523_ok⟩],
  #[⟨cell10524, cell10524_ok⟩, ⟨cell10525, cell10525_ok⟩, ⟨cell10526, cell10526_ok⟩, ⟨cell10527, cell10527_ok⟩, ⟨cell10528, cell10528_ok⟩, ⟨cell10529, cell10529_ok⟩, ⟨cell10530, cell10530_ok⟩, ⟨cell10531, cell10531_ok⟩, ⟨cell10532, cell10532_ok⟩, ⟨cell10533, cell10533_ok⟩, ⟨cell10534, cell10534_ok⟩, ⟨cell10535, cell10535_ok⟩],
  #[⟨cell10536, cell10536_ok⟩, ⟨cell10537, cell10537_ok⟩, ⟨cell10538, cell10538_ok⟩, ⟨cell10539, cell10539_ok⟩, ⟨cell10540, cell10540_ok⟩, ⟨cell10541, cell10541_ok⟩, ⟨cell10542, cell10542_ok⟩, ⟨cell10543, cell10543_ok⟩, ⟨cell10544, cell10544_ok⟩, ⟨cell10545, cell10545_ok⟩, ⟨cell10546, cell10546_ok⟩, ⟨cell10547, cell10547_ok⟩],
  #[⟨cell10548, cell10548_ok⟩, ⟨cell10549, cell10549_ok⟩, ⟨cell10550, cell10550_ok⟩, ⟨cell10551, cell10551_ok⟩, ⟨cell10552, cell10552_ok⟩, ⟨cell10553, cell10553_ok⟩, ⟨cell10554, cell10554_ok⟩, ⟨cell10555, cell10555_ok⟩, ⟨cell10556, cell10556_ok⟩, ⟨cell10557, cell10557_ok⟩, ⟨cell10558, cell10558_ok⟩, ⟨cell10559, cell10559_ok⟩],
  #[⟨cell10560, cell10560_ok⟩, ⟨cell10561, cell10561_ok⟩, ⟨cell10562, cell10562_ok⟩, ⟨cell10563, cell10563_ok⟩, ⟨cell10564, cell10564_ok⟩, ⟨cell10565, cell10565_ok⟩, ⟨cell10566, cell10566_ok⟩, ⟨cell10567, cell10567_ok⟩, ⟨cell10568, cell10568_ok⟩, ⟨cell10569, cell10569_ok⟩, ⟨cell10570, cell10570_ok⟩, ⟨cell10571, cell10571_ok⟩],
  #[⟨cell10572, cell10572_ok⟩, ⟨cell10573, cell10573_ok⟩, ⟨cell10574, cell10574_ok⟩, ⟨cell10575, cell10575_ok⟩, ⟨cell10576, cell10576_ok⟩, ⟨cell10577, cell10577_ok⟩, ⟨cell10578, cell10578_ok⟩, ⟨cell10579, cell10579_ok⟩, ⟨cell10580, cell10580_ok⟩, ⟨cell10581, cell10581_ok⟩, ⟨cell10582, cell10582_ok⟩, ⟨cell10583, cell10583_ok⟩],
  #[⟨cell10584, cell10584_ok⟩, ⟨cell10585, cell10585_ok⟩, ⟨cell10586, cell10586_ok⟩, ⟨cell10587, cell10587_ok⟩, ⟨cell10588, cell10588_ok⟩, ⟨cell10589, cell10589_ok⟩, ⟨cell10590, cell10590_ok⟩, ⟨cell10591, cell10591_ok⟩, ⟨cell10592, cell10592_ok⟩, ⟨cell10593, cell10593_ok⟩, ⟨cell10594, cell10594_ok⟩, ⟨cell10595, cell10595_ok⟩],
  #[⟨cell10596, cell10596_ok⟩, ⟨cell10597, cell10597_ok⟩, ⟨cell10598, cell10598_ok⟩, ⟨cell10599, cell10599_ok⟩, ⟨cell10600, cell10600_ok⟩, ⟨cell10601, cell10601_ok⟩, ⟨cell10602, cell10602_ok⟩, ⟨cell10603, cell10603_ok⟩, ⟨cell10604, cell10604_ok⟩, ⟨cell10605, cell10605_ok⟩, ⟨cell10606, cell10606_ok⟩, ⟨cell10607, cell10607_ok⟩],
  #[⟨cell10608, cell10608_ok⟩, ⟨cell10609, cell10609_ok⟩, ⟨cell10610, cell10610_ok⟩, ⟨cell10611, cell10611_ok⟩, ⟨cell10612, cell10612_ok⟩, ⟨cell10613, cell10613_ok⟩, ⟨cell10614, cell10614_ok⟩, ⟨cell10615, cell10615_ok⟩, ⟨cell10616, cell10616_ok⟩, ⟨cell10617, cell10617_ok⟩, ⟨cell10618, cell10618_ok⟩, ⟨cell10619, cell10619_ok⟩],
  #[⟨cell10620, cell10620_ok⟩, ⟨cell10621, cell10621_ok⟩, ⟨cell10622, cell10622_ok⟩, ⟨cell10623, cell10623_ok⟩, ⟨cell10624, cell10624_ok⟩, ⟨cell10625, cell10625_ok⟩, ⟨cell10626, cell10626_ok⟩, ⟨cell10627, cell10627_ok⟩, ⟨cell10628, cell10628_ok⟩, ⟨cell10629, cell10629_ok⟩, ⟨cell10630, cell10630_ok⟩, ⟨cell10631, cell10631_ok⟩],
  #[⟨cell10632, cell10632_ok⟩, ⟨cell10633, cell10633_ok⟩, ⟨cell10634, cell10634_ok⟩, ⟨cell10635, cell10635_ok⟩, ⟨cell10636, cell10636_ok⟩, ⟨cell10637, cell10637_ok⟩, ⟨cell10638, cell10638_ok⟩, ⟨cell10639, cell10639_ok⟩, ⟨cell10640, cell10640_ok⟩, ⟨cell10641, cell10641_ok⟩, ⟨cell10642, cell10642_ok⟩, ⟨cell10643, cell10643_ok⟩],
  #[⟨cell10644, cell10644_ok⟩, ⟨cell10645, cell10645_ok⟩, ⟨cell10646, cell10646_ok⟩, ⟨cell10647, cell10647_ok⟩, ⟨cell10648, cell10648_ok⟩, ⟨cell10649, cell10649_ok⟩, ⟨cell10650, cell10650_ok⟩, ⟨cell10651, cell10651_ok⟩, ⟨cell10652, cell10652_ok⟩, ⟨cell10653, cell10653_ok⟩, ⟨cell10654, cell10654_ok⟩, ⟨cell10655, cell10655_ok⟩],
  #[⟨cell10656, cell10656_ok⟩, ⟨cell10657, cell10657_ok⟩, ⟨cell10658, cell10658_ok⟩, ⟨cell10659, cell10659_ok⟩, ⟨cell10660, cell10660_ok⟩, ⟨cell10661, cell10661_ok⟩, ⟨cell10662, cell10662_ok⟩, ⟨cell10663, cell10663_ok⟩, ⟨cell10664, cell10664_ok⟩, ⟨cell10665, cell10665_ok⟩, ⟨cell10666, cell10666_ok⟩, ⟨cell10667, cell10667_ok⟩],
  #[⟨cell10668, cell10668_ok⟩, ⟨cell10669, cell10669_ok⟩, ⟨cell10670, cell10670_ok⟩, ⟨cell10671, cell10671_ok⟩, ⟨cell10672, cell10672_ok⟩, ⟨cell10673, cell10673_ok⟩, ⟨cell10674, cell10674_ok⟩, ⟨cell10675, cell10675_ok⟩, ⟨cell10676, cell10676_ok⟩, ⟨cell10677, cell10677_ok⟩, ⟨cell10678, cell10678_ok⟩, ⟨cell10679, cell10679_ok⟩],
  #[⟨cell10680, cell10680_ok⟩, ⟨cell10681, cell10681_ok⟩, ⟨cell10682, cell10682_ok⟩, ⟨cell10683, cell10683_ok⟩, ⟨cell10684, cell10684_ok⟩, ⟨cell10685, cell10685_ok⟩, ⟨cell10686, cell10686_ok⟩, ⟨cell10687, cell10687_ok⟩, ⟨cell10688, cell10688_ok⟩, ⟨cell10689, cell10689_ok⟩, ⟨cell10690, cell10690_ok⟩, ⟨cell10691, cell10691_ok⟩],
  #[⟨cell10692, cell10692_ok⟩, ⟨cell10693, cell10693_ok⟩, ⟨cell10694, cell10694_ok⟩, ⟨cell10695, cell10695_ok⟩, ⟨cell10696, cell10696_ok⟩, ⟨cell10697, cell10697_ok⟩, ⟨cell10698, cell10698_ok⟩, ⟨cell10699, cell10699_ok⟩, ⟨cell10700, cell10700_ok⟩, ⟨cell10701, cell10701_ok⟩, ⟨cell10702, cell10702_ok⟩, ⟨cell10703, cell10703_ok⟩],
  #[⟨cell10704, cell10704_ok⟩, ⟨cell10705, cell10705_ok⟩, ⟨cell10706, cell10706_ok⟩, ⟨cell10707, cell10707_ok⟩, ⟨cell10708, cell10708_ok⟩, ⟨cell10709, cell10709_ok⟩, ⟨cell10710, cell10710_ok⟩, ⟨cell10711, cell10711_ok⟩, ⟨cell10712, cell10712_ok⟩, ⟨cell10713, cell10713_ok⟩, ⟨cell10714, cell10714_ok⟩, ⟨cell10715, cell10715_ok⟩],
  #[⟨cell10716, cell10716_ok⟩, ⟨cell10717, cell10717_ok⟩, ⟨cell10718, cell10718_ok⟩, ⟨cell10719, cell10719_ok⟩, ⟨cell10720, cell10720_ok⟩, ⟨cell10721, cell10721_ok⟩, ⟨cell10722, cell10722_ok⟩, ⟨cell10723, cell10723_ok⟩, ⟨cell10724, cell10724_ok⟩, ⟨cell10725, cell10725_ok⟩, ⟨cell10726, cell10726_ok⟩, ⟨cell10727, cell10727_ok⟩],
  #[⟨cell10728, cell10728_ok⟩, ⟨cell10729, cell10729_ok⟩, ⟨cell10730, cell10730_ok⟩, ⟨cell10731, cell10731_ok⟩, ⟨cell10732, cell10732_ok⟩, ⟨cell10733, cell10733_ok⟩, ⟨cell10734, cell10734_ok⟩, ⟨cell10735, cell10735_ok⟩, ⟨cell10736, cell10736_ok⟩, ⟨cell10737, cell10737_ok⟩, ⟨cell10738, cell10738_ok⟩, ⟨cell10739, cell10739_ok⟩],
  #[⟨cell10740, cell10740_ok⟩, ⟨cell10741, cell10741_ok⟩, ⟨cell10742, cell10742_ok⟩, ⟨cell10743, cell10743_ok⟩, ⟨cell10744, cell10744_ok⟩, ⟨cell10745, cell10745_ok⟩, ⟨cell10746, cell10746_ok⟩, ⟨cell10747, cell10747_ok⟩, ⟨cell10748, cell10748_ok⟩, ⟨cell10749, cell10749_ok⟩, ⟨cell10750, cell10750_ok⟩, ⟨cell10751, cell10751_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-10368
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell10368, cell10368_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok10368 : checkRange 10368 agrees 32 = true := by decide +kernel

private theorem ok10400 : checkRange 10400 agrees 32 = true := by decide +kernel

private theorem ok10432 : checkRange 10432 agrees 32 = true := by decide +kernel

private theorem ok10464 : checkRange 10464 agrees 32 = true := by decide +kernel

private theorem ok10496 : checkRange 10496 agrees 32 = true := by decide +kernel

private theorem ok10528 : checkRange 10528 agrees 32 = true := by decide +kernel

private theorem ok10560 : checkRange 10560 agrees 32 = true := by decide +kernel

private theorem ok10592 : checkRange 10592 agrees 32 = true := by decide +kernel

private theorem ok10624 : checkRange 10624 agrees 32 = true := by decide +kernel

private theorem ok10656 : checkRange 10656 agrees 32 = true := by decide +kernel

private theorem ok10688 : checkRange 10688 agrees 32 = true := by decide +kernel

private theorem ok10720 : checkRange 10720 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 10368 agrees 384 = true :=
  (checked_append 10368 agrees 192 192
    (checked_append 10368 agrees 96 96
    (checked_append 10368 agrees 32 64
    ok10368 (checked_append 10400 agrees 32 32
    ok10400 ok10432)) (checked_append 10464 agrees 32 64
    ok10464 (checked_append 10496 agrees 32 32
    ok10496 ok10528))) (checked_append 10560 agrees 96 96
    (checked_append 10560 agrees 32 64
    ok10560 (checked_append 10592 agrees 32 32
    ok10592 ok10624)) (checked_append 10656 agrees 32 64
    ok10656 (checked_append 10688 agrees 32 32
    ok10688 ok10720))))

theorem supply (j : Nat) (hlo : 10368 ≤ j) (hhi : j < 10752) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 10368 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From10368
end QatlibOpenQuestions.MUB6.TaoRefined
