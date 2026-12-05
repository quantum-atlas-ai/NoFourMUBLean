module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_10752_11136

def cell10752 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 23, 25], ![102, 138, 210, 282, 306], 6544985/10^8, 275903616/10^8⟩
theorem cell10752_ok : cell10752.linearCheck = true ∨ cell10752.check = true :=
  Or.inr (by decide +kernel)

def cell10753 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 24, 24], ![102, 138, 210, 294, 294], 6544985/10^8, 276505638/10^8⟩
theorem cell10753_ok : cell10753.linearCheck = true ∨ cell10753.check = true :=
  Or.inr (by decide +kernel)

def cell10754 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 24, 29], ![102, 138, 210, 294, 354], 6544985/10^8, 212269606/10^8⟩
theorem cell10754_ok : cell10754.linearCheck = true ∨ cell10754.check = true :=
  Or.inr (by decide +kernel)

def cell10755 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 25, 28], ![102, 138, 210, 306, 342], 6544985/10^8, 212687531/10^8⟩
theorem cell10755_ok : cell10755.linearCheck = true ∨ cell10755.check = true :=
  Or.inr (by decide +kernel)

def cell10756 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 25, 29], ![102, 138, 210, 306, 354], 6544985/10^8, 199842402/10^8⟩
theorem cell10756_ok : cell10756.linearCheck = true ∨ cell10756.check = true :=
  Or.inl (by decide +kernel)

def cell10757 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 26, 27], ![102, 138, 210, 318, 330], 6544985/10^8, 212979655/10^8⟩
theorem cell10757_ok : cell10757.linearCheck = true ∨ cell10757.check = true :=
  Or.inr (by decide +kernel)

def cell10758 : QuadraticCell :=
  ⟨48, ![8, 11, 17, 27, 27], ![102, 138, 210, 330, 330], 6544985/10^8, 199960080/10^8⟩
theorem cell10758_ok : cell10758.linearCheck = true ∨ cell10758.check = true :=
  Or.inl (by decide +kernel)

def cell10759 : QuadraticCell :=
  ⟨48, ![8, 11, 18, 26, 27], ![102, 138, 222, 318, 330], 6544985/10^8, 209499112/10^8⟩
theorem cell10759_ok : cell10759.linearCheck = true ∨ cell10759.check = true :=
  Or.inl (by decide +kernel)

def cell10760 : QuadraticCell :=
  ⟨48, ![8, 11, 18, 27, 27], ![102, 138, 222, 330, 330], 6544985/10^8, 196582132/10^8⟩
theorem cell10760_ok : cell10760.linearCheck = true ∨ cell10760.check = true :=
  Or.inl (by decide +kernel)

def cell10761 : QuadraticCell :=
  ⟨48, ![8, 11, 19, 26, 26], ![102, 138, 234, 318, 318], 6544985/10^8, 217931644/10^8⟩
theorem cell10761_ok : cell10761.linearCheck = true ∨ cell10761.check = true :=
  Or.inr (by decide +kernel)

def cell10762 : QuadraticCell :=
  ⟨48, ![8, 11, 19, 26, 27], ![102, 138, 234, 318, 330], 6544985/10^8, 205128632/10^8⟩
theorem cell10762_ok : cell10762.linearCheck = true ∨ cell10762.check = true :=
  Or.inl (by decide +kernel)

def cell10763 : QuadraticCell :=
  ⟨48, ![8, 11, 19, 27, 27], ![102, 138, 234, 330, 330], 6544985/10^8, 192362978/10^8⟩
theorem cell10763_ok : cell10763.linearCheck = true ∨ cell10763.check = true :=
  Or.inl (by decide +kernel)

def cell10764 : QuadraticCell :=
  ⟨48, ![8, 12, 14, 24, 24], ![102, 150, 174, 294, 294], 6544985/10^8, 286929411/10^8⟩
theorem cell10764_ok : cell10764.linearCheck = true ∨ cell10764.check = true :=
  Or.inl (by decide +kernel)

def cell10765 : QuadraticCell :=
  ⟨48, ![8, 12, 14, 24, 25], ![102, 150, 174, 294, 306], 6544985/10^8, 274129983/10^8⟩
theorem cell10765_ok : cell10765.linearCheck = true ∨ cell10765.check = true :=
  Or.inr (by decide +kernel)

def cell10766 : QuadraticCell :=
  ⟨48, ![8, 12, 15, 24, 24], ![102, 150, 186, 294, 294], 6544985/10^8, 286458103/10^8⟩
theorem cell10766_ok : cell10766.linearCheck = true ∨ cell10766.check = true :=
  Or.inl (by decide +kernel)

def cell10767 : QuadraticCell :=
  ⟨48, ![8, 12, 15, 24, 25], ![102, 150, 186, 294, 306], 6544985/10^8, 273798420/10^8⟩
theorem cell10767_ok : cell10767.linearCheck = true ∨ cell10767.check = true :=
  Or.inr (by decide +kernel)

def cell10768 : QuadraticCell :=
  ⟨48, ![8, 12, 16, 24, 24], ![102, 150, 198, 294, 294], 6544985/10^8, 284873596/10^8⟩
theorem cell10768_ok : cell10768.linearCheck = true ∨ cell10768.check = true :=
  Or.inl (by decide +kernel)

def cell10769 : QuadraticCell :=
  ⟨48, ![8, 12, 16, 24, 25], ![102, 150, 198, 294, 306], 6544985/10^8, 272380711/10^8⟩
theorem cell10769_ok : cell10769.linearCheck = true ∨ cell10769.check = true :=
  Or.inr (by decide +kernel)

def cell10770 : QuadraticCell :=
  ⟨48, ![8, 12, 16, 27, 27], ![102, 150, 198, 330, 330], 6544985/10^8, 208259429/10^8⟩
theorem cell10770_ok : cell10770.linearCheck = true ∨ cell10770.check = true :=
  Or.inl (by decide +kernel)

def cell10771 : QuadraticCell :=
  ⟨48, ![8, 12, 17, 24, 24], ![102, 150, 210, 294, 294], 6544985/10^8, 282184583/10^8⟩
theorem cell10771_ok : cell10771.linearCheck = true ∨ cell10771.check = true :=
  Or.inl (by decide +kernel)

def cell10772 : QuadraticCell :=
  ⟨48, ![8, 12, 17, 26, 27], ![102, 150, 210, 318, 330], 6544985/10^8, 219398441/10^8⟩
theorem cell10772_ok : cell10772.linearCheck = true ∨ cell10772.check = true :=
  Or.inr (by decide +kernel)

def cell10773 : QuadraticCell :=
  ⟨48, ![8, 12, 17, 27, 27], ![102, 150, 210, 330, 330], 6544985/10^8, 206466510/10^8⟩
theorem cell10773_ok : cell10773.linearCheck = true ∨ cell10773.check = true :=
  Or.inl (by decide +kernel)

def cell10774 : QuadraticCell :=
  ⟨48, ![8, 12, 18, 26, 27], ![102, 150, 222, 318, 330], 6544985/10^8, 216580692/10^8⟩
theorem cell10774_ok : cell10774.linearCheck = true ∨ cell10774.check = true :=
  Or.inr (by decide +kernel)

def cell10775 : QuadraticCell :=
  ⟨48, ![8, 12, 18, 26, 28], ![102, 150, 222, 318, 342], 6544985/10^8, 203538247/10^8⟩
theorem cell10775_ok : cell10775.linearCheck = true ∨ cell10775.check = true :=
  Or.inl (by decide +kernel)

def cell10776 : QuadraticCell :=
  ⟨48, ![8, 12, 18, 26, 29], ![102, 150, 222, 318, 354], 6544985/10^8, 190476559/10^8⟩
theorem cell10776_ok : cell10776.linearCheck = true ∨ cell10776.check = true :=
  Or.inl (by decide +kernel)

def cell10777 : QuadraticCell :=
  ⟨48, ![8, 12, 18, 27, 27], ![102, 150, 222, 330, 330], 6544985/10^8, 203791307/10^8⟩
theorem cell10777_ok : cell10777.linearCheck = true ∨ cell10777.check = true :=
  Or.inl (by decide +kernel)

def cell10778 : QuadraticCell :=
  ⟨48, ![8, 12, 18, 27, 28], ![102, 150, 222, 330, 342], 6544985/10^8, 190763718/10^8⟩
theorem cell10778_ok : cell10778.linearCheck = true ∨ cell10778.check = true :=
  Or.inl (by decide +kernel)

def cell10779 : QuadraticCell :=
  ⟨48, ![8, 12, 18, 27, 29], ![102, 150, 222, 330, 354], 6544985/10^8, 177693115/10^8⟩
theorem cell10779_ok : cell10779.linearCheck = true ∨ cell10779.check = true :=
  Or.inl (by decide +kernel)

def cell10780 : QuadraticCell :=
  ⟨48, ![8, 12, 19, 26, 27], ![102, 150, 234, 318, 330], 6544985/10^8, 212845943/10^8⟩
theorem cell10780_ok : cell10780.linearCheck = true ∨ cell10780.check = true :=
  Or.inr (by decide +kernel)

def cell10781 : QuadraticCell :=
  ⟨48, ![8, 12, 19, 26, 28], ![102, 150, 234, 318, 342], 6544985/10^8, 199887402/10^8⟩
theorem cell10781_ok : cell10781.linearCheck = true ∨ cell10781.check = true :=
  Or.inl (by decide +kernel)

def cell10782 : QuadraticCell :=
  ⟨48, ![8, 12, 19, 26, 29], ![102, 150, 234, 318, 354], 6544985/10^8, 186807507/10^8⟩
theorem cell10782_ok : cell10782.linearCheck = true ∨ cell10782.check = true :=
  Or.inl (by decide +kernel)

def cell10783 : QuadraticCell :=
  ⟨48, ![8, 12, 19, 27, 27], ![102, 150, 234, 330, 330], 6544985/10^8, 200245346/10^8⟩
theorem cell10783_ok : cell10783.linearCheck = true ∨ cell10783.check = true :=
  Or.inl (by decide +kernel)

def cell10784 : QuadraticCell :=
  ⟨48, ![8, 12, 19, 27, 28], ![102, 150, 234, 330, 342], 6544985/10^8, 187320727/10^8⟩
theorem cell10784_ok : cell10784.linearCheck = true ∨ cell10784.check = true :=
  Or.inl (by decide +kernel)

def cell10785 : QuadraticCell :=
  ⟨48, ![8, 12, 19, 27, 29], ![102, 150, 234, 330, 354], 6544985/10^8, 174246007/10^8⟩
theorem cell10785_ok : cell10785.linearCheck = true ∨ cell10785.check = true :=
  Or.inl (by decide +kernel)

def cell10786 : QuadraticCell :=
  ⟨48, ![8, 13, 14, 24, 24], ![102, 162, 174, 294, 294], 6544985/10^8, 289849496/10^8⟩
theorem cell10786_ok : cell10786.linearCheck = true ∨ cell10786.check = true :=
  Or.inl (by decide +kernel)

def cell10787 : QuadraticCell :=
  ⟨48, ![8, 13, 14, 24, 25], ![102, 162, 174, 294, 306], 6544985/10^8, 277184940/10^8⟩
theorem cell10787_ok : cell10787.linearCheck = true ∨ cell10787.check = true :=
  Or.inr (by decide +kernel)

def cell10788 : QuadraticCell :=
  ⟨48, ![8, 13, 15, 24, 24], ![102, 162, 186, 294, 294], 6544985/10^8, 289953502/10^8⟩
theorem cell10788_ok : cell10788.linearCheck = true ∨ cell10788.check = true :=
  Or.inl (by decide +kernel)

def cell10789 : QuadraticCell :=
  ⟨48, ![8, 13, 15, 24, 25], ![102, 162, 186, 294, 306], 6544985/10^8, 277453354/10^8⟩
theorem cell10789_ok : cell10789.linearCheck = true ∨ cell10789.check = true :=
  Or.inr (by decide +kernel)

def cell10790 : QuadraticCell :=
  ⟨48, ![8, 13, 16, 24, 24], ![102, 162, 198, 294, 294], 6544985/10^8, 288935824/10^8⟩
theorem cell10790_ok : cell10790.linearCheck = true ∨ cell10790.check = true :=
  Or.inl (by decide +kernel)

def cell10791 : QuadraticCell :=
  ⟨48, ![8, 13, 16, 24, 25], ![102, 162, 198, 294, 306], 6544985/10^8, 276626458/10^8⟩
theorem cell10791_ok : cell10791.linearCheck = true ∨ cell10791.check = true :=
  Or.inr (by decide +kernel)

def cell10792 : QuadraticCell :=
  ⟨48, ![8, 13, 16, 27, 27], ![102, 162, 198, 330, 330], 6544985/10^8, 213158304/10^8⟩
theorem cell10792_ok : cell10792.linearCheck = true ∨ cell10792.check = true :=
  Or.inr (by decide +kernel)

def cell10793 : QuadraticCell :=
  ⟨48, ![8, 13, 17, 24, 24], ![102, 162, 210, 294, 294], 6544985/10^8, 286802097/10^8⟩
theorem cell10793_ok : cell10793.linearCheck = true ∨ cell10793.check = true :=
  Or.inl (by decide +kernel)

def cell10794 : QuadraticCell :=
  ⟨48, ![8, 13, 17, 24, 25], ![102, 162, 210, 294, 306], 6544985/10^8, 274708631/10^8⟩
theorem cell10794_ok : cell10794.linearCheck = true ∨ cell10794.check = true :=
  Or.inr (by decide +kernel)

def cell10795 : QuadraticCell :=
  ⟨48, ![8, 13, 17, 27, 27], ![102, 162, 210, 330, 330], 6544985/10^8, 212106699/10^8⟩
theorem cell10795_ok : cell10795.linearCheck = true ∨ cell10795.check = true :=
  Or.inl (by decide +kernel)

def cell10796 : QuadraticCell :=
  ⟨48, ![8, 13, 18, 26, 28], ![102, 162, 222, 318, 342], 6544985/10^8, 209804081/10^8⟩
theorem cell10796_ok : cell10796.linearCheck = true ∨ cell10796.check = true :=
  Or.inl (by decide +kernel)

def cell10797 : QuadraticCell :=
  ⟨48, ![8, 13, 18, 26, 29], ![102, 162, 222, 318, 354], 6544985/10^8, 196723541/10^8⟩
theorem cell10797_ok : cell10797.linearCheck = true ∨ cell10797.check = true :=
  Or.inl (by decide +kernel)

def cell10798 : QuadraticCell :=
  ⟨48, ![8, 13, 18, 27, 27], ![102, 162, 222, 330, 330], 6544985/10^8, 210150466/10^8⟩
theorem cell10798_ok : cell10798.linearCheck = true ∨ cell10798.check = true :=
  Or.inl (by decide +kernel)

def cell10799 : QuadraticCell :=
  ⟨48, ![8, 13, 18, 27, 28], ![102, 162, 222, 330, 342], 6544985/10^8, 197210956/10^8⟩
theorem cell10799_ok : cell10799.linearCheck = true ∨ cell10799.check = true :=
  Or.inl (by decide +kernel)

def cell10800 : QuadraticCell :=
  ⟨48, ![8, 13, 18, 27, 29], ![102, 162, 222, 330, 354], 6544985/10^8, 184133391/10^8⟩
theorem cell10800_ok : cell10800.linearCheck = true ∨ cell10800.check = true :=
  Or.inl (by decide +kernel)

def cell10801 : QuadraticCell :=
  ⟨48, ![8, 13, 19, 26, 28], ![102, 162, 234, 318, 342], 6544985/10^8, 206849907/10^8⟩
theorem cell10801_ok : cell10801.linearCheck = true ∨ cell10801.check = true :=
  Or.inl (by decide +kernel)

def cell10802 : QuadraticCell :=
  ⟨48, ![8, 13, 19, 26, 29], ![102, 162, 234, 318, 354], 6544985/10^8, 193798484/10^8⟩
theorem cell10802_ok : cell10802.linearCheck = true ∨ cell10802.check = true :=
  Or.inl (by decide +kernel)

def cell10803 : QuadraticCell :=
  ⟨48, ![8, 13, 19, 27, 27], ![102, 162, 234, 330, 330], 6544985/10^8, 207298085/10^8⟩
theorem cell10803_ok : cell10803.linearCheck = true ∨ cell10803.check = true :=
  Or.inl (by decide +kernel)

def cell10804 : QuadraticCell :=
  ⟨48, ![8, 13, 19, 27, 28], ![102, 162, 234, 330, 342], 6544985/10^8, 194505516/10^8⟩
theorem cell10804_ok : cell10804.linearCheck = true ∨ cell10804.check = true :=
  Or.inl (by decide +kernel)

def cell10805 : QuadraticCell :=
  ⟨48, ![8, 13, 19, 27, 29], ![102, 162, 234, 330, 354], 6544985/10^8, 181477021/10^8⟩
theorem cell10805_ok : cell10805.linearCheck = true ∨ cell10805.check = true :=
  Or.inl (by decide +kernel)

def cell10806 : QuadraticCell :=
  ⟨48, ![9, 9, 9, 24, 24], ![114, 114, 114, 294, 294], 6544985/10^8, 271016603/10^8⟩
theorem cell10806_ok : cell10806.linearCheck = true ∨ cell10806.check = true :=
  Or.inr (by decide +kernel)

def cell10807 : QuadraticCell :=
  ⟨48, ![9, 9, 9, 26, 26], ![114, 114, 114, 318, 318], 6544985/10^8, 219904050/10^8⟩
theorem cell10807_ok : cell10807.linearCheck = true ∨ cell10807.check = true :=
  Or.inr (by decide +kernel)

def cell10808 : QuadraticCell :=
  ⟨48, ![9, 9, 9, 26, 27], ![114, 114, 114, 318, 330], 6544985/10^8, 208055558/10^8⟩
theorem cell10808_ok : cell10808.linearCheck = true ∨ cell10808.check = true :=
  Or.inl (by decide +kernel)

def cell10809 : QuadraticCell :=
  ⟨48, ![9, 9, 9, 27, 27], ![114, 114, 114, 330, 330], 6544985/10^8, 196363553/10^8⟩
theorem cell10809_ok : cell10809.linearCheck = true ∨ cell10809.check = true :=
  Or.inl (by decide +kernel)

def cell10810 : QuadraticCell :=
  ⟨48, ![9, 9, 10, 24, 24], ![114, 114, 126, 294, 294], 6544985/10^8, 274837018/10^8⟩
theorem cell10810_ok : cell10810.linearCheck = true ∨ cell10810.check = true :=
  Or.inr (by decide +kernel)

def cell10811 : QuadraticCell :=
  ⟨48, ![9, 9, 10, 26, 26], ![114, 114, 126, 318, 318], 6544985/10^8, 223246635/10^8⟩
theorem cell10811_ok : cell10811.linearCheck = true ∨ cell10811.check = true :=
  Or.inr (by decide +kernel)

def cell10812 : QuadraticCell :=
  ⟨48, ![9, 9, 10, 26, 27], ![114, 114, 126, 318, 330], 6544985/10^8, 211092545/10^8⟩
theorem cell10812_ok : cell10812.linearCheck = true ∨ cell10812.check = true :=
  Or.inl (by decide +kernel)

def cell10813 : QuadraticCell :=
  ⟨48, ![9, 9, 10, 27, 27], ![114, 114, 126, 330, 330], 6544985/10^8, 199055948/10^8⟩
theorem cell10813_ok : cell10813.linearCheck = true ∨ cell10813.check = true :=
  Or.inl (by decide +kernel)

def cell10814 : QuadraticCell :=
  ⟨48, ![9, 9, 11, 24, 24], ![114, 114, 138, 294, 294], 6544985/10^8, 277583492/10^8⟩
theorem cell10814_ok : cell10814.linearCheck = true ∨ cell10814.check = true :=
  Or.inr (by decide +kernel)

def cell10815 : QuadraticCell :=
  ⟨48, ![9, 9, 11, 26, 27], ![114, 114, 138, 318, 330], 6544985/10^8, 213230197/10^8⟩
theorem cell10815_ok : cell10815.linearCheck = true ∨ cell10815.check = true :=
  Or.inr (by decide +kernel)

def cell10816 : QuadraticCell :=
  ⟨48, ![9, 9, 11, 27, 27], ![114, 114, 138, 330, 330], 6544985/10^8, 200896048/10^8⟩
theorem cell10816_ok : cell10816.linearCheck = true ∨ cell10816.check = true :=
  Or.inl (by decide +kernel)

def cell10817 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 22, 24], ![114, 114, 150, 270, 294], 6544985/10^8, 304792266/10^8⟩
theorem cell10817_ok : cell10817.linearCheck = true ∨ cell10817.check = true :=
  Or.inl (by decide +kernel)

def cell10818 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 22, 25], ![114, 114, 150, 270, 306], 6544985/10^8, 291711649/10^8⟩
theorem cell10818_ok : cell10818.linearCheck = true ∨ cell10818.check = true :=
  Or.inl (by decide +kernel)

def cell10819 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 23, 24], ![114, 114, 150, 282, 294], 6544985/10^8, 292180873/10^8⟩
theorem cell10819_ok : cell10819.linearCheck = true ∨ cell10819.check = true :=
  Or.inl (by decide +kernel)

def cell10820 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 23, 25], ![114, 114, 150, 282, 306], 6544985/10^8, 279101358/10^8⟩
theorem cell10820_ok : cell10820.linearCheck = true ∨ cell10820.check = true :=
  Or.inl (by decide +kernel)

def cell10821 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 24, 24], ![114, 114, 150, 294, 294], 6544985/10^8, 279241232/10^8⟩
theorem cell10821_ok : cell10821.linearCheck = true ∨ cell10821.check = true :=
  Or.inl (by decide +kernel)

def cell10822 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 26, 27], ![114, 114, 150, 318, 330], 6544985/10^8, 214459225/10^8⟩
theorem cell10822_ok : cell10822.linearCheck = true ∨ cell10822.check = true :=
  Or.inr (by decide +kernel)

def cell10823 : QuadraticCell :=
  ⟨48, ![9, 9, 12, 27, 27], ![114, 114, 150, 330, 330], 6544985/10^8, 201875972/10^8⟩
theorem cell10823_ok : cell10823.linearCheck = true ∨ cell10823.check = true :=
  Or.inl (by decide +kernel)

def cell10824 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 22, 24], ![114, 114, 162, 270, 294], 6544985/10^8, 305087247/10^8⟩
theorem cell10824_ok : cell10824.linearCheck = true ∨ cell10824.check = true :=
  Or.inl (by decide +kernel)

def cell10825 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 22, 25], ![114, 114, 162, 270, 306], 6544985/10^8, 292019843/10^8⟩
theorem cell10825_ok : cell10825.linearCheck = true ∨ cell10825.check = true :=
  Or.inl (by decide +kernel)

def cell10826 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 23, 24], ![114, 114, 162, 282, 294], 6544985/10^8, 292639940/10^8⟩
theorem cell10826_ok : cell10826.linearCheck = true ∨ cell10826.check = true :=
  Or.inl (by decide +kernel)

def cell10827 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 23, 25], ![114, 114, 162, 282, 306], 6544985/10^8, 279581902/10^8⟩
theorem cell10827_ok : cell10827.linearCheck = true ∨ cell10827.check = true :=
  Or.inl (by decide +kernel)

def cell10828 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 24, 24], ![114, 114, 162, 294, 294], 6544985/10^8, 279801366/10^8⟩
theorem cell10828_ok : cell10828.linearCheck = true ∨ cell10828.check = true :=
  Or.inl (by decide +kernel)

def cell10829 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 26, 27], ![114, 114, 162, 318, 330], 6544985/10^8, 214774288/10^8⟩
theorem cell10829_ok : cell10829.linearCheck = true ∨ cell10829.check = true :=
  Or.inr (by decide +kernel)

def cell10830 : QuadraticCell :=
  ⟨48, ![9, 9, 13, 27, 27], ![114, 114, 162, 330, 330], 6544985/10^8, 201991521/10^8⟩
theorem cell10830_ok : cell10830.linearCheck = true ∨ cell10830.check = true :=
  Or.inl (by decide +kernel)

def cell10831 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 22, 24], ![114, 114, 174, 270, 294], 6544985/10^8, 304231082/10^8⟩
theorem cell10831_ok : cell10831.linearCheck = true ∨ cell10831.check = true :=
  Or.inl (by decide +kernel)

def cell10832 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 22, 25], ![114, 114, 174, 270, 306], 6544985/10^8, 291201955/10^8⟩
theorem cell10832_ok : cell10832.linearCheck = true ∨ cell10832.check = true :=
  Or.inl (by decide +kernel)

def cell10833 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 22, 26], ![114, 114, 174, 270, 318], 6544985/10^8, 278132375/10^8⟩
theorem cell10833_ok : cell10833.linearCheck = true ∨ cell10833.check = true :=
  Or.inl (by decide +kernel)

def cell10834 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 23, 24], ![114, 114, 174, 282, 294], 6544985/10^8, 291971598/10^8⟩
theorem cell10834_ok : cell10834.linearCheck = true ∨ cell10834.check = true :=
  Or.inl (by decide +kernel)

def cell10835 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 23, 25], ![114, 114, 174, 282, 306], 6544985/10^8, 278962339/10^8⟩
theorem cell10835_ok : cell10835.linearCheck = true ∨ cell10835.check = true :=
  Or.inl (by decide +kernel)

def cell10836 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 24, 24], ![114, 114, 174, 294, 294], 6544985/10^8, 279260905/10^8⟩
theorem cell10836_ok : cell10836.linearCheck = true ∨ cell10836.check = true :=
  Or.inl (by decide +kernel)

def cell10837 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 24, 29], ![114, 114, 174, 294, 354], 6544985/10^8, 215894358/10^8⟩
theorem cell10837_ok : cell10837.linearCheck = true ∨ cell10837.check = true :=
  Or.inr (by decide +kernel)

def cell10838 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 25, 28], ![114, 114, 174, 306, 342], 6544985/10^8, 214698452/10^8⟩
theorem cell10838_ok : cell10838.linearCheck = true ∨ cell10838.check = true :=
  Or.inr (by decide +kernel)

def cell10839 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 25, 29], ![114, 114, 174, 306, 354], 6544985/10^8, 202846662/10^8⟩
theorem cell10839_ok : cell10839.linearCheck = true ∨ cell10839.check = true :=
  Or.inl (by decide +kernel)

def cell10840 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 26, 27], ![114, 114, 174, 318, 330], 6544985/10^8, 214174019/10^8⟩
theorem cell10840_ok : cell10840.linearCheck = true ∨ cell10840.check = true :=
  Or.inr (by decide +kernel)

def cell10841 : QuadraticCell :=
  ⟨48, ![9, 9, 14, 27, 27], ![114, 114, 174, 330, 330], 6544985/10^8, 201242201/10^8⟩
theorem cell10841_ok : cell10841.linearCheck = true ∨ cell10841.check = true :=
  Or.inl (by decide +kernel)

def cell10842 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 22, 24], ![114, 114, 186, 270, 294], 6544985/10^8, 302228756/10^8⟩
theorem cell10842_ok : cell10842.linearCheck = true ∨ cell10842.check = true :=
  Or.inl (by decide +kernel)

def cell10843 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 22, 25], ![114, 114, 186, 270, 306], 6544985/10^8, 289262541/10^8⟩
theorem cell10843_ok : cell10843.linearCheck = true ∨ cell10843.check = true :=
  Or.inl (by decide +kernel)

def cell10844 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 22, 26], ![114, 114, 186, 270, 318], 6544985/10^8, 276182047/10^8⟩
theorem cell10844_ok : cell10844.linearCheck = true ∨ cell10844.check = true :=
  Or.inr (by decide +kernel)

def cell10845 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 23, 24], ![114, 114, 186, 282, 294], 6544985/10^8, 290179575/10^8⟩
theorem cell10845_ok : cell10845.linearCheck = true ∨ cell10845.check = true :=
  Or.inl (by decide +kernel)

def cell10846 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 23, 25], ![114, 114, 186, 282, 306], 6544985/10^8, 277245970/10^8⟩
theorem cell10846_ok : cell10846.linearCheck = true ∨ cell10846.check = true :=
  Or.inr (by decide +kernel)

def cell10847 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 24, 24], ![114, 114, 186, 294, 294], 6544985/10^8, 277622733/10^8⟩
theorem cell10847_ok : cell10847.linearCheck = true ∨ cell10847.check = true :=
  Or.inr (by decide +kernel)

def cell10848 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 24, 29], ![114, 114, 186, 294, 354], 6544985/10^8, 213771145/10^8⟩
theorem cell10848_ok : cell10848.linearCheck = true ∨ cell10848.check = true :=
  Or.inr (by decide +kernel)

def cell10849 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 25, 28], ![114, 114, 186, 306, 342], 6544985/10^8, 212979559/10^8⟩
theorem cell10849_ok : cell10849.linearCheck = true ∨ cell10849.check = true :=
  Or.inr (by decide +kernel)

def cell10850 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 25, 29], ![114, 114, 186, 306, 354], 6544985/10^8, 200806041/10^8⟩
theorem cell10850_ok : cell10850.linearCheck = true ∨ cell10850.check = true :=
  Or.inl (by decide +kernel)

def cell10851 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 26, 27], ![114, 114, 186, 318, 330], 6544985/10^8, 212661024/10^8⟩
theorem cell10851_ok : cell10851.linearCheck = true ∨ cell10851.check = true :=
  Or.inr (by decide +kernel)

def cell10852 : QuadraticCell :=
  ⟨48, ![9, 9, 15, 27, 27], ![114, 114, 186, 330, 330], 6544985/10^8, 199631220/10^8⟩
theorem cell10852_ok : cell10852.linearCheck = true ∨ cell10852.check = true :=
  Or.inl (by decide +kernel)

def cell10853 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 24, 24], ![114, 114, 198, 294, 294], 6544985/10^8, 274895615/10^8⟩
theorem cell10853_ok : cell10853.linearCheck = true ∨ cell10853.check = true :=
  Or.inr (by decide +kernel)

def cell10854 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 24, 29], ![114, 114, 198, 294, 354], 6544985/10^8, 210738809/10^8⟩
theorem cell10854_ok : cell10854.linearCheck = true ∨ cell10854.check = true :=
  Or.inl (by decide +kernel)

def cell10855 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 25, 28], ![114, 114, 198, 306, 342], 6544985/10^8, 210353652/10^8⟩
theorem cell10855_ok : cell10855.linearCheck = true ∨ cell10855.check = true :=
  Or.inl (by decide +kernel)

def cell10856 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 25, 29], ![114, 114, 198, 306, 354], 6544985/10^8, 197905952/10^8⟩
theorem cell10856_ok : cell10856.linearCheck = true ∨ cell10856.check = true :=
  Or.inl (by decide +kernel)

def cell10857 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 26, 27], ![114, 114, 198, 318, 330], 6544985/10^8, 210241877/10^8⟩
theorem cell10857_ok : cell10857.linearCheck = true ∨ cell10857.check = true :=
  Or.inl (by decide +kernel)

def cell10858 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 27, 27], ![114, 114, 198, 330, 330], 6544985/10^8, 197165480/10^8⟩
theorem cell10858_ok : cell10858.linearCheck = true ∨ cell10858.check = true :=
  Or.inl (by decide +kernel)

def cell10859 : QuadraticCell :=
  ⟨48, ![9, 9, 16, 38, 38], ![114, 114, 198, 462, 462], 6544985/10^8, 191960700/10^8⟩
theorem cell10859_ok : cell10859.linearCheck = true ∨ cell10859.check = true :=
  Or.inl (by decide +kernel)

def cell10860 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 24, 28], ![114, 114, 210, 294, 342], 6544985/10^8, 219428534/10^8⟩
theorem cell10860_ok : cell10860.linearCheck = true ∨ cell10860.check = true :=
  Or.inr (by decide +kernel)

def cell10861 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 24, 29], ![114, 114, 210, 294, 354], 6544985/10^8, 206810613/10^8⟩
theorem cell10861_ok : cell10861.linearCheck = true ∨ cell10861.check = true :=
  Or.inl (by decide +kernel)

def cell10862 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 25, 28], ![114, 114, 210, 306, 342], 6544985/10^8, 206832168/10^8⟩
theorem cell10862_ok : cell10862.linearCheck = true ∨ cell10862.check = true :=
  Or.inl (by decide +kernel)

def cell10863 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 25, 29], ![114, 114, 210, 306, 354], 6544985/10^8, 194158834/10^8⟩
theorem cell10863_ok : cell10863.linearCheck = true ∨ cell10863.check = true :=
  Or.inl (by decide +kernel)

def cell10864 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 26, 27], ![114, 114, 210, 318, 330], 6544985/10^8, 206927097/10^8⟩
theorem cell10864_ok : cell10864.linearCheck = true ∨ cell10864.check = true :=
  Or.inl (by decide +kernel)

def cell10865 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 27, 27], ![114, 114, 210, 330, 330], 6544985/10^8, 193855545/10^8⟩
theorem cell10865_ok : cell10865.linearCheck = true ∨ cell10865.check = true :=
  Or.inl (by decide +kernel)

def cell10866 : QuadraticCell :=
  ⟨48, ![9, 9, 17, 38, 38], ![114, 114, 210, 462, 462], 6544985/10^8, 179178104/10^8⟩
theorem cell10866_ok : cell10866.linearCheck = true ∨ cell10866.check = true :=
  Or.inl (by decide +kernel)

def cell10867 : QuadraticCell :=
  ⟨48, ![9, 9, 18, 26, 26], ![114, 114, 222, 318, 318], 6544985/10^8, 215754491/10^8⟩
theorem cell10867_ok : cell10867.linearCheck = true ∨ cell10867.check = true :=
  Or.inr (by decide +kernel)

def cell10868 : QuadraticCell :=
  ⟨48, ![9, 9, 18, 26, 27], ![114, 114, 222, 318, 330], 6544985/10^8, 202731102/10^8⟩
theorem cell10868_ok : cell10868.linearCheck = true ∨ cell10868.check = true :=
  Or.inl (by decide +kernel)

def cell10869 : QuadraticCell :=
  ⟨48, ![9, 9, 18, 27, 27], ![114, 114, 222, 330, 330], 6544985/10^8, 189715590/10^8⟩
theorem cell10869_ok : cell10869.linearCheck = true ∨ cell10869.check = true :=
  Or.inl (by decide +kernel)

def cell10870 : QuadraticCell :=
  ⟨48, ![9, 9, 18, 38, 38], ![114, 114, 222, 462, 462], 6544985/10^8, 166962318/10^8⟩
theorem cell10870_ok : cell10870.linearCheck = true ∨ cell10870.check = true :=
  Or.inl (by decide +kernel)

def cell10871 : QuadraticCell :=
  ⟨48, ![9, 9, 19, 26, 26], ![114, 114, 234, 318, 318], 6544985/10^8, 210602197/10^8⟩
theorem cell10871_ok : cell10871.linearCheck = true ∨ cell10871.check = true :=
  Or.inl (by decide +kernel)

def cell10872 : QuadraticCell :=
  ⟨48, ![9, 9, 19, 26, 27], ![114, 114, 234, 318, 330], 6544985/10^8, 197672173/10^8⟩
theorem cell10872_ok : cell10872.linearCheck = true ∨ cell10872.check = true :=
  Or.inl (by decide +kernel)

def cell10873 : QuadraticCell :=
  ⟨48, ![9, 9, 19, 27, 27], ![114, 114, 234, 330, 330], 6544985/10^8, 184763351/10^8⟩
theorem cell10873_ok : cell10873.linearCheck = true ∨ cell10873.check = true :=
  Or.inl (by decide +kernel)

def cell10874 : QuadraticCell :=
  ⟨48, ![9, 9, 19, 38, 38], ![114, 114, 234, 462, 462], 6544985/10^8, 155679564/10^8⟩
theorem cell10874_ok : cell10874.linearCheck = true ∨ cell10874.check = true :=
  Or.inl (by decide +kernel)

def cell10875 : QuadraticCell :=
  ⟨48, ![9, 10, 10, 22, 24], ![114, 126, 126, 270, 294], 6544985/10^8, 304989959/10^8⟩
theorem cell10875_ok : cell10875.linearCheck = true ∨ cell10875.check = true :=
  Or.inl (by decide +kernel)

def cell10876 : QuadraticCell :=
  ⟨48, ![9, 10, 10, 22, 25], ![114, 126, 126, 270, 306], 6544985/10^8, 291922105/10^8⟩
theorem cell10876_ok : cell10876.linearCheck = true ∨ cell10876.check = true :=
  Or.inl (by decide +kernel)

def cell10877 : QuadraticCell :=
  ⟨48, ![9, 10, 10, 23, 24], ![114, 126, 126, 282, 294], 6544985/10^8, 292234286/10^8⟩
theorem cell10877_ok : cell10877.linearCheck = true ∨ cell10877.check = true :=
  Or.inl (by decide +kernel)

def cell10878 : QuadraticCell :=
  ⟨48, ![9, 10, 10, 23, 25], ![114, 126, 126, 282, 306], 6544985/10^8, 279161358/10^8⟩
theorem cell10878_ok : cell10878.linearCheck = true ∨ cell10878.check = true :=
  Or.inl (by decide +kernel)

def cell10879 : QuadraticCell :=
  ⟨48, ![9, 10, 10, 24, 24], ![114, 126, 126, 294, 294], 6544985/10^8, 279218515/10^8⟩
theorem cell10879_ok : cell10879.linearCheck = true ∨ cell10879.check = true :=
  Or.inl (by decide +kernel)

def cell10880 : QuadraticCell :=
  ⟨48, ![9, 10, 11, 22, 24], ![114, 126, 138, 270, 294], 6544985/10^8, 308090942/10^8⟩
theorem cell10880_ok : cell10880.linearCheck = true ∨ cell10880.check = true :=
  Or.inl (by decide +kernel)

def cell10881 : QuadraticCell :=
  ⟨48, ![9, 10, 11, 22, 25], ![114, 126, 138, 270, 306], 6544985/10^8, 295010338/10^8⟩
theorem cell10881_ok : cell10881.linearCheck = true ∨ cell10881.check = true :=
  Or.inl (by decide +kernel)

def cell10882 : QuadraticCell :=
  ⟨48, ![9, 10, 11, 23, 24], ![114, 126, 138, 282, 294], 6544985/10^8, 295469172/10^8⟩
theorem cell10882_ok : cell10882.linearCheck = true ∨ cell10882.check = true :=
  Or.inl (by decide +kernel)

def cell10883 : QuadraticCell :=
  ⟨48, ![9, 10, 11, 23, 25], ![114, 126, 138, 282, 306], 6544985/10^8, 282389178/10^8⟩
theorem cell10883_ok : cell10883.linearCheck = true ∨ cell10883.check = true :=
  Or.inl (by decide +kernel)

def cell10884 : QuadraticCell :=
  ⟨48, ![9, 10, 11, 24, 24], ![114, 126, 138, 294, 294], 6544985/10^8, 282523389/10^8⟩
theorem cell10884_ok : cell10884.linearCheck = true ∨ cell10884.check = true :=
  Or.inl (by decide +kernel)

def cell10885 : QuadraticCell :=
  ⟨48, ![9, 10, 11, 24, 25], ![114, 126, 138, 294, 306], 6544985/10^8, 269444539/10^8⟩
theorem cell10885_ok : cell10885.linearCheck = true ∨ cell10885.check = true :=
  Or.inr (by decide +kernel)

def cell10886 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 22, 24], ![114, 126, 150, 270, 294], 6544985/10^8, 310046734/10^8⟩
theorem cell10886_ok : cell10886.linearCheck = true ∨ cell10886.check = true :=
  Or.inl (by decide +kernel)

def cell10887 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 22, 25], ![114, 126, 150, 270, 306], 6544985/10^8, 296977073/10^8⟩
theorem cell10887_ok : cell10887.linearCheck = true ∨ cell10887.check = true :=
  Or.inl (by decide +kernel)

def cell10888 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 23, 24], ![114, 126, 150, 282, 294], 6544985/10^8, 297583009/10^8⟩
theorem cell10888_ok : cell10888.linearCheck = true ∨ cell10888.check = true :=
  Or.inl (by decide +kernel)

def cell10889 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 23, 25], ![114, 126, 150, 282, 306], 6544985/10^8, 284521698/10^8⟩
theorem cell10889_ok : cell10889.linearCheck = true ∨ cell10889.check = true :=
  Or.inl (by decide +kernel)

def cell10890 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 24, 24], ![114, 126, 150, 294, 294], 6544985/10^8, 284733352/10^8⟩
theorem cell10890_ok : cell10890.linearCheck = true ∨ cell10890.check = true :=
  Or.inl (by decide +kernel)

def cell10891 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 24, 25], ![114, 126, 150, 294, 306], 6544985/10^8, 271678687/10^8⟩
theorem cell10891_ok : cell10891.linearCheck = true ∨ cell10891.check = true :=
  Or.inr (by decide +kernel)

def cell10892 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 26, 27], ![114, 126, 150, 318, 330], 6544985/10^8, 219721949/10^8⟩
theorem cell10892_ok : cell10892.linearCheck = true ∨ cell10892.check = true :=
  Or.inr (by decide +kernel)

def cell10893 : QuadraticCell :=
  ⟨48, ![9, 10, 12, 27, 27], ![114, 126, 150, 330, 330], 6544985/10^8, 206955460/10^8⟩
theorem cell10893_ok : cell10893.linearCheck = true ∨ cell10893.check = true :=
  Or.inl (by decide +kernel)

def cell10894 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 22, 24], ![114, 126, 162, 270, 294], 6544985/10^8, 310845680/10^8⟩
theorem cell10894_ok : cell10894.linearCheck = true ∨ cell10894.check = true :=
  Or.inl (by decide +kernel)

def cell10895 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 22, 25], ![114, 126, 162, 270, 306], 6544985/10^8, 297811083/10^8⟩
theorem cell10895_ok : cell10895.linearCheck = true ∨ cell10895.check = true :=
  Or.inl (by decide +kernel)

def cell10896 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 23, 24], ![114, 126, 162, 282, 294], 6544985/10^8, 298563689/10^8⟩
theorem cell10896_ok : cell10896.linearCheck = true ∨ cell10896.check = true :=
  Or.inl (by decide +kernel)

def cell10897 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 23, 25], ![114, 126, 162, 282, 306], 6544985/10^8, 285547239/10^8⟩
theorem cell10897_ok : cell10897.linearCheck = true ∨ cell10897.check = true :=
  Or.inl (by decide +kernel)

def cell10898 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 24, 24], ![114, 126, 162, 294, 294], 6544985/10^8, 285836276/10^8⟩
theorem cell10898_ok : cell10898.linearCheck = true ∨ cell10898.check = true :=
  Or.inl (by decide +kernel)

def cell10899 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 24, 25], ![114, 126, 162, 294, 306], 6544985/10^8, 272834390/10^8⟩
theorem cell10899_ok : cell10899.linearCheck = true ∨ cell10899.check = true :=
  Or.inr (by decide +kernel)

def cell10900 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 26, 27], ![114, 126, 162, 318, 330], 6544985/10^8, 220746750/10^8⟩
theorem cell10900_ok : cell10900.linearCheck = true ∨ cell10900.check = true :=
  Or.inr (by decide +kernel)

def cell10901 : QuadraticCell :=
  ⟨48, ![9, 10, 13, 27, 27], ![114, 126, 162, 330, 330], 6544985/10^8, 207830184/10^8⟩
theorem cell10901_ok : cell10901.linearCheck = true ∨ cell10901.check = true :=
  Or.inl (by decide +kernel)

def cell10902 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 22, 24], ![114, 126, 174, 270, 294], 6544985/10^8, 310483041/10^8⟩
theorem cell10902_ok : cell10902.linearCheck = true ∨ cell10902.check = true :=
  Or.inl (by decide +kernel)

def cell10903 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 22, 25], ![114, 126, 174, 270, 306], 6544985/10^8, 297507630/10^8⟩
theorem cell10903_ok : cell10903.linearCheck = true ∨ cell10903.check = true :=
  Or.inl (by decide +kernel)

def cell10904 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 22, 26], ![114, 126, 174, 270, 318], 6544985/10^8, 284427013/10^8⟩
theorem cell10904_ok : cell10904.linearCheck = true ∨ cell10904.check = true :=
  Or.inl (by decide +kernel)

def cell10905 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 22, 27], ![114, 126, 174, 270, 330], 6544985/10^8, 271465971/10^8⟩
theorem cell10905_ok : cell10905.linearCheck = true ∨ cell10905.check = true :=
  Or.inr (by decide +kernel)

def cell10906 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 23, 24], ![114, 126, 174, 282, 294], 6544985/10^8, 298405621/10^8⟩
theorem cell10906_ok : cell10906.linearCheck = true ∨ cell10906.check = true :=
  Or.inl (by decide +kernel)

def cell10907 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 23, 25], ![114, 126, 174, 282, 306], 6544985/10^8, 285460208/10^8⟩
theorem cell10907_ok : cell10907.linearCheck = true ∨ cell10907.check = true :=
  Or.inl (by decide +kernel)

def cell10908 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 23, 26], ![114, 126, 174, 282, 318], 6544985/10^8, 272381394/10^8⟩
theorem cell10908_ok : cell10908.linearCheck = true ∨ cell10908.check = true :=
  Or.inr (by decide +kernel)

def cell10909 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 24, 24], ![114, 126, 174, 294, 294], 6544985/10^8, 285826144/10^8⟩
theorem cell10909_ok : cell10909.linearCheck = true ∨ cell10909.check = true :=
  Or.inl (by decide +kernel)

def cell10910 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 24, 25], ![114, 126, 174, 294, 306], 6544985/10^8, 272905622/10^8⟩
theorem cell10910_ok : cell10910.linearCheck = true ∨ cell10910.check = true :=
  Or.inr (by decide +kernel)

def cell10911 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 26, 27], ![114, 126, 174, 318, 330], 6544985/10^8, 220834784/10^8⟩
theorem cell10911_ok : cell10911.linearCheck = true ∨ cell10911.check = true :=
  Or.inr (by decide +kernel)

def cell10912 : QuadraticCell :=
  ⟨48, ![9, 10, 14, 27, 27], ![114, 126, 174, 330, 330], 6544985/10^8, 207816248/10^8⟩
theorem cell10912_ok : cell10912.linearCheck = true ∨ cell10912.check = true :=
  Or.inl (by decide +kernel)

def cell10913 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 22, 24], ![114, 126, 186, 270, 294], 6544985/10^8, 308960965/10^8⟩
theorem cell10913_ok : cell10913.linearCheck = true ∨ cell10913.check = true :=
  Or.inl (by decide +kernel)

def cell10914 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 22, 25], ![114, 126, 186, 270, 306], 6544985/10^8, 296068435/10^8⟩
theorem cell10914_ok : cell10914.linearCheck = true ∨ cell10914.check = true :=
  Or.inl (by decide +kernel)

def cell10915 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 22, 26], ![114, 126, 186, 270, 318], 6544985/10^8, 283000214/10^8⟩
theorem cell10915_ok : cell10915.linearCheck = true ∨ cell10915.check = true :=
  Or.inl (by decide +kernel)

def cell10916 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 22, 27], ![114, 126, 186, 270, 330], 6544985/10^8, 269970681/10^8⟩
theorem cell10916_ok : cell10916.linearCheck = true ∨ cell10916.check = true :=
  Or.inr (by decide +kernel)

def cell10917 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 23, 24], ![114, 126, 186, 282, 294], 6544985/10^8, 297109704/10^8⟩
theorem cell10917_ok : cell10917.linearCheck = true ∨ cell10917.check = true :=
  Or.inl (by decide +kernel)

def cell10918 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 23, 25], ![114, 126, 186, 282, 306], 6544985/10^8, 284261080/10^8⟩
theorem cell10918_ok : cell10918.linearCheck = true ∨ cell10918.check = true :=
  Or.inl (by decide +kernel)

def cell10919 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 23, 26], ![114, 126, 186, 282, 318], 6544985/10^8, 271206788/10^8⟩
theorem cell10919_ok : cell10919.linearCheck = true ∨ cell10919.check = true :=
  Or.inr (by decide +kernel)

def cell10920 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 24, 24], ![114, 126, 186, 294, 294], 6544985/10^8, 284703008/10^8⟩
theorem cell10920_ok : cell10920.linearCheck = true ∨ cell10920.check = true :=
  Or.inl (by decide +kernel)

def cell10921 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 24, 25], ![114, 126, 186, 294, 306], 6544985/10^8, 271892012/10^8⟩
theorem cell10921_ok : cell10921.linearCheck = true ∨ cell10921.check = true :=
  Or.inr (by decide +kernel)

def cell10922 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 26, 27], ![114, 126, 186, 318, 330], 6544985/10^8, 219985664/10^8⟩
theorem cell10922_ok : cell10922.linearCheck = true ∨ cell10922.check = true :=
  Or.inr (by decide +kernel)

def cell10923 : QuadraticCell :=
  ⟨48, ![9, 10, 15, 27, 27], ![114, 126, 186, 330, 330], 6544985/10^8, 206913711/10^8⟩
theorem cell10923_ok : cell10923.linearCheck = true ∨ cell10923.check = true :=
  Or.inl (by decide +kernel)

def cell10924 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 22, 24], ![114, 126, 198, 270, 294], 6544985/10^8, 306288503/10^8⟩
theorem cell10924_ok : cell10924.linearCheck = true ∨ cell10924.check = true :=
  Or.inl (by decide +kernel)

def cell10925 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 22, 25], ![114, 126, 198, 270, 306], 6544985/10^8, 293501693/10^8⟩
theorem cell10925_ok : cell10925.linearCheck = true ∨ cell10925.check = true :=
  Or.inl (by decide +kernel)

def cell10926 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 23, 24], ![114, 126, 198, 282, 294], 6544985/10^8, 294683333/10^8⟩
theorem cell10926_ok : cell10926.linearCheck = true ∨ cell10926.check = true :=
  Or.inl (by decide +kernel)

def cell10927 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 23, 25], ![114, 126, 198, 282, 306], 6544985/10^8, 281956395/10^8⟩
theorem cell10927_ok : cell10927.linearCheck = true ∨ cell10927.check = true :=
  Or.inl (by decide +kernel)

def cell10928 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 24, 24], ![114, 126, 198, 294, 294], 6544985/10^8, 282473001/10^8⟩
theorem cell10928_ok : cell10928.linearCheck = true ∨ cell10928.check = true :=
  Or.inl (by decide +kernel)

def cell10929 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 24, 29], ![114, 126, 198, 294, 354], 6544985/10^8, 218198067/10^8⟩
theorem cell10929_ok : cell10929.linearCheck = true ∨ cell10929.check = true :=
  Or.inr (by decide +kernel)

def cell10930 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 25, 28], ![114, 126, 198, 306, 342], 6544985/10^8, 218148443/10^8⟩
theorem cell10930_ok : cell10930.linearCheck = true ∨ cell10930.check = true :=
  Or.inr (by decide +kernel)

def cell10931 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 25, 29], ![114, 126, 198, 306, 354], 6544985/10^8, 205512433/10^8⟩
theorem cell10931_ok : cell10931.linearCheck = true ∨ cell10931.check = true :=
  Or.inl (by decide +kernel)

def cell10932 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 26, 27], ![114, 126, 198, 318, 330], 6544985/10^8, 218203126/10^8⟩
theorem cell10932_ok : cell10932.linearCheck = true ∨ cell10932.check = true :=
  Or.inr (by decide +kernel)

def cell10933 : QuadraticCell :=
  ⟨48, ![9, 10, 16, 27, 27], ![114, 126, 198, 330, 330], 6544985/10^8, 205126454/10^8⟩
theorem cell10933_ok : cell10933.linearCheck = true ∨ cell10933.check = true :=
  Or.inl (by decide +kernel)

def cell10934 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 22, 24], ![114, 126, 210, 270, 294], 6544985/10^8, 302481669/10^8⟩
theorem cell10934_ok : cell10934.linearCheck = true ∨ cell10934.check = true :=
  Or.inl (by decide +kernel)

def cell10935 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 22, 25], ![114, 126, 210, 270, 306], 6544985/10^8, 289822117/10^8⟩
theorem cell10935_ok : cell10935.linearCheck = true ∨ cell10935.check = true :=
  Or.inl (by decide +kernel)

def cell10936 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 23, 24], ![114, 126, 210, 282, 294], 6544985/10^8, 291140440/10^8⟩
theorem cell10936_ok : cell10936.linearCheck = true ∨ cell10936.check = true :=
  Or.inl (by decide +kernel)

def cell10937 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 23, 25], ![114, 126, 210, 282, 306], 6544985/10^8, 278558792/10^8⟩
theorem cell10937_ok : cell10937.linearCheck = true ∨ cell10937.check = true :=
  Or.inl (by decide +kernel)

def cell10938 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 24, 24], ![114, 126, 210, 294, 294], 6544985/10^8, 279148360/10^8⟩
theorem cell10938_ok : cell10938.linearCheck = true ∨ cell10938.check = true :=
  Or.inl (by decide +kernel)

def cell10939 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 24, 29], ![114, 126, 210, 294, 354], 6544985/10^8, 214891837/10^8⟩
theorem cell10939_ok : cell10939.linearCheck = true ∨ cell10939.check = true :=
  Or.inr (by decide +kernel)

def cell10940 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 25, 28], ![114, 126, 210, 306, 342], 6544985/10^8, 215239289/10^8⟩
theorem cell10940_ok : cell10940.linearCheck = true ∨ cell10940.check = true :=
  Or.inr (by decide +kernel)

def cell10941 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 25, 29], ![114, 126, 210, 306, 354], 6544985/10^8, 202421758/10^8⟩
theorem cell10941_ok : cell10941.linearCheck = true ∨ cell10941.check = true :=
  Or.inl (by decide +kernel)

def cell10942 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 26, 27], ![114, 126, 210, 318, 330], 6544985/10^8, 215495016/10^8⟩
theorem cell10942_ok : cell10942.linearCheck = true ∨ cell10942.check = true :=
  Or.inr (by decide +kernel)

def cell10943 : QuadraticCell :=
  ⟨48, ![9, 10, 17, 27, 27], ![114, 126, 210, 330, 330], 6544985/10^8, 202462168/10^8⟩
theorem cell10943_ok : cell10943.linearCheck = true ∨ cell10943.check = true :=
  Or.inl (by decide +kernel)

def cell10944 : QuadraticCell :=
  ⟨48, ![9, 10, 18, 26, 27], ![114, 126, 222, 318, 330], 6544985/10^8, 211873267/10^8⟩
theorem cell10944_ok : cell10944.linearCheck = true ∨ cell10944.check = true :=
  Or.inl (by decide +kernel)

def cell10945 : QuadraticCell :=
  ⟨48, ![9, 10, 18, 27, 27], ![114, 126, 222, 330, 330], 6544985/10^8, 198932313/10^8⟩
theorem cell10945_ok : cell10945.linearCheck = true ∨ cell10945.check = true :=
  Or.inl (by decide +kernel)

def cell10946 : QuadraticCell :=
  ⟨48, ![9, 10, 19, 26, 27], ![114, 126, 234, 318, 330], 6544985/10^8, 207353866/10^8⟩
theorem cell10946_ok : cell10946.linearCheck = true ∨ cell10946.check = true :=
  Or.inl (by decide +kernel)

def cell10947 : QuadraticCell :=
  ⟨48, ![9, 10, 19, 27, 27], ![114, 126, 234, 330, 330], 6544985/10^8, 194552081/10^8⟩
theorem cell10947_ok : cell10947.linearCheck = true ∨ cell10947.check = true :=
  Or.inl (by decide +kernel)

def cell10948 : QuadraticCell :=
  ⟨48, ![9, 11, 11, 22, 24], ![114, 138, 138, 270, 294], 6544985/10^8, 311710422/10^8⟩
theorem cell10948_ok : cell10948.linearCheck = true ∨ cell10948.check = true :=
  Or.inl (by decide +kernel)

def cell10949 : QuadraticCell :=
  ⟨48, ![9, 11, 11, 22, 25], ![114, 138, 138, 270, 306], 6544985/10^8, 298640066/10^8⟩
theorem cell10949_ok : cell10949.linearCheck = true ∨ cell10949.check = true :=
  Or.inl (by decide +kernel)

def cell10950 : QuadraticCell :=
  ⟨48, ![9, 11, 11, 23, 24], ![114, 138, 138, 282, 294], 6544985/10^8, 299241358/10^8⟩
theorem cell10950_ok : cell10950.linearCheck = true ∨ cell10950.check = true :=
  Or.inl (by decide +kernel)

def cell10951 : QuadraticCell :=
  ⟨48, ![9, 11, 11, 23, 25], ![114, 138, 138, 282, 306], 6544985/10^8, 286179030/10^8⟩
theorem cell10951_ok : cell10951.linearCheck = true ∨ cell10951.check = true :=
  Or.inl (by decide +kernel)

def cell10952 : QuadraticCell :=
  ⟨48, ![9, 11, 11, 24, 24], ![114, 138, 138, 294, 294], 6544985/10^8, 286388124/10^8⟩
theorem cell10952_ok : cell10952.linearCheck = true ∨ cell10952.check = true :=
  Or.inl (by decide +kernel)

def cell10953 : QuadraticCell :=
  ⟨48, ![9, 11, 11, 24, 25], ![114, 138, 138, 294, 306], 6544985/10^8, 273332183/10^8⟩
theorem cell10953_ok : cell10953.linearCheck = true ∨ cell10953.check = true :=
  Or.inr (by decide +kernel)

def cell10954 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 22, 24], ![114, 138, 150, 270, 294], 6544985/10^8, 314184045/10^8⟩
theorem cell10954_ok : cell10954.linearCheck = true ∨ cell10954.check = true :=
  Or.inl (by decide +kernel)

def cell10955 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 22, 25], ![114, 138, 150, 270, 306], 6544985/10^8, 301146890/10^8⟩
theorem cell10955_ok : cell10955.linearCheck = true ∨ cell10955.check = true :=
  Or.inl (by decide +kernel)

def cell10956 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 23, 24], ![114, 138, 150, 282, 294], 6544985/10^8, 301891179/10^8⟩
theorem cell10956_ok : cell10956.linearCheck = true ∨ cell10956.check = true :=
  Or.inl (by decide +kernel)

def cell10957 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 23, 25], ![114, 138, 150, 282, 306], 6544985/10^8, 288871363/10^8⟩
theorem cell10957_ok : cell10957.linearCheck = true ∨ cell10957.check = true :=
  Or.inl (by decide +kernel)

def cell10958 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 24, 24], ![114, 138, 150, 294, 294], 6544985/10^8, 289155756/10^8⟩
theorem cell10958_ok : cell10958.linearCheck = true ∨ cell10958.check = true :=
  Or.inl (by decide +kernel)

def cell10959 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 24, 25], ![114, 138, 150, 294, 306], 6544985/10^8, 276149795/10^8⟩
theorem cell10959_ok : cell10959.linearCheck = true ∨ cell10959.check = true :=
  Or.inr (by decide +kernel)

def cell10960 : QuadraticCell :=
  ⟨48, ![9, 11, 12, 27, 27], ![114, 138, 150, 330, 330], 6544985/10^8, 211156992/10^8⟩
theorem cell10960_ok : cell10960.linearCheck = true ∨ cell10960.check = true :=
  Or.inl (by decide +kernel)

def cell10961 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 22, 24], ![114, 138, 162, 270, 294], 6544985/10^8, 315496781/10^8⟩
theorem cell10961_ok : cell10961.linearCheck = true ∨ cell10961.check = true :=
  Or.inl (by decide +kernel)

def cell10962 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 22, 25], ![114, 138, 162, 270, 306], 6544985/10^8, 302516204/10^8⟩
theorem cell10962_ok : cell10962.linearCheck = true ∨ cell10962.check = true :=
  Or.inl (by decide +kernel)

def cell10963 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 23, 24], ![114, 138, 162, 282, 294], 6544985/10^8, 303403128/10^8⟩
theorem cell10963_ok : cell10963.linearCheck = true ∨ cell10963.check = true :=
  Or.inl (by decide +kernel)

def cell10964 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 23, 25], ![114, 138, 162, 282, 306], 6544985/10^8, 290451094/10^8⟩
theorem cell10964_ok : cell10964.linearCheck = true ∨ cell10964.check = true :=
  Or.inl (by decide +kernel)

def cell10965 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 24, 24], ![114, 138, 162, 294, 294], 6544985/10^8, 290810750/10^8⟩
theorem cell10965_ok : cell10965.linearCheck = true ∨ cell10965.check = true :=
  Or.inl (by decide +kernel)

def cell10966 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 24, 25], ![114, 138, 162, 294, 306], 6544985/10^8, 277882260/10^8⟩
theorem cell10966_ok : cell10966.linearCheck = true ∨ cell10966.check = true :=
  Or.inl (by decide +kernel)

def cell10967 : QuadraticCell :=
  ⟨48, ![9, 11, 13, 27, 27], ![114, 138, 162, 330, 330], 6544985/10^8, 212792490/10^8⟩
theorem cell10967_ok : cell10967.linearCheck = true ∨ cell10967.check = true :=
  Or.inr (by decide +kernel)

def cell10968 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 22, 24], ![114, 138, 174, 270, 294], 6544985/10^8, 315640709/10^8⟩
theorem cell10968_ok : cell10968.linearCheck = true ∨ cell10968.check = true :=
  Or.inl (by decide +kernel)

def cell10969 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 22, 25], ![114, 138, 174, 270, 306], 6544985/10^8, 302740085/10^8⟩
theorem cell10969_ok : cell10969.linearCheck = true ∨ cell10969.check = true :=
  Or.inl (by decide +kernel)

def cell10970 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 22, 26], ![114, 138, 174, 270, 318], 6544985/10^8, 289669707/10^8⟩
theorem cell10970_ok : cell10970.linearCheck = true ∨ cell10970.check = true :=
  Or.inl (by decide +kernel)

def cell10971 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 22, 27], ![114, 138, 174, 270, 330], 6544985/10^8, 276645050/10^8⟩
theorem cell10971_ok : cell10971.linearCheck = true ∨ cell10971.check = true :=
  Or.inr (by decide +kernel)

def cell10972 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 23, 24], ![114, 138, 174, 282, 294], 6544985/10^8, 303768420/10^8⟩
theorem cell10972_ok : cell10972.linearCheck = true ∨ cell10972.check = true :=
  Or.inl (by decide +kernel)

def cell10973 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 23, 25], ![114, 138, 174, 282, 306], 6544985/10^8, 290909436/10^8⟩
theorem cell10973_ok : cell10973.linearCheck = true ∨ cell10973.check = true :=
  Or.inl (by decide +kernel)

def cell10974 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 23, 26], ![114, 138, 174, 282, 318], 6544985/10^8, 277851465/10^8⟩
theorem cell10974_ok : cell10974.linearCheck = true ∨ cell10974.check = true :=
  Or.inl (by decide +kernel)

def cell10975 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 24, 24], ![114, 138, 174, 294, 294], 6544985/10^8, 291343880/10^8⟩
theorem cell10975_ok : cell10975.linearCheck = true ∨ cell10975.check = true :=
  Or.inl (by decide +kernel)

def cell10976 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 24, 25], ![114, 138, 174, 294, 306], 6544985/10^8, 278520343/10^8⟩
theorem cell10976_ok : cell10976.linearCheck = true ∨ cell10976.check = true :=
  Or.inl (by decide +kernel)

def cell10977 : QuadraticCell :=
  ⟨48, ![9, 11, 14, 27, 27], ![114, 138, 174, 330, 330], 6544985/10^8, 213520510/10^8⟩
theorem cell10977_ok : cell10977.linearCheck = true ∨ cell10977.check = true :=
  Or.inr (by decide +kernel)

def cell10978 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 22, 24], ![114, 138, 186, 270, 294], 6544985/10^8, 314614963/10^8⟩
theorem cell10978_ok : cell10978.linearCheck = true ∨ cell10978.check = true :=
  Or.inl (by decide +kernel)

def cell10979 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 22, 25], ![114, 138, 186, 270, 306], 6544985/10^8, 301817240/10^8⟩
theorem cell10979_ok : cell10979.linearCheck = true ∨ cell10979.check = true :=
  Or.inl (by decide +kernel)

def cell10980 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 22, 26], ![114, 138, 186, 270, 318], 6544985/10^8, 288782432/10^8⟩
theorem cell10980_ok : cell10980.linearCheck = true ∨ cell10980.check = true :=
  Or.inl (by decide +kernel)

def cell10981 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 22, 27], ![114, 138, 186, 270, 330], 6544985/10^8, 275715864/10^8⟩
theorem cell10981_ok : cell10981.linearCheck = true ∨ cell10981.check = true :=
  Or.inr (by decide +kernel)

def cell10982 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 23, 24], ![114, 138, 186, 282, 294], 6544985/10^8, 302984940/10^8⟩
theorem cell10982_ok : cell10982.linearCheck = true ∨ cell10982.check = true :=
  Or.inl (by decide +kernel)

def cell10983 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 23, 25], ![114, 138, 186, 282, 306], 6544985/10^8, 290243846/10^8⟩
theorem cell10983_ok : cell10983.linearCheck = true ∨ cell10983.check = true :=
  Or.inl (by decide +kernel)

def cell10984 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 23, 26], ![114, 138, 186, 282, 318], 6544985/10^8, 277235087/10^8⟩
theorem cell10984_ok : cell10984.linearCheck = true ∨ cell10984.check = true :=
  Or.inr (by decide +kernel)

def cell10985 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 24, 24], ![114, 138, 186, 294, 294], 6544985/10^8, 290752186/10^8⟩
theorem cell10985_ok : cell10985.linearCheck = true ∨ cell10985.check = true :=
  Or.inl (by decide +kernel)

def cell10986 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 24, 25], ![114, 138, 186, 294, 306], 6544985/10^8, 278060654/10^8⟩
theorem cell10986_ok : cell10986.linearCheck = true ∨ cell10986.check = true :=
  Or.inl (by decide +kernel)

def cell10987 : QuadraticCell :=
  ⟨48, ![9, 11, 15, 27, 27], ![114, 138, 186, 330, 330], 6544985/10^8, 213337895/10^8⟩
theorem cell10987_ok : cell10987.linearCheck = true ∨ cell10987.check = true :=
  Or.inr (by decide +kernel)

def cell10988 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 22, 24], ![114, 138, 198, 270, 294], 6544985/10^8, 312425726/10^8⟩
theorem cell10988_ok : cell10988.linearCheck = true ∨ cell10988.check = true :=
  Or.inl (by decide +kernel)

def cell10989 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 22, 25], ![114, 138, 198, 270, 306], 6544985/10^8, 299753001/10^8⟩
theorem cell10989_ok : cell10989.linearCheck = true ∨ cell10989.check = true :=
  Or.inl (by decide +kernel)

def cell10990 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 23, 24], ![114, 138, 198, 282, 294], 6544985/10^8, 301057228/10^8⟩
theorem cell10990_ok : cell10990.linearCheck = true ∨ cell10990.check = true :=
  Or.inl (by decide +kernel)

def cell10991 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 23, 25], ![114, 138, 198, 282, 306], 6544985/10^8, 288458016/10^8⟩
theorem cell10991_ok : cell10991.linearCheck = true ∨ cell10991.check = true :=
  Or.inl (by decide +kernel)

def cell10992 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 24, 24], ![114, 138, 198, 294, 294], 6544985/10^8, 289038954/10^8⟩
theorem cell10992_ok : cell10992.linearCheck = true ∨ cell10992.check = true :=
  Or.inl (by decide +kernel)

def cell10993 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 24, 25], ![114, 138, 198, 294, 306], 6544985/10^8, 276505637/10^8⟩
theorem cell10993_ok : cell10993.linearCheck = true ∨ cell10993.check = true :=
  Or.inr (by decide +kernel)

def cell10994 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 25, 29], ![114, 138, 198, 306, 354], 6544985/10^8, 212269606/10^8⟩
theorem cell10994_ok : cell10994.linearCheck = true ∨ cell10994.check = true :=
  Or.inr (by decide +kernel)

def cell10995 : QuadraticCell :=
  ⟨48, ![9, 11, 16, 27, 27], ![114, 138, 198, 330, 330], 6544985/10^8, 212245437/10^8⟩
theorem cell10995_ok : cell10995.linearCheck = true ∨ cell10995.check = true :=
  Or.inr (by decide +kernel)

def cell10996 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 22, 24], ![114, 138, 210, 270, 294], 6544985/10^8, 309086271/10^8⟩
theorem cell10996_ok : cell10996.linearCheck = true ∨ cell10996.check = true :=
  Or.inl (by decide +kernel)

def cell10997 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 22, 25], ![114, 138, 210, 270, 306], 6544985/10^8, 296559359/10^8⟩
theorem cell10997_ok : cell10997.linearCheck = true ∨ cell10997.check = true :=
  Or.inl (by decide +kernel)

def cell10998 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 23, 24], ![114, 138, 210, 282, 294], 6544985/10^8, 297996508/10^8⟩
theorem cell10998_ok : cell10998.linearCheck = true ∨ cell10998.check = true :=
  Or.inl (by decide +kernel)

def cell10999 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 23, 25], ![114, 138, 210, 282, 306], 6544985/10^8, 285561892/10^8⟩
theorem cell10999_ok : cell10999.linearCheck = true ∨ cell10999.check = true :=
  Or.inl (by decide +kernel)

def cell11000 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 24, 24], ![114, 138, 210, 294, 294], 6544985/10^8, 286213737/10^8⟩
theorem cell11000_ok : cell11000.linearCheck = true ∨ cell11000.check = true :=
  Or.inl (by decide +kernel)

def cell11001 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 24, 25], ![114, 138, 210, 294, 306], 6544985/10^8, 273863572/10^8⟩
theorem cell11001_ok : cell11001.linearCheck = true ∨ cell11001.check = true :=
  Or.inr (by decide +kernel)

def cell11002 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 25, 29], ![114, 138, 210, 306, 354], 6544985/10^8, 209856069/10^8⟩
theorem cell11002_ok : cell11002.linearCheck = true ∨ cell11002.check = true :=
  Or.inl (by decide +kernel)

def cell11003 : QuadraticCell :=
  ⟨48, ![9, 11, 17, 27, 27], ![114, 138, 210, 330, 330], 6544985/10^8, 210247875/10^8⟩
theorem cell11003_ok : cell11003.linearCheck = true ∨ cell11003.check = true :=
  Or.inl (by decide +kernel)

def cell11004 : QuadraticCell :=
  ⟨48, ![9, 11, 18, 27, 27], ![114, 138, 222, 330, 330], 6544985/10^8, 207353867/10^8⟩
theorem cell11004_ok : cell11004.linearCheck = true ∨ cell11004.check = true :=
  Or.inl (by decide +kernel)

def cell11005 : QuadraticCell :=
  ⟨48, ![9, 11, 19, 26, 27], ![114, 138, 234, 318, 330], 6544985/10^8, 216239201/10^8⟩
theorem cell11005_ok : cell11005.linearCheck = true ∨ cell11005.check = true :=
  Or.inr (by decide +kernel)

def cell11006 : QuadraticCell :=
  ⟨48, ![9, 11, 19, 27, 27], ![114, 138, 234, 330, 330], 6544985/10^8, 203575971/10^8⟩
theorem cell11006_ok : cell11006.linearCheck = true ∨ cell11006.check = true :=
  Or.inl (by decide +kernel)

def cell11007 : QuadraticCell :=
  ⟨48, ![9, 12, 14, 24, 24], ![114, 150, 174, 294, 294], 6544985/10^8, 295780626/10^8⟩
theorem cell11007_ok : cell11007.linearCheck = true ∨ cell11007.check = true :=
  Or.inl (by decide +kernel)

def cell11008 : QuadraticCell :=
  ⟨48, ![9, 12, 14, 24, 25], ![114, 150, 174, 294, 306], 6544985/10^8, 283079206/10^8⟩
theorem cell11008_ok : cell11008.linearCheck = true ∨ cell11008.check = true :=
  Or.inl (by decide +kernel)

def cell11009 : QuadraticCell :=
  ⟨48, ![9, 12, 14, 25, 25], ![114, 150, 174, 306, 306], 6544985/10^8, 270413943/10^8⟩
theorem cell11009_ok : cell11009.linearCheck = true ∨ cell11009.check = true :=
  Or.inr (by decide +kernel)

def cell11010 : QuadraticCell :=
  ⟨48, ![9, 12, 15, 24, 24], ![114, 150, 186, 294, 294], 6544985/10^8, 295732840/10^8⟩
theorem cell11010_ok : cell11010.linearCheck = true ∨ cell11010.check = true :=
  Or.inl (by decide +kernel)

def cell11011 : QuadraticCell :=
  ⟨48, ![9, 12, 15, 24, 25], ![114, 150, 186, 294, 306], 6544985/10^8, 283185699/10^8⟩
theorem cell11011_ok : cell11011.linearCheck = true ∨ cell11011.check = true :=
  Or.inl (by decide +kernel)

def cell11012 : QuadraticCell :=
  ⟨48, ![9, 12, 15, 25, 25], ![114, 150, 186, 306, 306], 6544985/10^8, 270689070/10^8⟩
theorem cell11012_ok : cell11012.linearCheck = true ∨ cell11012.check = true :=
  Or.inr (by decide +kernel)

def cell11013 : QuadraticCell :=
  ⟨48, ![9, 12, 16, 24, 24], ![114, 150, 198, 294, 294], 6544985/10^8, 294552126/10^8⟩
theorem cell11013_ok : cell11013.linearCheck = true ∨ cell11013.check = true :=
  Or.inl (by decide +kernel)

def cell11014 : QuadraticCell :=
  ⟨48, ![9, 12, 16, 24, 25], ![114, 150, 198, 294, 306], 6544985/10^8, 282184582/10^8⟩
theorem cell11014_ok : cell11014.linearCheck = true ∨ cell11014.check = true :=
  Or.inl (by decide +kernel)

def cell11015 : QuadraticCell :=
  ⟨48, ![9, 12, 16, 25, 25], ![114, 150, 198, 306, 306], 6544985/10^8, 269884286/10^8⟩
theorem cell11015_ok : cell11015.linearCheck = true ∨ cell11015.check = true :=
  Or.inr (by decide +kernel)

def cell11016 : QuadraticCell :=
  ⟨48, ![9, 12, 16, 27, 27], ![114, 150, 198, 330, 330], 6544985/10^8, 218488395/10^8⟩
theorem cell11016_ok : cell11016.linearCheck = true ∨ cell11016.check = true :=
  Or.inr (by decide +kernel)

def cell11017 : QuadraticCell :=
  ⟨48, ![9, 12, 17, 24, 24], ![114, 150, 210, 294, 294], 6544985/10^8, 292245155/10^8⟩
theorem cell11017_ok : cell11017.linearCheck = true ∨ cell11017.check = true :=
  Or.inl (by decide +kernel)

def cell11018 : QuadraticCell :=
  ⟨48, ![9, 12, 17, 24, 25], ![114, 150, 210, 294, 306], 6544985/10^8, 280081269/10^8⟩
theorem cell11018_ok : cell11018.linearCheck = true ∨ cell11018.check = true :=
  Or.inl (by decide +kernel)

def cell11019 : QuadraticCell :=
  ⟨48, ![9, 12, 17, 27, 27], ![114, 150, 210, 330, 330], 6544985/10^8, 217174381/10^8⟩
theorem cell11019_ok : cell11019.linearCheck = true ∨ cell11019.check = true :=
  Or.inr (by decide +kernel)

def cell11020 : QuadraticCell :=
  ⟨48, ![9, 12, 18, 26, 28], ![114, 150, 222, 318, 342], 6544985/10^8, 214628870/10^8⟩
theorem cell11020_ok : cell11020.linearCheck = true ∨ cell11020.check = true :=
  Or.inr (by decide +kernel)

def cell11021 : QuadraticCell :=
  ⟨48, ![9, 12, 18, 26, 29], ![114, 150, 222, 318, 354], 6544985/10^8, 201550726/10^8⟩
theorem cell11021_ok : cell11021.linearCheck = true ∨ cell11021.check = true :=
  Or.inl (by decide +kernel)

def cell11022 : QuadraticCell :=
  ⟨48, ![9, 12, 18, 27, 27], ![114, 150, 222, 330, 330], 6544985/10^8, 214937537/10^8⟩
theorem cell11022_ok : cell11022.linearCheck = true ∨ cell11022.check = true :=
  Or.inr (by decide +kernel)

def cell11023 : QuadraticCell :=
  ⟨48, ![9, 12, 18, 27, 28], ![114, 150, 222, 330, 342], 6544985/10^8, 201956813/10^8⟩
theorem cell11023_ok : cell11023.linearCheck = true ∨ cell11023.check = true :=
  Or.inl (by decide +kernel)

def cell11024 : QuadraticCell :=
  ⟨48, ![9, 12, 18, 27, 29], ![114, 150, 222, 330, 354], 6544985/10^8, 188876263/10^8⟩
theorem cell11024_ok : cell11024.linearCheck = true ∨ cell11024.check = true :=
  Or.inl (by decide +kernel)

def cell11025 : QuadraticCell :=
  ⟨48, ![9, 12, 19, 26, 28], ![114, 150, 234, 318, 342], 6544985/10^8, 211379462/10^8⟩
theorem cell11025_ok : cell11025.linearCheck = true ∨ cell11025.check = true :=
  Or.inl (by decide +kernel)

def cell11026 : QuadraticCell :=
  ⟨48, ![9, 12, 19, 26, 29], ![114, 150, 234, 318, 354], 6544985/10^8, 198310336/10^8⟩
theorem cell11026_ok : cell11026.linearCheck = true ∨ cell11026.check = true :=
  Or.inl (by decide +kernel)

def cell11027 : QuadraticCell :=
  ⟨48, ![9, 12, 19, 27, 27], ![114, 150, 234, 330, 330], 6544985/10^8, 211787668/10^8⟩
theorem cell11027_ok : cell11027.linearCheck = true ∨ cell11027.check = true :=
  Or.inl (by decide +kernel)

def cell11028 : QuadraticCell :=
  ⟨48, ![9, 12, 19, 27, 28], ![114, 150, 234, 330, 342], 6544985/10^8, 198930596/10^8⟩
theorem cell11028_ok : cell11028.linearCheck = true ∨ cell11028.check = true :=
  Or.inl (by decide +kernel)

def cell11029 : QuadraticCell :=
  ⟨48, ![9, 12, 19, 27, 29], ![114, 150, 234, 330, 354], 6544985/10^8, 185875334/10^8⟩
theorem cell11029_ok : cell11029.linearCheck = true ∨ cell11029.check = true :=
  Or.inl (by decide +kernel)

def cell11030 : QuadraticCell :=
  ⟨48, ![9, 13, 14, 24, 24], ![114, 162, 174, 294, 294], 6544985/10^8, 299109981/10^8⟩
theorem cell11030_ok : cell11030.linearCheck = true ∨ cell11030.check = true :=
  Or.inl (by decide +kernel)

def cell11031 : QuadraticCell :=
  ⟨48, ![9, 13, 14, 24, 25], ![114, 162, 174, 294, 306], 6544985/10^8, 286556171/10^8⟩
theorem cell11031_ok : cell11031.linearCheck = true ∨ cell11031.check = true :=
  Or.inl (by decide +kernel)

def cell11032 : QuadraticCell :=
  ⟨48, ![9, 13, 14, 25, 25], ![114, 162, 174, 306, 306], 6544985/10^8, 274051642/10^8⟩
theorem cell11032_ok : cell11032.linearCheck = true ∨ cell11032.check = true :=
  Or.inr (by decide +kernel)

def cell11033 : QuadraticCell :=
  ⟨48, ![9, 13, 15, 24, 24], ![114, 162, 186, 294, 294], 6544985/10^8, 299614852/10^8⟩
theorem cell11033_ok : cell11033.linearCheck = true ∨ cell11033.check = true :=
  Or.inl (by decide +kernel)

def cell11034 : QuadraticCell :=
  ⟨48, ![9, 13, 15, 24, 25], ![114, 162, 186, 294, 306], 6544985/10^8, 287237336/10^8⟩
theorem cell11034_ok : cell11034.linearCheck = true ∨ cell11034.check = true :=
  Or.inl (by decide +kernel)

def cell11035 : QuadraticCell :=
  ⟨48, ![9, 13, 15, 25, 25], ![114, 162, 186, 306, 306], 6544985/10^8, 274924935/10^8⟩
theorem cell11035_ok : cell11035.linearCheck = true ∨ cell11035.check = true :=
  Or.inr (by decide +kernel)

def cell11036 : QuadraticCell :=
  ⟨48, ![9, 13, 16, 24, 24], ![114, 162, 198, 294, 294], 6544985/10^8, 298978693/10^8⟩
theorem cell11036_ok : cell11036.linearCheck = true ∨ cell11036.check = true :=
  Or.inl (by decide +kernel)

def cell11037 : QuadraticCell :=
  ⟨48, ![9, 13, 16, 24, 25], ![114, 162, 198, 294, 306], 6544985/10^8, 286802096/10^8⟩
theorem cell11037_ok : cell11037.linearCheck = true ∨ cell11037.check = true :=
  Or.inl (by decide +kernel)

def cell11038 : QuadraticCell :=
  ⟨48, ![9, 13, 16, 24, 26], ![114, 162, 198, 294, 318], 6544985/10^8, 274151645/10^8⟩
theorem cell11038_ok : cell11038.linearCheck = true ∨ cell11038.check = true :=
  Or.inr (by decide +kernel)

def cell11039 : QuadraticCell :=
  ⟨48, ![9, 13, 16, 25, 25], ![114, 162, 198, 306, 306], 6544985/10^8, 274708630/10^8⟩
theorem cell11039_ok : cell11039.linearCheck = true ∨ cell11039.check = true :=
  Or.inr (by decide +kernel)

def cell11040 : QuadraticCell :=
  ⟨48, ![9, 13, 17, 24, 24], ![114, 162, 210, 294, 294], 6544985/10^8, 297205137/10^8⟩
theorem cell11040_ok : cell11040.linearCheck = true ∨ cell11040.check = true :=
  Or.inl (by decide +kernel)

def cell11041 : QuadraticCell :=
  ⟨48, ![9, 13, 17, 24, 25], ![114, 162, 210, 294, 306], 6544985/10^8, 285252835/10^8⟩
theorem cell11041_ok : cell11041.linearCheck = true ∨ cell11041.check = true :=
  Or.inl (by decide +kernel)

def cell11042 : QuadraticCell :=
  ⟨48, ![9, 13, 17, 24, 26], ![114, 162, 210, 294, 318], 6544985/10^8, 272770633/10^8⟩
theorem cell11042_ok : cell11042.linearCheck = true ∨ cell11042.check = true :=
  Or.inr (by decide +kernel)

def cell11043 : QuadraticCell :=
  ⟨48, ![9, 13, 17, 25, 25], ![114, 162, 210, 306, 306], 6544985/10^8, 273403862/10^8⟩
theorem cell11043_ok : cell11043.linearCheck = true ∨ cell11043.check = true :=
  Or.inr (by decide +kernel)

def cell11044 : QuadraticCell :=
  ⟨48, ![9, 13, 18, 26, 29], ![114, 162, 222, 318, 354], 6544985/10^8, 208177534/10^8⟩
theorem cell11044_ok : cell11044.linearCheck = true ∨ cell11044.check = true :=
  Or.inl (by decide +kernel)

def cell11045 : QuadraticCell :=
  ⟨48, ![9, 13, 18, 27, 28], ![114, 162, 222, 330, 342], 6544985/10^8, 208768480/10^8⟩
theorem cell11045_ok : cell11045.linearCheck = true ∨ cell11045.check = true :=
  Or.inl (by decide +kernel)

def cell11046 : QuadraticCell :=
  ⟨48, ![9, 13, 18, 27, 29], ![114, 162, 222, 330, 354], 6544985/10^8, 195706065/10^8⟩
theorem cell11046_ok : cell11046.linearCheck = true ∨ cell11046.check = true :=
  Or.inl (by decide +kernel)

def cell11047 : QuadraticCell :=
  ⟨48, ![9, 13, 19, 26, 28], ![114, 162, 234, 318, 342], 6544985/10^8, 218653941/10^8⟩
theorem cell11047_ok : cell11047.linearCheck = true ∨ cell11047.check = true :=
  Or.inr (by decide +kernel)

def cell11048 : QuadraticCell :=
  ⟨48, ![9, 13, 19, 26, 29], ![114, 162, 234, 318, 354], 6544985/10^8, 205631116/10^8⟩
theorem cell11048_ok : cell11048.linearCheck = true ∨ cell11048.check = true :=
  Or.inl (by decide +kernel)

def cell11049 : QuadraticCell :=
  ⟨48, ![9, 13, 19, 27, 27], ![114, 162, 234, 330, 330], 6544985/10^8, 219145322/10^8⟩
theorem cell11049_ok : cell11049.linearCheck = true ∨ cell11049.check = true :=
  Or.inr (by decide +kernel)

def cell11050 : QuadraticCell :=
  ⟨48, ![9, 13, 19, 27, 28], ![114, 162, 234, 330, 342], 6544985/10^8, 206429363/10^8⟩
theorem cell11050_ok : cell11050.linearCheck = true ∨ cell11050.check = true :=
  Or.inl (by decide +kernel)

def cell11051 : QuadraticCell :=
  ⟨48, ![9, 13, 19, 27, 29], ![114, 162, 234, 330, 354], 6544985/10^8, 193437941/10^8⟩
theorem cell11051_ok : cell11051.linearCheck = true ∨ cell11051.check = true :=
  Or.inl (by decide +kernel)

def cell11052 : QuadraticCell :=
  ⟨48, ![10, 10, 10, 24, 24], ![126, 126, 126, 294, 294], 6544985/10^8, 284135139/10^8⟩
theorem cell11052_ok : cell11052.linearCheck = true ∨ cell11052.check = true :=
  Or.inl (by decide +kernel)

def cell11053 : QuadraticCell :=
  ⟨48, ![10, 10, 10, 24, 25], ![126, 126, 126, 294, 306], 6544985/10^8, 271055869/10^8⟩
theorem cell11053_ok : cell11053.linearCheck = true ∨ cell11053.check = true :=
  Or.inr (by decide +kernel)

def cell11054 : QuadraticCell :=
  ⟨48, ![10, 10, 10, 26, 27], ![126, 126, 126, 318, 330], 6544985/10^8, 219391370/10^8⟩
theorem cell11054_ok : cell11054.linearCheck = true ∨ cell11054.check = true :=
  Or.inr (by decide +kernel)

def cell11055 : QuadraticCell :=
  ⟨48, ![10, 10, 10, 27, 27], ![126, 126, 126, 330, 330], 6544985/10^8, 206831183/10^8⟩
theorem cell11055_ok : cell11055.linearCheck = true ∨ cell11055.check = true :=
  Or.inl (by decide +kernel)

def cell11056 : QuadraticCell :=
  ⟨48, ![10, 10, 11, 24, 24], ![126, 126, 138, 294, 294], 6544985/10^8, 287973161/10^8⟩
theorem cell11056_ok : cell11056.linearCheck = true ∨ cell11056.check = true :=
  Or.inl (by decide +kernel)

def cell11057 : QuadraticCell :=
  ⟨48, ![10, 10, 11, 24, 25], ![126, 126, 138, 294, 306], 6544985/10^8, 274915404/10^8⟩
theorem cell11057_ok : cell11057.linearCheck = true ∨ cell11057.check = true :=
  Or.inr (by decide +kernel)

def cell11058 : QuadraticCell :=
  ⟨48, ![10, 10, 11, 26, 27], ![126, 126, 138, 318, 330], 6544985/10^8, 222975747/10^8⟩
theorem cell11058_ok : cell11058.linearCheck = true ∨ cell11058.check = true :=
  Or.inr (by decide +kernel)

def cell11059 : QuadraticCell :=
  ⟨48, ![10, 10, 11, 27, 27], ![126, 126, 138, 330, 330], 6544985/10^8, 210222848/10^8⟩
theorem cell11059_ok : cell11059.linearCheck = true ∨ cell11059.check = true :=
  Or.inl (by decide +kernel)

def cell11060 : QuadraticCell :=
  ⟨48, ![10, 10, 12, 24, 24], ![126, 126, 150, 294, 294], 6544985/10^8, 290710686/10^8⟩
theorem cell11060_ok : cell11060.linearCheck = true ∨ cell11060.check = true :=
  Or.inl (by decide +kernel)

def cell11061 : QuadraticCell :=
  ⟨48, ![10, 10, 12, 24, 25], ![126, 126, 150, 294, 306], 6544985/10^8, 277701231/10^8⟩
theorem cell11061_ok : cell11061.linearCheck = true ∨ cell11061.check = true :=
  Or.inl (by decide +kernel)

def cell11062 : QuadraticCell :=
  ⟨48, ![10, 10, 12, 27, 27], ![126, 126, 150, 330, 330], 6544985/10^8, 212719116/10^8⟩
theorem cell11062_ok : cell11062.linearCheck = true ∨ cell11062.check = true :=
  Or.inr (by decide +kernel)

def cell11063 : QuadraticCell :=
  ⟨48, ![10, 10, 13, 24, 24], ![126, 126, 162, 294, 294], 6544985/10^8, 292332268/10^8⟩
theorem cell11063_ok : cell11063.linearCheck = true ∨ cell11063.check = true :=
  Or.inl (by decide +kernel)

def cell11064 : QuadraticCell :=
  ⟨48, ![10, 10, 13, 24, 25], ![126, 126, 162, 294, 306], 6544985/10^8, 279398328/10^8⟩
theorem cell11064_ok : cell11064.linearCheck = true ∨ cell11064.check = true :=
  Or.inl (by decide +kernel)

def cell11065 : QuadraticCell :=
  ⟨48, ![10, 10, 13, 27, 27], ![126, 126, 162, 330, 330], 6544985/10^8, 214309127/10^8⟩
theorem cell11065_ok : cell11065.linearCheck = true ∨ cell11065.check = true :=
  Or.inr (by decide +kernel)

def cell11066 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 22, 26], ![126, 126, 174, 270, 318], 6544985/10^8, 291173556/10^8⟩
theorem cell11066_ok : cell11066.linearCheck = true ∨ cell11066.check = true :=
  Or.inl (by decide +kernel)

def cell11067 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 22, 27], ![126, 126, 174, 270, 330], 6544985/10^8, 278152414/10^8⟩
theorem cell11067_ok : cell11067.linearCheck = true ∨ cell11067.check = true :=
  Or.inl (by decide +kernel)

def cell11068 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 23, 26], ![126, 126, 174, 282, 318], 6544985/10^8, 279338988/10^8⟩
theorem cell11068_ok : cell11068.linearCheck = true ∨ cell11068.check = true :=
  Or.inl (by decide +kernel)

def cell11069 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 24, 24], ![126, 126, 174, 294, 294], 6544985/10^8, 292828826/10^8⟩
theorem cell11069_ok : cell11069.linearCheck = true ∨ cell11069.check = true :=
  Or.inl (by decide +kernel)

def cell11070 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 24, 25], ![126, 126, 174, 294, 306], 6544985/10^8, 279997605/10^8⟩
theorem cell11070_ok : cell11070.linearCheck = true ∨ cell11070.check = true :=
  Or.inl (by decide +kernel)

def cell11071 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 26, 28], ![126, 126, 174, 318, 342], 6544985/10^8, 215187615/10^8⟩
theorem cell11071_ok : cell11071.linearCheck = true ∨ cell11071.check = true :=
  Or.inr (by decide +kernel)

def cell11072 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 26, 29], ![126, 126, 174, 318, 354], 6544985/10^8, 202805891/10^8⟩
theorem cell11072_ok : cell11072.linearCheck = true ∨ cell11072.check = true :=
  Or.inl (by decide +kernel)

def cell11073 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 27, 27], ![126, 126, 174, 330, 330], 6544985/10^8, 214985972/10^8⟩
theorem cell11073_ok : cell11073.linearCheck = true ∨ cell11073.check = true :=
  Or.inr (by decide +kernel)

def cell11074 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 27, 28], ![126, 126, 174, 330, 342], 6544985/10^8, 202129308/10^8⟩
theorem cell11074_ok : cell11074.linearCheck = true ∨ cell11074.check = true :=
  Or.inl (by decide +kernel)

def cell11075 : QuadraticCell :=
  ⟨48, ![10, 10, 14, 27, 29], ![126, 126, 174, 330, 354], 6544985/10^8, 189766494/10^8⟩
theorem cell11075_ok : cell11075.linearCheck = true ∨ cell11075.check = true :=
  Or.inl (by decide +kernel)

def cell11076 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 22, 26], ![126, 126, 186, 270, 318], 6544985/10^8, 290248040/10^8⟩
theorem cell11076_ok : cell11076.linearCheck = true ∨ cell11076.check = true :=
  Or.inl (by decide +kernel)

def cell11077 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 22, 27], ![126, 126, 186, 270, 330], 6544985/10^8, 277183424/10^8⟩
theorem cell11077_ok : cell11077.linearCheck = true ∨ cell11077.check = true :=
  Or.inr (by decide +kernel)

def cell11078 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 23, 26], ![126, 126, 186, 282, 318], 6544985/10^8, 278681285/10^8⟩
theorem cell11078_ok : cell11078.linearCheck = true ∨ cell11078.check = true :=
  Or.inl (by decide +kernel)

def cell11079 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 24, 24], ![126, 126, 186, 294, 294], 6544985/10^8, 292197586/10^8⟩
theorem cell11079_ok : cell11079.linearCheck = true ∨ cell11079.check = true :=
  Or.inl (by decide +kernel)

def cell11080 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 24, 25], ![126, 126, 186, 294, 306], 6544985/10^8, 279495861/10^8⟩
theorem cell11080_ok : cell11080.linearCheck = true ∨ cell11080.check = true :=
  Or.inl (by decide +kernel)

def cell11081 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 26, 28], ![126, 126, 186, 318, 342], 6544985/10^8, 214844649/10^8⟩
theorem cell11081_ok : cell11081.linearCheck = true ∨ cell11081.check = true :=
  Or.inr (by decide +kernel)

def cell11082 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 26, 29], ![126, 126, 186, 318, 354], 6544985/10^8, 202223079/10^8⟩
theorem cell11082_ok : cell11082.linearCheck = true ∨ cell11082.check = true :=
  Or.inl (by decide +kernel)

def cell11083 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 27, 27], ![126, 126, 186, 330, 330], 6544985/10^8, 214746709/10^8⟩
theorem cell11083_ok : cell11083.linearCheck = true ∨ cell11083.check = true :=
  Or.inr (by decide +kernel)

def cell11084 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 27, 28], ![126, 126, 186, 330, 342], 6544985/10^8, 201764147/10^8⟩
theorem cell11084_ok : cell11084.linearCheck = true ∨ cell11084.check = true :=
  Or.inl (by decide +kernel)

def cell11085 : QuadraticCell :=
  ⟨48, ![10, 10, 15, 27, 29], ![126, 126, 186, 330, 354], 6544985/10^8, 189143508/10^8⟩
theorem cell11085_ok : cell11085.linearCheck = true ∨ cell11085.check = true :=
  Or.inl (by decide +kernel)

def cell11086 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 22, 26], ![126, 126, 198, 270, 318], 6544985/10^8, 288203393/10^8⟩
theorem cell11086_ok : cell11086.linearCheck = true ∨ cell11086.check = true :=
  Or.inl (by decide +kernel)

def cell11087 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 22, 27], ![126, 126, 198, 270, 330], 6544985/10^8, 275122860/10^8⟩
theorem cell11087_ok : cell11087.linearCheck = true ∨ cell11087.check = true :=
  Or.inr (by decide +kernel)

def cell11088 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 23, 26], ![126, 126, 198, 282, 318], 6544985/10^8, 276927519/10^8⟩
theorem cell11088_ok : cell11088.linearCheck = true ∨ cell11088.check = true :=
  Or.inr (by decide +kernel)

def cell11089 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 24, 24], ![126, 126, 198, 294, 294], 6544985/10^8, 290442075/10^8⟩
theorem cell11089_ok : cell11089.linearCheck = true ∨ cell11089.check = true :=
  Or.inl (by decide +kernel)

def cell11090 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 24, 25], ![126, 126, 198, 294, 306], 6544985/10^8, 277895776/10^8⟩
theorem cell11090_ok : cell11090.linearCheck = true ∨ cell11090.check = true :=
  Or.inl (by decide +kernel)

def cell11091 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 25, 29], ![126, 126, 198, 306, 354], 6544985/10^8, 213649619/10^8⟩
theorem cell11091_ok : cell11091.linearCheck = true ∨ cell11091.check = true :=
  Or.inr (by decide +kernel)

def cell11092 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 26, 28], ![126, 126, 198, 318, 342], 6544985/10^8, 213586308/10^8⟩
theorem cell11092_ok : cell11092.linearCheck = true ∨ cell11092.check = true :=
  Or.inr (by decide +kernel)

def cell11093 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 26, 29], ![126, 126, 198, 318, 354], 6544985/10^8, 200774487/10^8⟩
theorem cell11093_ok : cell11093.linearCheck = true ∨ cell11093.check = true :=
  Or.inl (by decide +kernel)

def cell11094 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 27, 27], ![126, 126, 198, 330, 330], 6544985/10^8, 213592376/10^8⟩
theorem cell11094_ok : cell11094.linearCheck = true ∨ cell11094.check = true :=
  Or.inr (by decide +kernel)

def cell11095 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 27, 28], ![126, 126, 198, 330, 342], 6544985/10^8, 200535097/10^8⟩
theorem cell11095_ok : cell11095.linearCheck = true ∨ cell11095.check = true :=
  Or.inl (by decide +kernel)

def cell11096 : QuadraticCell :=
  ⟨48, ![10, 10, 16, 27, 29], ![126, 126, 198, 330, 354], 6544985/10^8, 187712957/10^8⟩
theorem cell11096_ok : cell11096.linearCheck = true ∨ cell11096.check = true :=
  Or.inl (by decide +kernel)

def cell11097 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 22, 26], ![126, 126, 210, 270, 318], 6544985/10^8, 285051029/10^8⟩
theorem cell11097_ok : cell11097.linearCheck = true ∨ cell11097.check = true :=
  Or.inl (by decide +kernel)

def cell11098 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 22, 27], ![126, 126, 210, 270, 330], 6544985/10^8, 271981711/10^8⟩
theorem cell11098_ok : cell11098.linearCheck = true ∨ cell11098.check = true :=
  Or.inr (by decide +kernel)

def cell11099 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 23, 26], ![126, 126, 210, 282, 318], 6544985/10^8, 274087067/10^8⟩
theorem cell11099_ok : cell11099.linearCheck = true ∨ cell11099.check = true :=
  Or.inr (by decide +kernel)

def cell11100 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 24, 24], ![126, 126, 210, 294, 294], 6544985/10^8, 287572131/10^8⟩
theorem cell11100_ok : cell11100.linearCheck = true ∨ cell11100.check = true :=
  Or.inl (by decide +kernel)

def cell11101 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 24, 25], ![126, 126, 210, 294, 306], 6544985/10^8, 275205917/10^8⟩
theorem cell11101_ok : cell11101.linearCheck = true ∨ cell11101.check = true :=
  Or.inr (by decide +kernel)

def cell11102 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 25, 29], ![126, 126, 210, 306, 354], 6544985/10^8, 211172180/10^8⟩
theorem cell11102_ok : cell11102.linearCheck = true ∨ cell11102.check = true :=
  Or.inl (by decide +kernel)

def cell11103 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 26, 28], ![126, 126, 210, 318, 342], 6544985/10^8, 211418062/10^8⟩
theorem cell11103_ok : cell11103.linearCheck = true ∨ cell11103.check = true :=
  Or.inl (by decide +kernel)

def cell11104 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 26, 29], ![126, 126, 210, 318, 354], 6544985/10^8, 198466322/10^8⟩
theorem cell11104_ok : cell11104.linearCheck = true ∨ cell11104.check = true :=
  Or.inl (by decide +kernel)

def cell11105 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 27, 27], ![126, 126, 210, 330, 330], 6544985/10^8, 211527993/10^8⟩
theorem cell11105_ok : cell11105.linearCheck = true ∨ cell11105.check = true :=
  Or.inl (by decide +kernel)

def cell11106 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 27, 28], ![126, 126, 210, 330, 342], 6544985/10^8, 198447426/10^8⟩
theorem cell11106_ok : cell11106.linearCheck = true ∨ cell11106.check = true :=
  Or.inl (by decide +kernel)

def cell11107 : QuadraticCell :=
  ⟨48, ![10, 10, 17, 27, 29], ![126, 126, 210, 330, 354], 6544985/10^8, 185481022/10^8⟩
theorem cell11107_ok : cell11107.linearCheck = true ∨ cell11107.check = true :=
  Or.inl (by decide +kernel)

def cell11108 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 24, 24], ![126, 126, 222, 294, 294], 6544985/10^8, 283603963/10^8⟩
theorem cell11108_ok : cell11108.linearCheck = true ∨ cell11108.check = true :=
  Or.inl (by decide +kernel)

def cell11109 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 24, 29], ![126, 126, 222, 294, 354], 6544985/10^8, 219785517/10^8⟩
theorem cell11109_ok : cell11109.linearCheck = true ∨ cell11109.check = true :=
  Or.inr (by decide +kernel)

def cell11110 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 25, 29], ![126, 126, 222, 306, 354], 6544985/10^8, 207795825/10^8⟩
theorem cell11110_ok : cell11110.linearCheck = true ∨ cell11110.check = true :=
  Or.inl (by decide +kernel)

def cell11111 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 26, 28], ![126, 126, 222, 318, 342], 6544985/10^8, 208349342/10^8⟩
theorem cell11111_ok : cell11111.linearCheck = true ∨ cell11111.check = true :=
  Or.inl (by decide +kernel)

def cell11112 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 26, 29], ![126, 126, 222, 318, 354], 6544985/10^8, 195308472/10^8⟩
theorem cell11112_ok : cell11112.linearCheck = true ∨ cell11112.check = true :=
  Or.inl (by decide +kernel)

def cell11113 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 27, 27], ![126, 126, 222, 330, 330], 6544985/10^8, 208562534/10^8⟩
theorem cell11113_ok : cell11113.linearCheck = true ∨ cell11113.check = true :=
  Or.inl (by decide +kernel)

def cell11114 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 27, 28], ![126, 126, 222, 330, 342], 6544985/10^8, 195510073/10^8⟩
theorem cell11114_ok : cell11114.linearCheck = true ∨ cell11114.check = true :=
  Or.inl (by decide +kernel)

def cell11115 : QuadraticCell :=
  ⟨48, ![10, 10, 18, 27, 29], ![126, 126, 222, 330, 354], 6544985/10^8, 182457349/10^8⟩
theorem cell11115_ok : cell11115.linearCheck = true ∨ cell11115.check = true :=
  Or.inl (by decide +kernel)

def cell11116 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 24, 24], ![126, 126, 234, 294, 294], 6544985/10^8, 278560246/10^8⟩
theorem cell11116_ok : cell11116.linearCheck = true ∨ cell11116.check = true :=
  Or.inl (by decide +kernel)

def cell11117 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 24, 29], ![126, 126, 234, 294, 354], 6544985/10^8, 215200377/10^8⟩
theorem cell11117_ok : cell11117.linearCheck = true ∨ cell11117.check = true :=
  Or.inr (by decide +kernel)

def cell11118 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 25, 28], ![126, 126, 234, 306, 342], 6544985/10^8, 216606202/10^8⟩
theorem cell11118_ok : cell11118.linearCheck = true ∨ cell11118.check = true :=
  Or.inr (by decide +kernel)

def cell11119 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 25, 29], ![126, 126, 234, 306, 354], 6544985/10^8, 203535279/10^8⟩
theorem cell11119_ok : cell11119.linearCheck = true ∨ cell11119.check = true :=
  Or.inl (by decide +kernel)

def cell11120 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 26, 27], ![126, 126, 234, 318, 330], 6544985/10^8, 217391741/10^8⟩
theorem cell11120_ok : cell11120.linearCheck = true ∨ cell11120.check = true :=
  Or.inr (by decide +kernel)

def cell11121 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 26, 28], ![126, 126, 234, 318, 342], 6544985/10^8, 204393507/10^8⟩
theorem cell11121_ok : cell11121.linearCheck = true ∨ cell11121.check = true :=
  Or.inl (by decide +kernel)

def cell11122 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 26, 29], ![126, 126, 234, 318, 354], 6544985/10^8, 191314468/10^8⟩
theorem cell11122_ok : cell11122.linearCheck = true ∨ cell11122.check = true :=
  Or.inl (by decide +kernel)

def cell11123 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 27, 27], ![126, 126, 234, 330, 330], 6544985/10^8, 204708901/10^8⟩
theorem cell11123_ok : cell11123.linearCheck = true ∨ cell11123.check = true :=
  Or.inl (by decide +kernel)

def cell11124 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 27, 28], ![126, 126, 234, 330, 342], 6544985/10^8, 191735621/10^8⟩
theorem cell11124_ok : cell11124.linearCheck = true ∨ cell11124.check = true :=
  Or.inl (by decide +kernel)

def cell11125 : QuadraticCell :=
  ⟨48, ![10, 10, 19, 27, 29], ![126, 126, 234, 330, 354], 6544985/10^8, 178655013/10^8⟩
theorem cell11125_ok : cell11125.linearCheck = true ∨ cell11125.check = true :=
  Or.inl (by decide +kernel)

def cell11126 : QuadraticCell :=
  ⟨48, ![10, 10, 20, 26, 27], ![126, 126, 246, 318, 330], 6544985/10^8, 212458624/10^8⟩
theorem cell11126_ok : cell11126.linearCheck = true ∨ cell11126.check = true :=
  Or.inr (by decide +kernel)

def cell11127 : QuadraticCell :=
  ⟨48, ![10, 10, 20, 27, 27], ![126, 126, 246, 330, 330], 6544985/10^8, 199983882/10^8⟩
theorem cell11127_ok : cell11127.linearCheck = true ∨ cell11127.check = true :=
  Or.inl (by decide +kernel)

def cell11128 : QuadraticCell :=
  ⟨48, ![10, 10, 21, 26, 27], ![126, 126, 258, 318, 330], 6544985/10^8, 206634081/10^8⟩
theorem cell11128_ok : cell11128.linearCheck = true ∨ cell11128.check = true :=
  Or.inl (by decide +kernel)

def cell11129 : QuadraticCell :=
  ⟨48, ![10, 10, 21, 27, 27], ![126, 126, 258, 330, 330], 6544985/10^8, 194408090/10^8⟩
theorem cell11129_ok : cell11129.linearCheck = true ∨ cell11129.check = true :=
  Or.inl (by decide +kernel)

def cell11130 : QuadraticCell :=
  ⟨48, ![10, 11, 11, 24, 24], ![126, 138, 138, 294, 294], 6544985/10^8, 292346561/10^8⟩
theorem cell11130_ok : cell11130.linearCheck = true ∨ cell11130.check = true :=
  Or.inl (by decide +kernel)

def cell11131 : QuadraticCell :=
  ⟨48, ![10, 11, 11, 24, 25], ![126, 138, 138, 294, 306], 6544985/10^8, 279334710/10^8⟩
theorem cell11131_ok : cell11131.linearCheck = true ∨ cell11131.check = true :=
  Or.inl (by decide +kernel)

def cell11132 : QuadraticCell :=
  ⟨48, ![10, 11, 11, 27, 27], ![126, 138, 138, 330, 330], 6544985/10^8, 214360349/10^8⟩
theorem cell11132_ok : cell11132.linearCheck = true ∨ cell11132.check = true :=
  Or.inr (by decide +kernel)

def cell11133 : QuadraticCell :=
  ⟨48, ![10, 11, 12, 24, 24], ![126, 138, 150, 294, 294], 6544985/10^8, 295617913/10^8⟩
theorem cell11133_ok : cell11133.linearCheck = true ∨ cell11133.check = true :=
  Or.inl (by decide +kernel)

def cell11134 : QuadraticCell :=
  ⟨48, ![10, 11, 12, 24, 25], ![126, 138, 150, 294, 306], 6544985/10^8, 282677647/10^8⟩
theorem cell11134_ok : cell11134.linearCheck = true ∨ cell11134.check = true :=
  Or.inl (by decide +kernel)

def cell11135 : QuadraticCell :=
  ⟨48, ![10, 11, 12, 24, 26], ![126, 138, 150, 294, 318], 6544985/10^8, 269599514/10^8⟩
theorem cell11135_ok : cell11135.linearCheck = true ∨ cell11135.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell10752, cell10753, cell10754, cell10755, cell10756, cell10757, cell10758, cell10759, cell10760, cell10761, cell10762, cell10763]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10752_ok
  · exact cell10753_ok
  · exact cell10754_ok
  · exact cell10755_ok
  · exact cell10756_ok
  · exact cell10757_ok
  · exact cell10758_ok
  · exact cell10759_ok
  · exact cell10760_ok
  · exact cell10761_ok
  · exact cell10762_ok
  · exact cell10763_ok

def part1 : List QuadraticCell := [cell10764, cell10765, cell10766, cell10767, cell10768, cell10769, cell10770, cell10771, cell10772, cell10773, cell10774, cell10775]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10764_ok
  · exact cell10765_ok
  · exact cell10766_ok
  · exact cell10767_ok
  · exact cell10768_ok
  · exact cell10769_ok
  · exact cell10770_ok
  · exact cell10771_ok
  · exact cell10772_ok
  · exact cell10773_ok
  · exact cell10774_ok
  · exact cell10775_ok

def part2 : List QuadraticCell := [cell10776, cell10777, cell10778, cell10779, cell10780, cell10781, cell10782, cell10783, cell10784, cell10785, cell10786, cell10787]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10776_ok
  · exact cell10777_ok
  · exact cell10778_ok
  · exact cell10779_ok
  · exact cell10780_ok
  · exact cell10781_ok
  · exact cell10782_ok
  · exact cell10783_ok
  · exact cell10784_ok
  · exact cell10785_ok
  · exact cell10786_ok
  · exact cell10787_ok

def part3 : List QuadraticCell := [cell10788, cell10789, cell10790, cell10791, cell10792, cell10793, cell10794, cell10795, cell10796, cell10797, cell10798, cell10799]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10788_ok
  · exact cell10789_ok
  · exact cell10790_ok
  · exact cell10791_ok
  · exact cell10792_ok
  · exact cell10793_ok
  · exact cell10794_ok
  · exact cell10795_ok
  · exact cell10796_ok
  · exact cell10797_ok
  · exact cell10798_ok
  · exact cell10799_ok

def part4 : List QuadraticCell := [cell10800, cell10801, cell10802, cell10803, cell10804, cell10805, cell10806, cell10807, cell10808, cell10809, cell10810, cell10811]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10800_ok
  · exact cell10801_ok
  · exact cell10802_ok
  · exact cell10803_ok
  · exact cell10804_ok
  · exact cell10805_ok
  · exact cell10806_ok
  · exact cell10807_ok
  · exact cell10808_ok
  · exact cell10809_ok
  · exact cell10810_ok
  · exact cell10811_ok

def part5 : List QuadraticCell := [cell10812, cell10813, cell10814, cell10815, cell10816, cell10817, cell10818, cell10819, cell10820, cell10821, cell10822, cell10823]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10812_ok
  · exact cell10813_ok
  · exact cell10814_ok
  · exact cell10815_ok
  · exact cell10816_ok
  · exact cell10817_ok
  · exact cell10818_ok
  · exact cell10819_ok
  · exact cell10820_ok
  · exact cell10821_ok
  · exact cell10822_ok
  · exact cell10823_ok

def part6 : List QuadraticCell := [cell10824, cell10825, cell10826, cell10827, cell10828, cell10829, cell10830, cell10831, cell10832, cell10833, cell10834, cell10835]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10824_ok
  · exact cell10825_ok
  · exact cell10826_ok
  · exact cell10827_ok
  · exact cell10828_ok
  · exact cell10829_ok
  · exact cell10830_ok
  · exact cell10831_ok
  · exact cell10832_ok
  · exact cell10833_ok
  · exact cell10834_ok
  · exact cell10835_ok

def part7 : List QuadraticCell := [cell10836, cell10837, cell10838, cell10839, cell10840, cell10841, cell10842, cell10843, cell10844, cell10845, cell10846, cell10847]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10836_ok
  · exact cell10837_ok
  · exact cell10838_ok
  · exact cell10839_ok
  · exact cell10840_ok
  · exact cell10841_ok
  · exact cell10842_ok
  · exact cell10843_ok
  · exact cell10844_ok
  · exact cell10845_ok
  · exact cell10846_ok
  · exact cell10847_ok

def part8 : List QuadraticCell := [cell10848, cell10849, cell10850, cell10851, cell10852, cell10853, cell10854, cell10855, cell10856, cell10857, cell10858, cell10859]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10848_ok
  · exact cell10849_ok
  · exact cell10850_ok
  · exact cell10851_ok
  · exact cell10852_ok
  · exact cell10853_ok
  · exact cell10854_ok
  · exact cell10855_ok
  · exact cell10856_ok
  · exact cell10857_ok
  · exact cell10858_ok
  · exact cell10859_ok

def part9 : List QuadraticCell := [cell10860, cell10861, cell10862, cell10863, cell10864, cell10865, cell10866, cell10867, cell10868, cell10869, cell10870, cell10871]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10860_ok
  · exact cell10861_ok
  · exact cell10862_ok
  · exact cell10863_ok
  · exact cell10864_ok
  · exact cell10865_ok
  · exact cell10866_ok
  · exact cell10867_ok
  · exact cell10868_ok
  · exact cell10869_ok
  · exact cell10870_ok
  · exact cell10871_ok

def part10 : List QuadraticCell := [cell10872, cell10873, cell10874, cell10875, cell10876, cell10877, cell10878, cell10879, cell10880, cell10881, cell10882, cell10883]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10872_ok
  · exact cell10873_ok
  · exact cell10874_ok
  · exact cell10875_ok
  · exact cell10876_ok
  · exact cell10877_ok
  · exact cell10878_ok
  · exact cell10879_ok
  · exact cell10880_ok
  · exact cell10881_ok
  · exact cell10882_ok
  · exact cell10883_ok

def part11 : List QuadraticCell := [cell10884, cell10885, cell10886, cell10887, cell10888, cell10889, cell10890, cell10891, cell10892, cell10893, cell10894, cell10895]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10884_ok
  · exact cell10885_ok
  · exact cell10886_ok
  · exact cell10887_ok
  · exact cell10888_ok
  · exact cell10889_ok
  · exact cell10890_ok
  · exact cell10891_ok
  · exact cell10892_ok
  · exact cell10893_ok
  · exact cell10894_ok
  · exact cell10895_ok

def part12 : List QuadraticCell := [cell10896, cell10897, cell10898, cell10899, cell10900, cell10901, cell10902, cell10903, cell10904, cell10905, cell10906, cell10907]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10896_ok
  · exact cell10897_ok
  · exact cell10898_ok
  · exact cell10899_ok
  · exact cell10900_ok
  · exact cell10901_ok
  · exact cell10902_ok
  · exact cell10903_ok
  · exact cell10904_ok
  · exact cell10905_ok
  · exact cell10906_ok
  · exact cell10907_ok

def part13 : List QuadraticCell := [cell10908, cell10909, cell10910, cell10911, cell10912, cell10913, cell10914, cell10915, cell10916, cell10917, cell10918, cell10919]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10908_ok
  · exact cell10909_ok
  · exact cell10910_ok
  · exact cell10911_ok
  · exact cell10912_ok
  · exact cell10913_ok
  · exact cell10914_ok
  · exact cell10915_ok
  · exact cell10916_ok
  · exact cell10917_ok
  · exact cell10918_ok
  · exact cell10919_ok

def part14 : List QuadraticCell := [cell10920, cell10921, cell10922, cell10923, cell10924, cell10925, cell10926, cell10927, cell10928, cell10929, cell10930, cell10931]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10920_ok
  · exact cell10921_ok
  · exact cell10922_ok
  · exact cell10923_ok
  · exact cell10924_ok
  · exact cell10925_ok
  · exact cell10926_ok
  · exact cell10927_ok
  · exact cell10928_ok
  · exact cell10929_ok
  · exact cell10930_ok
  · exact cell10931_ok

def part15 : List QuadraticCell := [cell10932, cell10933, cell10934, cell10935, cell10936, cell10937, cell10938, cell10939, cell10940, cell10941, cell10942, cell10943]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10932_ok
  · exact cell10933_ok
  · exact cell10934_ok
  · exact cell10935_ok
  · exact cell10936_ok
  · exact cell10937_ok
  · exact cell10938_ok
  · exact cell10939_ok
  · exact cell10940_ok
  · exact cell10941_ok
  · exact cell10942_ok
  · exact cell10943_ok

def part16 : List QuadraticCell := [cell10944, cell10945, cell10946, cell10947, cell10948, cell10949, cell10950, cell10951, cell10952, cell10953, cell10954, cell10955]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10944_ok
  · exact cell10945_ok
  · exact cell10946_ok
  · exact cell10947_ok
  · exact cell10948_ok
  · exact cell10949_ok
  · exact cell10950_ok
  · exact cell10951_ok
  · exact cell10952_ok
  · exact cell10953_ok
  · exact cell10954_ok
  · exact cell10955_ok

def part17 : List QuadraticCell := [cell10956, cell10957, cell10958, cell10959, cell10960, cell10961, cell10962, cell10963, cell10964, cell10965, cell10966, cell10967]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10956_ok
  · exact cell10957_ok
  · exact cell10958_ok
  · exact cell10959_ok
  · exact cell10960_ok
  · exact cell10961_ok
  · exact cell10962_ok
  · exact cell10963_ok
  · exact cell10964_ok
  · exact cell10965_ok
  · exact cell10966_ok
  · exact cell10967_ok

def part18 : List QuadraticCell := [cell10968, cell10969, cell10970, cell10971, cell10972, cell10973, cell10974, cell10975, cell10976, cell10977, cell10978, cell10979]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10968_ok
  · exact cell10969_ok
  · exact cell10970_ok
  · exact cell10971_ok
  · exact cell10972_ok
  · exact cell10973_ok
  · exact cell10974_ok
  · exact cell10975_ok
  · exact cell10976_ok
  · exact cell10977_ok
  · exact cell10978_ok
  · exact cell10979_ok

def part19 : List QuadraticCell := [cell10980, cell10981, cell10982, cell10983, cell10984, cell10985, cell10986, cell10987, cell10988, cell10989, cell10990, cell10991]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10980_ok
  · exact cell10981_ok
  · exact cell10982_ok
  · exact cell10983_ok
  · exact cell10984_ok
  · exact cell10985_ok
  · exact cell10986_ok
  · exact cell10987_ok
  · exact cell10988_ok
  · exact cell10989_ok
  · exact cell10990_ok
  · exact cell10991_ok

def part20 : List QuadraticCell := [cell10992, cell10993, cell10994, cell10995, cell10996, cell10997, cell10998, cell10999, cell11000, cell11001, cell11002, cell11003]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10992_ok
  · exact cell10993_ok
  · exact cell10994_ok
  · exact cell10995_ok
  · exact cell10996_ok
  · exact cell10997_ok
  · exact cell10998_ok
  · exact cell10999_ok
  · exact cell11000_ok
  · exact cell11001_ok
  · exact cell11002_ok
  · exact cell11003_ok

def part21 : List QuadraticCell := [cell11004, cell11005, cell11006, cell11007, cell11008, cell11009, cell11010, cell11011, cell11012, cell11013, cell11014, cell11015]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11004_ok
  · exact cell11005_ok
  · exact cell11006_ok
  · exact cell11007_ok
  · exact cell11008_ok
  · exact cell11009_ok
  · exact cell11010_ok
  · exact cell11011_ok
  · exact cell11012_ok
  · exact cell11013_ok
  · exact cell11014_ok
  · exact cell11015_ok

def part22 : List QuadraticCell := [cell11016, cell11017, cell11018, cell11019, cell11020, cell11021, cell11022, cell11023, cell11024, cell11025, cell11026, cell11027]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11016_ok
  · exact cell11017_ok
  · exact cell11018_ok
  · exact cell11019_ok
  · exact cell11020_ok
  · exact cell11021_ok
  · exact cell11022_ok
  · exact cell11023_ok
  · exact cell11024_ok
  · exact cell11025_ok
  · exact cell11026_ok
  · exact cell11027_ok

def part23 : List QuadraticCell := [cell11028, cell11029, cell11030, cell11031, cell11032, cell11033, cell11034, cell11035, cell11036, cell11037, cell11038, cell11039]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11028_ok
  · exact cell11029_ok
  · exact cell11030_ok
  · exact cell11031_ok
  · exact cell11032_ok
  · exact cell11033_ok
  · exact cell11034_ok
  · exact cell11035_ok
  · exact cell11036_ok
  · exact cell11037_ok
  · exact cell11038_ok
  · exact cell11039_ok

def part24 : List QuadraticCell := [cell11040, cell11041, cell11042, cell11043, cell11044, cell11045, cell11046, cell11047, cell11048, cell11049, cell11050, cell11051]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11040_ok
  · exact cell11041_ok
  · exact cell11042_ok
  · exact cell11043_ok
  · exact cell11044_ok
  · exact cell11045_ok
  · exact cell11046_ok
  · exact cell11047_ok
  · exact cell11048_ok
  · exact cell11049_ok
  · exact cell11050_ok
  · exact cell11051_ok

def part25 : List QuadraticCell := [cell11052, cell11053, cell11054, cell11055, cell11056, cell11057, cell11058, cell11059, cell11060, cell11061, cell11062, cell11063]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11052_ok
  · exact cell11053_ok
  · exact cell11054_ok
  · exact cell11055_ok
  · exact cell11056_ok
  · exact cell11057_ok
  · exact cell11058_ok
  · exact cell11059_ok
  · exact cell11060_ok
  · exact cell11061_ok
  · exact cell11062_ok
  · exact cell11063_ok

def part26 : List QuadraticCell := [cell11064, cell11065, cell11066, cell11067, cell11068, cell11069, cell11070, cell11071, cell11072, cell11073, cell11074, cell11075]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11064_ok
  · exact cell11065_ok
  · exact cell11066_ok
  · exact cell11067_ok
  · exact cell11068_ok
  · exact cell11069_ok
  · exact cell11070_ok
  · exact cell11071_ok
  · exact cell11072_ok
  · exact cell11073_ok
  · exact cell11074_ok
  · exact cell11075_ok

def part27 : List QuadraticCell := [cell11076, cell11077, cell11078, cell11079, cell11080, cell11081, cell11082, cell11083, cell11084, cell11085, cell11086, cell11087]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11076_ok
  · exact cell11077_ok
  · exact cell11078_ok
  · exact cell11079_ok
  · exact cell11080_ok
  · exact cell11081_ok
  · exact cell11082_ok
  · exact cell11083_ok
  · exact cell11084_ok
  · exact cell11085_ok
  · exact cell11086_ok
  · exact cell11087_ok

def part28 : List QuadraticCell := [cell11088, cell11089, cell11090, cell11091, cell11092, cell11093, cell11094, cell11095, cell11096, cell11097, cell11098, cell11099]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11088_ok
  · exact cell11089_ok
  · exact cell11090_ok
  · exact cell11091_ok
  · exact cell11092_ok
  · exact cell11093_ok
  · exact cell11094_ok
  · exact cell11095_ok
  · exact cell11096_ok
  · exact cell11097_ok
  · exact cell11098_ok
  · exact cell11099_ok

def part29 : List QuadraticCell := [cell11100, cell11101, cell11102, cell11103, cell11104, cell11105, cell11106, cell11107, cell11108, cell11109, cell11110, cell11111]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11100_ok
  · exact cell11101_ok
  · exact cell11102_ok
  · exact cell11103_ok
  · exact cell11104_ok
  · exact cell11105_ok
  · exact cell11106_ok
  · exact cell11107_ok
  · exact cell11108_ok
  · exact cell11109_ok
  · exact cell11110_ok
  · exact cell11111_ok

def part30 : List QuadraticCell := [cell11112, cell11113, cell11114, cell11115, cell11116, cell11117, cell11118, cell11119, cell11120, cell11121, cell11122, cell11123]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11112_ok
  · exact cell11113_ok
  · exact cell11114_ok
  · exact cell11115_ok
  · exact cell11116_ok
  · exact cell11117_ok
  · exact cell11118_ok
  · exact cell11119_ok
  · exact cell11120_ok
  · exact cell11121_ok
  · exact cell11122_ok
  · exact cell11123_ok

def part31 : List QuadraticCell := [cell11124, cell11125, cell11126, cell11127, cell11128, cell11129, cell11130, cell11131, cell11132, cell11133, cell11134, cell11135]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11124_ok
  · exact cell11125_ok
  · exact cell11126_ok
  · exact cell11127_ok
  · exact cell11128_ok
  · exact cell11129_ok
  · exact cell11130_ok
  · exact cell11131_ok
  · exact cell11132_ok
  · exact cell11133_ok
  · exact cell11134_ok
  · exact cell11135_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles48_10752_11136
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_10752_11136.all_physical
