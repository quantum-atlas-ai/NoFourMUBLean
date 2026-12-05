module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_768_1152

def cell768 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 33, 44], ![6, 78, 390, 402, 534], 6544985/10^8, 315334198/10^8⟩
theorem cell768_ok : cell768.linearCheck = true ∨ cell768.check = true :=
  Or.inl (by decide +kernel)

def cell769 : QuadraticCell :=
  ⟨48, ![0, 6, 32, 33, 45], ![6, 78, 390, 402, 546], 6544985/10^8, 314404400/10^8⟩
theorem cell769_ok : cell769.linearCheck = true ∨ cell769.check = true :=
  Or.inl (by decide +kernel)

def cell770 : QuadraticCell :=
  ⟨48, ![0, 6, 33, 33, 42], ![6, 78, 402, 402, 510], 6544985/10^8, 326576794/10^8⟩
theorem cell770_ok : cell770.linearCheck = true ∨ cell770.check = true :=
  Or.inl (by decide +kernel)

def cell771 : QuadraticCell :=
  ⟨48, ![0, 6, 33, 33, 43], ![6, 78, 402, 402, 522], 6544985/10^8, 328063831/10^8⟩
theorem cell771_ok : cell771.linearCheck = true ∨ cell771.check = true :=
  Or.inl (by decide +kernel)

def cell772 : QuadraticCell :=
  ⟨48, ![0, 6, 33, 33, 44], ![6, 78, 402, 402, 534], 6544985/10^8, 328361880/10^8⟩
theorem cell772_ok : cell772.linearCheck = true ∨ cell772.check = true :=
  Or.inl (by decide +kernel)

def cell773 : QuadraticCell :=
  ⟨48, ![0, 6, 33, 33, 45], ![6, 78, 402, 402, 546], 6544985/10^8, 327469075/10^8⟩
theorem cell773_ok : cell773.linearCheck = true ∨ cell773.check = true :=
  Or.inl (by decide +kernel)

def cell774 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 18, 22], ![6, 90, 90, 222, 270], 6544985/10^8, 292662791/10^8⟩
theorem cell774_ok : cell774.linearCheck = true ∨ cell774.check = true :=
  Or.inl (by decide +kernel)

def cell775 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 18, 23], ![6, 90, 90, 222, 282], 6544985/10^8, 280452406/10^8⟩
theorem cell775_ok : cell775.linearCheck = true ∨ cell775.check = true :=
  Or.inl (by decide +kernel)

def cell776 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 19, 22], ![6, 90, 90, 234, 270], 6544985/10^8, 279767791/10^8⟩
theorem cell776_ok : cell776.linearCheck = true ∨ cell776.check = true :=
  Or.inl (by decide +kernel)

def cell777 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 20, 20], ![6, 90, 90, 246, 246], 6544985/10^8, 292527646/10^8⟩
theorem cell777_ok : cell777.linearCheck = true ∨ cell777.check = true :=
  Or.inl (by decide +kernel)

def cell778 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 20, 21], ![6, 90, 90, 246, 258], 6544985/10^8, 279484126/10^8⟩
theorem cell778_ok : cell778.linearCheck = true ∨ cell778.check = true :=
  Or.inl (by decide +kernel)

def cell779 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 21, 25], ![6, 90, 90, 258, 306], 6544985/10^8, 219893438/10^8⟩
theorem cell779_ok : cell779.linearCheck = true ∨ cell779.check = true :=
  Or.inr (by decide +kernel)

def cell780 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 22, 24], ![6, 90, 90, 270, 294], 6544985/10^8, 217485094/10^8⟩
theorem cell780_ok : cell780.linearCheck = true ∨ cell780.check = true :=
  Or.inr (by decide +kernel)

def cell781 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 22, 25], ![6, 90, 90, 270, 306], 6544985/10^8, 207455060/10^8⟩
theorem cell781_ok : cell781.linearCheck = true ∨ cell781.check = true :=
  Or.inl (by decide +kernel)

def cell782 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 23, 23], ![6, 90, 90, 282, 282], 6544985/10^8, 216698624/10^8⟩
theorem cell782_ok : cell782.linearCheck = true ∨ cell782.check = true :=
  Or.inr (by decide +kernel)

def cell783 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 23, 24], ![6, 90, 90, 282, 294], 6544985/10^8, 205586067/10^8⟩
theorem cell783_ok : cell783.linearCheck = true ∨ cell783.check = true :=
  Or.inl (by decide +kernel)

def cell784 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 23, 25], ![6, 90, 90, 282, 306], 6544985/10^8, 195790735/10^8⟩
theorem cell784_ok : cell784.linearCheck = true ∨ cell784.check = true :=
  Or.inl (by decide +kernel)

def cell785 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 30, 30], ![6, 90, 90, 366, 366], 6544985/10^8, 180434896/10^8⟩
theorem cell785_ok : cell785.linearCheck = true ∨ cell785.check = true :=
  Or.inl (by decide +kernel)

def cell786 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 30, 31], ![6, 90, 90, 366, 378], 6544985/10^8, 189962792/10^8⟩
theorem cell786_ok : cell786.linearCheck = true ∨ cell786.check = true :=
  Or.inl (by decide +kernel)

def cell787 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 30, 32], ![6, 90, 90, 366, 390], 6544985/10^8, 200894366/10^8⟩
theorem cell787_ok : cell787.linearCheck = true ∨ cell787.check = true :=
  Or.inl (by decide +kernel)

def cell788 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 30, 33], ![6, 90, 90, 366, 402], 6544985/10^8, 212841955/10^8⟩
theorem cell788_ok : cell788.linearCheck = true ∨ cell788.check = true :=
  Or.inr (by decide +kernel)

def cell789 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 31, 31], ![6, 90, 90, 378, 378], 6544985/10^8, 199892918/10^8⟩
theorem cell789_ok : cell789.linearCheck = true ∨ cell789.check = true :=
  Or.inl (by decide +kernel)

def cell790 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 31, 32], ![6, 90, 90, 378, 390], 6544985/10^8, 211114047/10^8⟩
theorem cell790_ok : cell790.linearCheck = true ∨ cell790.check = true :=
  Or.inl (by decide +kernel)

def cell791 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 34, 35], ![6, 90, 90, 414, 426], 6544985/10^8, 285948196/10^8⟩
theorem cell791_ok : cell791.linearCheck = true ∨ cell791.check = true :=
  Or.inl (by decide +kernel)

def cell792 : QuadraticCell :=
  ⟨48, ![0, 7, 7, 35, 35], ![6, 90, 90, 426, 426], 6544985/10^8, 299017122/10^8⟩
theorem cell792_ok : cell792.linearCheck = true ∨ cell792.check = true :=
  Or.inl (by decide +kernel)

def cell793 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 20, 20], ![6, 90, 102, 246, 246], 6544985/10^8, 293566874/10^8⟩
theorem cell793_ok : cell793.linearCheck = true ∨ cell793.check = true :=
  Or.inl (by decide +kernel)

def cell794 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 20, 21], ![6, 90, 102, 246, 258], 6544985/10^8, 280492060/10^8⟩
theorem cell794_ok : cell794.linearCheck = true ∨ cell794.check = true :=
  Or.inl (by decide +kernel)

def cell795 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 22, 24], ![6, 90, 102, 270, 294], 6544985/10^8, 217578309/10^8⟩
theorem cell795_ok : cell795.linearCheck = true ∨ cell795.check = true :=
  Or.inr (by decide +kernel)

def cell796 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 22, 25], ![6, 90, 102, 270, 306], 6544985/10^8, 207050319/10^8⟩
theorem cell796_ok : cell796.linearCheck = true ∨ cell796.check = true :=
  Or.inl (by decide +kernel)

def cell797 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 23, 23], ![6, 90, 102, 282, 282], 6544985/10^8, 216884749/10^8⟩
theorem cell797_ok : cell797.linearCheck = true ∨ cell797.check = true :=
  Or.inr (by decide +kernel)

def cell798 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 23, 24], ![6, 90, 102, 282, 294], 6544985/10^8, 205366085/10^8⟩
theorem cell798_ok : cell798.linearCheck = true ∨ cell798.check = true :=
  Or.inl (by decide +kernel)

def cell799 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 23, 25], ![6, 90, 102, 282, 306], 6544985/10^8, 195026378/10^8⟩
theorem cell799_ok : cell799.linearCheck = true ∨ cell799.check = true :=
  Or.inl (by decide +kernel)

def cell800 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 30, 32], ![6, 90, 102, 366, 390], 6544985/10^8, 189962792/10^8⟩
theorem cell800_ok : cell800.linearCheck = true ∨ cell800.check = true :=
  Or.inl (by decide +kernel)

def cell801 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 30, 33], ![6, 90, 102, 366, 402], 6544985/10^8, 201716969/10^8⟩
theorem cell801_ok : cell801.linearCheck = true ∨ cell801.check = true :=
  Or.inl (by decide +kernel)

def cell802 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 30, 34], ![6, 90, 102, 366, 414], 6544985/10^8, 214215383/10^8⟩
theorem cell802_ok : cell802.linearCheck = true ∨ cell802.check = true :=
  Or.inr (by decide +kernel)

def cell803 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 31, 32], ![6, 90, 102, 378, 390], 6544985/10^8, 199892918/10^8⟩
theorem cell803_ok : cell803.linearCheck = true ∨ cell803.check = true :=
  Or.inl (by decide +kernel)

def cell804 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 31, 33], ![6, 90, 102, 378, 402], 6544985/10^8, 211876372/10^8⟩
theorem cell804_ok : cell804.linearCheck = true ∨ cell804.check = true :=
  Or.inl (by decide +kernel)

def cell805 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 32, 32], ![6, 90, 102, 390, 390], 6544985/10^8, 211114047/10^8⟩
theorem cell805_ok : cell805.linearCheck = true ∨ cell805.check = true :=
  Or.inl (by decide +kernel)

def cell806 : QuadraticCell :=
  ⟨48, ![0, 7, 8, 35, 35], ![6, 90, 102, 426, 426], 6544985/10^8, 287202215/10^8⟩
theorem cell806_ok : cell806.linearCheck = true ∨ cell806.check = true :=
  Or.inl (by decide +kernel)

def cell807 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 20, 20], ![6, 90, 114, 246, 246], 6544985/10^8, 293477189/10^8⟩
theorem cell807_ok : cell807.linearCheck = true ∨ cell807.check = true :=
  Or.inl (by decide +kernel)

def cell808 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 20, 21], ![6, 90, 114, 246, 258], 6544985/10^8, 280398193/10^8⟩
theorem cell808_ok : cell808.linearCheck = true ∨ cell808.check = true :=
  Or.inl (by decide +kernel)

def cell809 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 22, 24], ![6, 90, 114, 270, 294], 6544985/10^8, 216745963/10^8⟩
theorem cell809_ok : cell809.linearCheck = true ∨ cell809.check = true :=
  Or.inr (by decide +kernel)

def cell810 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 22, 25], ![6, 90, 114, 270, 306], 6544985/10^8, 205760113/10^8⟩
theorem cell810_ok : cell810.linearCheck = true ∨ cell810.check = true :=
  Or.inl (by decide +kernel)

def cell811 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 23, 23], ![6, 90, 114, 282, 282], 6544985/10^8, 216147804/10^8⟩
theorem cell811_ok : cell811.linearCheck = true ∨ cell811.check = true :=
  Or.inr (by decide +kernel)

def cell812 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 23, 24], ![6, 90, 114, 282, 294], 6544985/10^8, 204267353/10^8⟩
theorem cell812_ok : cell812.linearCheck = true ∨ cell812.check = true :=
  Or.inl (by decide +kernel)

def cell813 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 23, 25], ![6, 90, 114, 282, 306], 6544985/10^8, 193427268/10^8⟩
theorem cell813_ok : cell813.linearCheck = true ∨ cell813.check = true :=
  Or.inl (by decide +kernel)

def cell814 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 30, 32], ![6, 90, 114, 366, 390], 6544985/10^8, 178393370/10^8⟩
theorem cell814_ok : cell814.linearCheck = true ∨ cell814.check = true :=
  Or.inl (by decide +kernel)

def cell815 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 30, 33], ![6, 90, 114, 366, 402], 6544985/10^8, 189962792/10^8⟩
theorem cell815_ok : cell815.linearCheck = true ∨ cell815.check = true :=
  Or.inl (by decide +kernel)

def cell816 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 30, 34], ![6, 90, 114, 366, 414], 6544985/10^8, 202348905/10^8⟩
theorem cell816_ok : cell816.linearCheck = true ∨ cell816.check = true :=
  Or.inl (by decide +kernel)

def cell817 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 30, 35], ![6, 90, 114, 366, 426], 6544985/10^8, 215217801/10^8⟩
theorem cell817_ok : cell817.linearCheck = true ∨ cell817.check = true :=
  Or.inr (by decide +kernel)

def cell818 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 31, 32], ![6, 90, 114, 378, 390], 6544985/10^8, 188055751/10^8⟩
theorem cell818_ok : cell818.linearCheck = true ∨ cell818.check = true :=
  Or.inl (by decide +kernel)

def cell819 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 31, 33], ![6, 90, 114, 378, 402], 6544985/10^8, 199892918/10^8⟩
theorem cell819_ok : cell819.linearCheck = true ∨ cell819.check = true :=
  Or.inl (by decide +kernel)

def cell820 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 31, 34], ![6, 90, 114, 378, 414], 6544985/10^8, 212444233/10^8⟩
theorem cell820_ok : cell820.linearCheck = true ∨ cell820.check = true :=
  Or.inr (by decide +kernel)

def cell821 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 32, 32], ![6, 90, 114, 390, 390], 6544985/10^8, 199092064/10^8⟩
theorem cell821_ok : cell821.linearCheck = true ∨ cell821.check = true :=
  Or.inl (by decide +kernel)

def cell822 : QuadraticCell :=
  ⟨48, ![0, 7, 9, 32, 33], ![6, 90, 114, 390, 402], 6544985/10^8, 211114047/10^8⟩
theorem cell822_ok : cell822.linearCheck = true ∨ cell822.check = true :=
  Or.inl (by decide +kernel)

def cell823 : QuadraticCell :=
  ⟨48, ![0, 7, 12, 14, 24], ![6, 90, 150, 174, 294], 6544985/10^8, 301223114/10^8⟩
theorem cell823_ok : cell823.linearCheck = true ∨ cell823.check = true :=
  Or.inl (by decide +kernel)

def cell824 : QuadraticCell :=
  ⟨48, ![0, 7, 12, 14, 25], ![6, 90, 150, 174, 306], 6544985/10^8, 290008021/10^8⟩
theorem cell824_ok : cell824.linearCheck = true ∨ cell824.check = true :=
  Or.inl (by decide +kernel)

def cell825 : QuadraticCell :=
  ⟨48, ![0, 7, 12, 15, 24], ![6, 90, 150, 186, 294], 6544985/10^8, 292065447/10^8⟩
theorem cell825_ok : cell825.linearCheck = true ∨ cell825.check = true :=
  Or.inl (by decide +kernel)

def cell826 : QuadraticCell :=
  ⟨48, ![0, 7, 12, 15, 25], ![6, 90, 150, 186, 306], 6544985/10^8, 280642268/10^8⟩
theorem cell826_ok : cell826.linearCheck = true ∨ cell826.check = true :=
  Or.inl (by decide +kernel)

def cell827 : QuadraticCell :=
  ⟨48, ![0, 7, 12, 16, 37], ![6, 90, 150, 198, 450], 6544985/10^8, 275189561/10^8⟩
theorem cell827_ok : cell827.linearCheck = true ∨ cell827.check = true :=
  Or.inr (by decide +kernel)

def cell828 : QuadraticCell :=
  ⟨48, ![0, 7, 13, 14, 24], ![6, 90, 162, 174, 294], 6544985/10^8, 294833971/10^8⟩
theorem cell828_ok : cell828.linearCheck = true ∨ cell828.check = true :=
  Or.inl (by decide +kernel)

def cell829 : QuadraticCell :=
  ⟨48, ![0, 7, 13, 14, 25], ![6, 90, 162, 174, 306], 6544985/10^8, 283366120/10^8⟩
theorem cell829_ok : cell829.linearCheck = true ∨ cell829.check = true :=
  Or.inl (by decide +kernel)

def cell830 : QuadraticCell :=
  ⟨48, ![0, 7, 13, 15, 24], ![6, 90, 162, 186, 294], 6544985/10^8, 286049780/10^8⟩
theorem cell830_ok : cell830.linearCheck = true ∨ cell830.check = true :=
  Or.inl (by decide +kernel)

def cell831 : QuadraticCell :=
  ⟨48, ![0, 7, 13, 15, 25], ![6, 90, 162, 186, 306], 6544985/10^8, 274376263/10^8⟩
theorem cell831_ok : cell831.linearCheck = true ∨ cell831.check = true :=
  Or.inr (by decide +kernel)

def cell832 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 14, 24], ![6, 90, 174, 174, 294], 6544985/10^8, 287409609/10^8⟩
theorem cell832_ok : cell832.linearCheck = true ∨ cell832.check = true :=
  Or.inl (by decide +kernel)

def cell833 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 14, 25], ![6, 90, 174, 174, 306], 6544985/10^8, 275714051/10^8⟩
theorem cell833_ok : cell833.linearCheck = true ∨ cell833.check = true :=
  Or.inr (by decide +kernel)

def cell834 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 14, 37], ![6, 90, 174, 174, 450], 6544985/10^8, 277662256/10^8⟩
theorem cell834_ok : cell834.linearCheck = true ∨ cell834.check = true :=
  Or.inr (by decide +kernel)

def cell835 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 14, 38], ![6, 90, 174, 174, 462], 6544985/10^8, 289506252/10^8⟩
theorem cell835_ok : cell835.linearCheck = true ∨ cell835.check = true :=
  Or.inl (by decide +kernel)

def cell836 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 14, 39], ![6, 90, 174, 174, 474], 6544985/10^8, 302035720/10^8⟩
theorem cell836_ok : cell836.linearCheck = true ∨ cell836.check = true :=
  Or.inl (by decide +kernel)

def cell837 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 15, 24], ![6, 90, 174, 186, 294], 6544985/10^8, 278999941/10^8⟩
theorem cell837_ok : cell837.linearCheck = true ∨ cell837.check = true :=
  Or.inl (by decide +kernel)

def cell838 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 15, 38], ![6, 90, 174, 186, 462], 6544985/10^8, 277027741/10^8⟩
theorem cell838_ok : cell838.linearCheck = true ∨ cell838.check = true :=
  Or.inr (by decide +kernel)

def cell839 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 15, 39], ![6, 90, 174, 186, 474], 6544985/10^8, 289506252/10^8⟩
theorem cell839_ok : cell839.linearCheck = true ∨ cell839.check = true :=
  Or.inl (by decide +kernel)

def cell840 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 16, 29], ![6, 90, 174, 198, 354], 6544985/10^8, 221783855/10^8⟩
theorem cell840_ok : cell840.linearCheck = true ∨ cell840.check = true :=
  Or.inr (by decide +kernel)

def cell841 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 16, 39], ![6, 90, 174, 198, 474], 6544985/10^8, 276615796/10^8⟩
theorem cell841_ok : cell841.linearCheck = true ∨ cell841.check = true :=
  Or.inr (by decide +kernel)

def cell842 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 16, 40], ![6, 90, 174, 198, 486], 6544985/10^8, 289506252/10^8⟩
theorem cell842_ok : cell842.linearCheck = true ∨ cell842.check = true :=
  Or.inl (by decide +kernel)

def cell843 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 16, 41], ![6, 90, 174, 198, 498], 6544985/10^8, 302578794/10^8⟩
theorem cell843_ok : cell843.linearCheck = true ∨ cell843.check = true :=
  Or.inl (by decide +kernel)

def cell844 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 17, 28], ![6, 90, 174, 210, 342], 6544985/10^8, 217053793/10^8⟩
theorem cell844_ok : cell844.linearCheck = true ∨ cell844.check = true :=
  Or.inr (by decide +kernel)

def cell845 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 17, 29], ![6, 90, 174, 210, 354], 6544985/10^8, 210308460/10^8⟩
theorem cell845_ok : cell845.linearCheck = true ∨ cell845.check = true :=
  Or.inl (by decide +kernel)

def cell846 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 17, 34], ![6, 90, 174, 210, 414], 6544985/10^8, 212259704/10^8⟩
theorem cell846_ok : cell846.linearCheck = true ∨ cell846.check = true :=
  Or.inr (by decide +kernel)

def cell847 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 17, 35], ![6, 90, 174, 210, 426], 6544985/10^8, 219651715/10^8⟩
theorem cell847_ok : cell847.linearCheck = true ∨ cell847.check = true :=
  Or.inr (by decide +kernel)

def cell848 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 17, 40], ![6, 90, 174, 210, 486], 6544985/10^8, 276434474/10^8⟩
theorem cell848_ok : cell848.linearCheck = true ∨ cell848.check = true :=
  Or.inr (by decide +kernel)

def cell849 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 17, 41], ![6, 90, 174, 210, 498], 6544985/10^8, 289506252/10^8⟩
theorem cell849_ok : cell849.linearCheck = true ∨ cell849.check = true :=
  Or.inl (by decide +kernel)

def cell850 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 18, 34], ![6, 90, 174, 222, 414], 6544985/10^8, 199222700/10^8⟩
theorem cell850_ok : cell850.linearCheck = true ∨ cell850.check = true :=
  Or.inl (by decide +kernel)

def cell851 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 18, 35], ![6, 90, 174, 222, 426], 6544985/10^8, 206576999/10^8⟩
theorem cell851_ok : cell851.linearCheck = true ∨ cell851.check = true :=
  Or.inl (by decide +kernel)

def cell852 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 18, 36], ![6, 90, 174, 222, 438], 6544985/10^8, 215745948/10^8⟩
theorem cell852_ok : cell852.linearCheck = true ∨ cell852.check = true :=
  Or.inr (by decide +kernel)

def cell853 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 18, 41], ![6, 90, 174, 222, 498], 6544985/10^8, 276487335/10^8⟩
theorem cell853_ok : cell853.linearCheck = true ∨ cell853.check = true :=
  Or.inr (by decide +kernel)

def cell854 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 19, 34], ![6, 90, 174, 234, 414], 6544985/10^8, 186157254/10^8⟩
theorem cell854_ok : cell854.linearCheck = true ∨ cell854.check = true :=
  Or.inl (by decide +kernel)

def cell855 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 19, 35], ![6, 90, 174, 234, 426], 6544985/10^8, 193565990/10^8⟩
theorem cell855_ok : cell855.linearCheck = true ∨ cell855.check = true :=
  Or.inl (by decide +kernel)

def cell856 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 19, 36], ![6, 90, 174, 234, 438], 6544985/10^8, 202809587/10^8⟩
theorem cell856_ok : cell856.linearCheck = true ∨ cell856.check = true :=
  Or.inl (by decide +kernel)

def cell857 : QuadraticCell :=
  ⟨48, ![0, 7, 14, 19, 37], ![6, 90, 174, 234, 450], 6544985/10^8, 213503254/10^8⟩
theorem cell857_ok : cell857.linearCheck = true ∨ cell857.check = true :=
  Or.inr (by decide +kernel)

def cell858 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 15, 39], ![6, 90, 186, 186, 474], 6544985/10^8, 277027741/10^8⟩
theorem cell858_ok : cell858.linearCheck = true ∨ cell858.check = true :=
  Or.inr (by decide +kernel)

def cell859 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 16, 28], ![6, 90, 186, 198, 342], 6544985/10^8, 219265856/10^8⟩
theorem cell859_ok : cell859.linearCheck = true ∨ cell859.check = true :=
  Or.inr (by decide +kernel)

def cell860 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 16, 29], ![6, 90, 186, 198, 354], 6544985/10^8, 212382311/10^8⟩
theorem cell860_ok : cell860.linearCheck = true ∨ cell860.check = true :=
  Or.inr (by decide +kernel)

def cell861 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 16, 34], ![6, 90, 186, 198, 414], 6544985/10^8, 213425748/10^8⟩
theorem cell861_ok : cell861.linearCheck = true ∨ cell861.check = true :=
  Or.inr (by decide +kernel)

def cell862 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 16, 35], ![6, 90, 186, 198, 426], 6544985/10^8, 220655526/10^8⟩
theorem cell862_ok : cell862.linearCheck = true ∨ cell862.check = true :=
  Or.inr (by decide +kernel)

def cell863 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 16, 40], ![6, 90, 186, 198, 486], 6544985/10^8, 277027741/10^8⟩
theorem cell863_ok : cell863.linearCheck = true ∨ cell863.check = true :=
  Or.inr (by decide +kernel)

def cell864 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 16, 41], ![6, 90, 186, 198, 498], 6544985/10^8, 290092883/10^8⟩
theorem cell864_ok : cell864.linearCheck = true ∨ cell864.check = true :=
  Or.inl (by decide +kernel)

def cell865 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 17, 28], ![6, 90, 186, 210, 342], 6544985/10^8, 208445751/10^8⟩
theorem cell865_ok : cell865.linearCheck = true ∨ cell865.check = true :=
  Or.inl (by decide +kernel)

def cell866 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 17, 29], ![6, 90, 186, 210, 354], 6544985/10^8, 201192349/10^8⟩
theorem cell866_ok : cell866.linearCheck = true ∨ cell866.check = true :=
  Or.inl (by decide +kernel)

def cell867 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 17, 34], ![6, 90, 186, 210, 414], 6544985/10^8, 200696409/10^8⟩
theorem cell867_ok : cell867.linearCheck = true ∨ cell867.check = true :=
  Or.inl (by decide +kernel)

def cell868 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 17, 35], ![6, 90, 186, 210, 426], 6544985/10^8, 207786871/10^8⟩
theorem cell868_ok : cell868.linearCheck = true ∨ cell868.check = true :=
  Or.inl (by decide +kernel)

def cell869 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 17, 36], ![6, 90, 186, 210, 438], 6544985/10^8, 216733616/10^8⟩
theorem cell869_ok : cell869.linearCheck = true ∨ cell869.check = true :=
  Or.inr (by decide +kernel)

def cell870 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 17, 41], ![6, 90, 186, 210, 498], 6544985/10^8, 277027741/10^8⟩
theorem cell870_ok : cell870.linearCheck = true ∨ cell870.check = true :=
  Or.inr (by decide +kernel)

def cell871 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 18, 34], ![6, 90, 186, 222, 414], 6544985/10^8, 187698448/10^8⟩
theorem cell871_ok : cell871.linearCheck = true ∨ cell871.check = true :=
  Or.inl (by decide +kernel)

def cell872 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 18, 35], ![6, 90, 186, 222, 426], 6544985/10^8, 194727299/10^8⟩
theorem cell872_ok : cell872.linearCheck = true ∨ cell872.check = true :=
  Or.inl (by decide +kernel)

def cell873 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 18, 36], ![6, 90, 186, 222, 438], 6544985/10^8, 203653681/10^8⟩
theorem cell873_ok : cell873.linearCheck = true ∨ cell873.check = true :=
  Or.inl (by decide +kernel)

def cell874 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 18, 37], ![6, 90, 186, 222, 450], 6544985/10^8, 214098490/10^8⟩
theorem cell874_ok : cell874.linearCheck = true ∨ cell874.check = true :=
  Or.inr (by decide +kernel)

def cell875 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 19, 34], ![6, 90, 186, 234, 414], 6544985/10^8, 174619314/10^8⟩
theorem cell875_ok : cell875.linearCheck = true ∨ cell875.check = true :=
  Or.inl (by decide +kernel)

def cell876 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 19, 35], ![6, 90, 186, 234, 426], 6544985/10^8, 181683284/10^8⟩
theorem cell876_ok : cell876.linearCheck = true ∨ cell876.check = true :=
  Or.inl (by decide +kernel)

def cell877 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 19, 36], ![6, 90, 186, 234, 438], 6544985/10^8, 190674054/10^8⟩
theorem cell877_ok : cell877.linearCheck = true ∨ cell877.check = true :=
  Or.inl (by decide +kernel)

def cell878 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 19, 37], ![6, 90, 186, 234, 450], 6544985/10^8, 201191353/10^8⟩
theorem cell878_ok : cell878.linearCheck = true ∨ cell878.check = true :=
  Or.inl (by decide +kernel)

def cell879 : QuadraticCell :=
  ⟨48, ![0, 7, 15, 19, 38], ![6, 90, 186, 234, 462], 6544985/10^8, 212843595/10^8⟩
theorem cell879_ok : cell879.linearCheck = true ∨ cell879.check = true :=
  Or.inr (by decide +kernel)

def cell880 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 27], ![6, 90, 198, 198, 330], 6544985/10^8, 218663746/10^8⟩
theorem cell880_ok : cell880.linearCheck = true ∨ cell880.check = true :=
  Or.inr (by decide +kernel)

def cell881 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 28], ![6, 90, 198, 198, 342], 6544985/10^8, 209525294/10^8⟩
theorem cell881_ok : cell881.linearCheck = true ∨ cell881.check = true :=
  Or.inl (by decide +kernel)

def cell882 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 29], ![6, 90, 198, 198, 354], 6544985/10^8, 202200179/10^8⟩
theorem cell882_ok : cell882.linearCheck = true ∨ cell882.check = true :=
  Or.inl (by decide +kernel)

def cell883 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 34], ![6, 90, 198, 198, 414], 6544985/10^8, 201217023/10^8⟩
theorem cell883_ok : cell883.linearCheck = true ∨ cell883.check = true :=
  Or.inl (by decide +kernel)

def cell884 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 35], ![6, 90, 198, 198, 426], 6544985/10^8, 208218903/10^8⟩
theorem cell884_ok : cell884.linearCheck = true ∨ cell884.check = true :=
  Or.inl (by decide +kernel)

def cell885 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 36], ![6, 90, 198, 198, 438], 6544985/10^8, 217090579/10^8⟩
theorem cell885_ok : cell885.linearCheck = true ∨ cell885.check = true :=
  Or.inr (by decide +kernel)

def cell886 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 16, 41], ![6, 90, 198, 198, 498], 6544985/10^8, 277229705/10^8⟩
theorem cell886_ok : cell886.linearCheck = true ∨ cell886.check = true :=
  Or.inr (by decide +kernel)

def cell887 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 27], ![6, 90, 198, 210, 330], 6544985/10^8, 208519928/10^8⟩
theorem cell887_ok : cell887.linearCheck = true ∨ cell887.check = true :=
  Or.inl (by decide +kernel)

def cell888 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 28], ![6, 90, 198, 210, 342], 6544985/10^8, 199028244/10^8⟩
theorem cell888_ok : cell888.linearCheck = true ∨ cell888.check = true :=
  Or.inl (by decide +kernel)

def cell889 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 29], ![6, 90, 198, 210, 354], 6544985/10^8, 191301609/10^8⟩
theorem cell889_ok : cell889.linearCheck = true ∨ cell889.check = true :=
  Or.inl (by decide +kernel)

def cell890 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 34], ![6, 90, 198, 210, 414], 6544985/10^8, 188563164/10^8⟩
theorem cell890_ok : cell890.linearCheck = true ∨ cell890.check = true :=
  Or.inl (by decide +kernel)

def cell891 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 35], ![6, 90, 198, 210, 426], 6544985/10^8, 195399365/10^8⟩
theorem cell891_ok : cell891.linearCheck = true ∨ cell891.check = true :=
  Or.inl (by decide +kernel)

def cell892 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 36], ![6, 90, 198, 210, 438], 6544985/10^8, 204163243/10^8⟩
theorem cell892_ok : cell892.linearCheck = true ∨ cell892.check = true :=
  Or.inl (by decide +kernel)

def cell893 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 17, 37], ![6, 90, 198, 210, 450], 6544985/10^8, 214479148/10^8⟩
theorem cell893_ok : cell893.linearCheck = true ∨ cell893.check = true :=
  Or.inr (by decide +kernel)

def cell894 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 18, 38], ![6, 90, 198, 222, 462], 6544985/10^8, 212901624/10^8⟩
theorem cell894_ok : cell894.linearCheck = true ∨ cell894.check = true :=
  Or.inr (by decide +kernel)

def cell895 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 19, 38], ![6, 90, 198, 234, 462], 6544985/10^8, 200028912/10^8⟩
theorem cell895_ok : cell895.linearCheck = true ∨ cell895.check = true :=
  Or.inl (by decide +kernel)

def cell896 : QuadraticCell :=
  ⟨48, ![0, 7, 16, 19, 39], ![6, 90, 198, 234, 474], 6544985/10^8, 212408202/10^8⟩
theorem cell896_ok : cell896.linearCheck = true ∨ cell896.check = true :=
  Or.inr (by decide +kernel)

def cell897 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 26], ![6, 90, 210, 210, 318], 6544985/10^8, 209893866/10^8⟩
theorem cell897_ok : cell897.linearCheck = true ∨ cell897.check = true :=
  Or.inl (by decide +kernel)

def cell898 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 27], ![6, 90, 210, 210, 330], 6544985/10^8, 198719632/10^8⟩
theorem cell898_ok : cell898.linearCheck = true ∨ cell898.check = true :=
  Or.inl (by decide +kernel)

def cell899 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 28], ![6, 90, 210, 210, 342], 6544985/10^8, 188854020/10^8⟩
theorem cell899_ok : cell899.linearCheck = true ∨ cell899.check = true :=
  Or.inl (by decide +kernel)

def cell900 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 29], ![6, 90, 210, 210, 354], 6544985/10^8, 180692845/10^8⟩
theorem cell900_ok : cell900.linearCheck = true ∨ cell900.check = true :=
  Or.inl (by decide +kernel)

def cell901 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 34], ![6, 90, 210, 210, 414], 6544985/10^8, 175971727/10^8⟩
theorem cell901_ok : cell901.linearCheck = true ∨ cell901.check = true :=
  Or.inl (by decide +kernel)

def cell902 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 35], ![6, 90, 210, 210, 426], 6544985/10^8, 182616861/10^8⟩
theorem cell902_ok : cell902.linearCheck = true ∨ cell902.check = true :=
  Or.inl (by decide +kernel)

def cell903 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 36], ![6, 90, 210, 210, 438], 6544985/10^8, 191256754/10^8⟩
theorem cell903_ok : cell903.linearCheck = true ∨ cell903.check = true :=
  Or.inl (by decide +kernel)

def cell904 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 37], ![6, 90, 210, 210, 450], 6544985/10^8, 201498045/10^8⟩
theorem cell904_ok : cell904.linearCheck = true ∨ cell904.check = true :=
  Or.inl (by decide +kernel)

def cell905 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 17, 38], ![6, 90, 210, 210, 462], 6544985/10^8, 212948454/10^8⟩
theorem cell905_ok : cell905.linearCheck = true ∨ cell905.check = true :=
  Or.inr (by decide +kernel)

def cell906 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 18, 38], ![6, 90, 210, 222, 462], 6544985/10^8, 199875912/10^8⟩
theorem cell906_ok : cell906.linearCheck = true ∨ cell906.check = true :=
  Or.inl (by decide +kernel)

def cell907 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 18, 39], ![6, 90, 210, 222, 474], 6544985/10^8, 212183582/10^8⟩
theorem cell907_ok : cell907.linearCheck = true ∨ cell907.check = true :=
  Or.inl (by decide +kernel)

def cell908 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 19, 38], ![6, 90, 210, 234, 462], 6544985/10^8, 186990346/10^8⟩
theorem cell908_ok : cell908.linearCheck = true ∨ cell908.check = true :=
  Or.inl (by decide +kernel)

def cell909 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 19, 39], ![6, 90, 210, 234, 474], 6544985/10^8, 199350252/10^8⟩
theorem cell909_ok : cell909.linearCheck = true ∨ cell909.check = true :=
  Or.inl (by decide +kernel)

def cell910 : QuadraticCell :=
  ⟨48, ![0, 7, 17, 19, 40], ![6, 90, 210, 234, 486], 6544985/10^8, 212205922/10^8⟩
theorem cell910_ok : cell910.linearCheck = true ∨ cell910.check = true :=
  Or.inl (by decide +kernel)

def cell911 : QuadraticCell :=
  ⟨48, ![0, 7, 28, 30, 46], ![6, 90, 342, 366, 558], 6544985/10^8, 213125886/10^8⟩
theorem cell911_ok : cell911.linearCheck = true ∨ cell911.check = true :=
  Or.inr (by decide +kernel)

def cell912 : QuadraticCell :=
  ⟨48, ![0, 7, 28, 30, 47], ![6, 90, 342, 366, 570], 6544985/10^8, 211472618/10^8⟩
theorem cell912_ok : cell912.linearCheck = true ∨ cell912.check = true :=
  Or.inl (by decide +kernel)

def cell913 : QuadraticCell :=
  ⟨48, ![0, 7, 29, 30, 47], ![6, 90, 354, 366, 570], 6544985/10^8, 221723006/10^8⟩
theorem cell913_ok : cell913.linearCheck = true ∨ cell913.check = true :=
  Or.inr (by decide +kernel)

def cell914 : QuadraticCell :=
  ⟨48, ![0, 7, 30, 33, 42], ![6, 90, 366, 402, 510], 6544985/10^8, 274562480/10^8⟩
theorem cell914_ok : cell914.linearCheck = true ∨ cell914.check = true :=
  Or.inr (by decide +kernel)

def cell915 : QuadraticCell :=
  ⟨48, ![0, 7, 30, 33, 43], ![6, 90, 366, 402, 522], 6544985/10^8, 276088381/10^8⟩
theorem cell915_ok : cell915.linearCheck = true ∨ cell915.check = true :=
  Or.inr (by decide +kernel)

def cell916 : QuadraticCell :=
  ⟨48, ![0, 7, 30, 33, 44], ![6, 90, 366, 402, 534], 6544985/10^8, 276523250/10^8⟩
theorem cell916_ok : cell916.linearCheck = true ∨ cell916.check = true :=
  Or.inr (by decide +kernel)

def cell917 : QuadraticCell :=
  ⟨48, ![0, 7, 30, 33, 45], ![6, 90, 366, 402, 546], 6544985/10^8, 275864793/10^8⟩
theorem cell917_ok : cell917.linearCheck = true ∨ cell917.check = true :=
  Or.inr (by decide +kernel)

def cell918 : QuadraticCell :=
  ⟨48, ![0, 7, 30, 33, 46], ![6, 90, 366, 402, 558], 6544985/10^8, 274116481/10^8⟩
theorem cell918_ok : cell918.linearCheck = true ∨ cell918.check = true :=
  Or.inr (by decide +kernel)

def cell919 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 32, 42], ![6, 90, 378, 390, 510], 6544985/10^8, 274712063/10^8⟩
theorem cell919_ok : cell919.linearCheck = true ∨ cell919.check = true :=
  Or.inr (by decide +kernel)

def cell920 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 32, 43], ![6, 90, 378, 390, 522], 6544985/10^8, 276076778/10^8⟩
theorem cell920_ok : cell920.linearCheck = true ∨ cell920.check = true :=
  Or.inr (by decide +kernel)

def cell921 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 32, 44], ![6, 90, 378, 390, 534], 6544985/10^8, 276350082/10^8⟩
theorem cell921_ok : cell921.linearCheck = true ∨ cell921.check = true :=
  Or.inr (by decide +kernel)

def cell922 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 32, 45], ![6, 90, 378, 390, 546], 6544985/10^8, 275530532/10^8⟩
theorem cell922_ok : cell922.linearCheck = true ∨ cell922.check = true :=
  Or.inr (by decide +kernel)

def cell923 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 32, 46], ![6, 90, 378, 390, 558], 6544985/10^8, 273622451/10^8⟩
theorem cell923_ok : cell923.linearCheck = true ∨ cell923.check = true :=
  Or.inr (by decide +kernel)

def cell924 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 33, 42], ![6, 90, 378, 402, 510], 6544985/10^8, 287588806/10^8⟩
theorem cell924_ok : cell924.linearCheck = true ∨ cell924.check = true :=
  Or.inl (by decide +kernel)

def cell925 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 33, 43], ![6, 90, 378, 402, 522], 6544985/10^8, 289045948/10^8⟩
theorem cell925_ok : cell925.linearCheck = true ∨ cell925.check = true :=
  Or.inl (by decide +kernel)

def cell926 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 33, 44], ![6, 90, 378, 402, 534], 6544985/10^8, 289384186/10^8⟩
theorem cell926_ok : cell926.linearCheck = true ∨ cell926.check = true :=
  Or.inl (by decide +kernel)

def cell927 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 33, 45], ![6, 90, 378, 402, 546], 6544985/10^8, 288601652/10^8⟩
theorem cell927_ok : cell927.linearCheck = true ∨ cell927.check = true :=
  Or.inl (by decide +kernel)

def cell928 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 33, 46], ![6, 90, 378, 402, 558], 6544985/10^8, 286702666/10^8⟩
theorem cell928_ok : cell928.linearCheck = true ∨ cell928.check = true :=
  Or.inl (by decide +kernel)

def cell929 : QuadraticCell :=
  ⟨48, ![0, 7, 31, 33, 47], ![6, 90, 378, 402, 570], 6544985/10^8, 283697753/10^8⟩
theorem cell929_ok : cell929.linearCheck = true ∨ cell929.check = true :=
  Or.inl (by decide +kernel)

def cell930 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 32, 42], ![6, 90, 390, 390, 510], 6544985/10^8, 287777066/10^8⟩
theorem cell930_ok : cell930.linearCheck = true ∨ cell930.check = true :=
  Or.inl (by decide +kernel)

def cell931 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 32, 43], ![6, 90, 390, 390, 522], 6544985/10^8, 289157355/10^8⟩
theorem cell931_ok : cell931.linearCheck = true ∨ cell931.check = true :=
  Or.inl (by decide +kernel)

def cell932 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 32, 44], ![6, 90, 390, 390, 534], 6544985/10^8, 289418307/10^8⟩
theorem cell932_ok : cell932.linearCheck = true ∨ cell932.check = true :=
  Or.inl (by decide +kernel)

def cell933 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 32, 45], ![6, 90, 390, 390, 546], 6544985/10^8, 288558480/10^8⟩
theorem cell933_ok : cell933.linearCheck = true ∨ cell933.check = true :=
  Or.inl (by decide +kernel)

def cell934 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 33, 42], ![6, 90, 390, 402, 510], 6544985/10^8, 300658479/10^8⟩
theorem cell934_ok : cell934.linearCheck = true ∨ cell934.check = true :=
  Or.inl (by decide +kernel)

def cell935 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 33, 43], ![6, 90, 390, 402, 522], 6544985/10^8, 302126508/10^8⟩
theorem cell935_ok : cell935.linearCheck = true ∨ cell935.check = true :=
  Or.inl (by decide +kernel)

def cell936 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 33, 44], ![6, 90, 390, 402, 534], 6544985/10^8, 302450118/10^8⟩
theorem cell936_ok : cell936.linearCheck = true ∨ cell936.check = true :=
  Or.inl (by decide +kernel)

def cell937 : QuadraticCell :=
  ⟨48, ![0, 7, 32, 33, 45], ![6, 90, 390, 402, 546], 6544985/10^8, 301627442/10^8⟩
theorem cell937_ok : cell937.linearCheck = true ∨ cell937.check = true :=
  Or.inl (by decide +kernel)

def cell938 : QuadraticCell :=
  ⟨48, ![0, 7, 33, 33, 42], ![6, 90, 402, 402, 510], 6544985/10^8, 313556387/10^8⟩
theorem cell938_ok : cell938.linearCheck = true ∨ cell938.check = true :=
  Or.inl (by decide +kernel)

def cell939 : QuadraticCell :=
  ⟨48, ![0, 7, 33, 33, 43], ![6, 90, 402, 402, 522], 6544985/10^8, 315104876/10^8⟩
theorem cell939_ok : cell939.linearCheck = true ∨ cell939.check = true :=
  Or.inl (by decide +kernel)

def cell940 : QuadraticCell :=
  ⟨48, ![0, 7, 33, 33, 44], ![6, 90, 402, 402, 534], 6544985/10^8, 315485969/10^8⟩
theorem cell940_ok : cell940.linearCheck = true ∨ cell940.check = true :=
  Or.inl (by decide +kernel)

def cell941 : QuadraticCell :=
  ⟨48, ![0, 7, 33, 33, 45], ![6, 90, 402, 402, 546], 6544985/10^8, 314697373/10^8⟩
theorem cell941_ok : cell941.linearCheck = true ∨ cell941.check = true :=
  Or.inl (by decide +kernel)

def cell942 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 14, 24], ![6, 102, 150, 174, 294], 6544985/10^8, 303133769/10^8⟩
theorem cell942_ok : cell942.linearCheck = true ∨ cell942.check = true :=
  Or.inl (by decide +kernel)

def cell943 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 14, 25], ![6, 102, 150, 174, 306], 6544985/10^8, 291635129/10^8⟩
theorem cell943_ok : cell943.linearCheck = true ∨ cell943.check = true :=
  Or.inl (by decide +kernel)

def cell944 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 15, 24], ![6, 102, 150, 186, 294], 6544985/10^8, 294389648/10^8⟩
theorem cell944_ok : cell944.linearCheck = true ∨ cell944.check = true :=
  Or.inl (by decide +kernel)

def cell945 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 15, 25], ![6, 102, 150, 186, 306], 6544985/10^8, 282692059/10^8⟩
theorem cell945_ok : cell945.linearCheck = true ∨ cell945.check = true :=
  Or.inl (by decide +kernel)

def cell946 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 16, 24], ![6, 102, 150, 198, 294], 6544985/10^8, 284723239/10^8⟩
theorem cell946_ok : cell946.linearCheck = true ∨ cell946.check = true :=
  Or.inl (by decide +kernel)

def cell947 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 16, 25], ![6, 102, 150, 198, 306], 6544985/10^8, 272851268/10^8⟩
theorem cell947_ok : cell947.linearCheck = true ∨ cell947.check = true :=
  Or.inr (by decide +kernel)

def cell948 : QuadraticCell :=
  ⟨48, ![0, 8, 12, 17, 24], ![6, 102, 150, 210, 294], 6544985/10^8, 274211667/10^8⟩
theorem cell948_ok : cell948.linearCheck = true ∨ cell948.check = true :=
  Or.inr (by decide +kernel)

def cell949 : QuadraticCell :=
  ⟨48, ![0, 8, 13, 14, 24], ![6, 102, 162, 174, 294], 6544985/10^8, 297242793/10^8⟩
theorem cell949_ok : cell949.linearCheck = true ∨ cell949.check = true :=
  Or.inl (by decide +kernel)

def cell950 : QuadraticCell :=
  ⟨48, ![0, 8, 13, 14, 25], ![6, 102, 162, 174, 306], 6544985/10^8, 285506995/10^8⟩
theorem cell950_ok : cell950.linearCheck = true ∨ cell950.check = true :=
  Or.inl (by decide +kernel)

def cell951 : QuadraticCell :=
  ⟨48, ![0, 8, 13, 15, 24], ![6, 102, 162, 186, 294], 6544985/10^8, 288892723/10^8⟩
theorem cell951_ok : cell951.linearCheck = true ∨ cell951.check = true :=
  Or.inl (by decide +kernel)

def cell952 : QuadraticCell :=
  ⟨48, ![0, 8, 13, 15, 25], ![6, 102, 162, 186, 306], 6544985/10^8, 276963068/10^8⟩
theorem cell952_ok : cell952.linearCheck = true ∨ cell952.check = true :=
  Or.inr (by decide +kernel)

def cell953 : QuadraticCell :=
  ⟨48, ![0, 8, 13, 16, 24], ![6, 102, 162, 198, 294], 6544985/10^8, 279601896/10^8⟩
theorem cell953_ok : cell953.linearCheck = true ∨ cell953.check = true :=
  Or.inl (by decide +kernel)

def cell954 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 14, 24], ![6, 102, 174, 174, 294], 6544985/10^8, 290297204/10^8⟩
theorem cell954_ok : cell954.linearCheck = true ∨ cell954.check = true :=
  Or.inl (by decide +kernel)

def cell955 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 14, 25], ![6, 102, 174, 174, 306], 6544985/10^8, 278348881/10^8⟩
theorem cell955_ok : cell955.linearCheck = true ∨ cell955.check = true :=
  Or.inl (by decide +kernel)

def cell956 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 14, 37], ![6, 102, 174, 174, 450], 6544985/10^8, 273613508/10^8⟩
theorem cell956_ok : cell956.linearCheck = true ∨ cell956.check = true :=
  Or.inr (by decide +kernel)

def cell957 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 15, 24], ![6, 102, 174, 186, 294], 6544985/10^8, 282342827/10^8⟩
theorem cell957_ok : cell957.linearCheck = true ∨ cell957.check = true :=
  Or.inl (by decide +kernel)

def cell958 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 16, 24], ![6, 102, 174, 198, 294], 6544985/10^8, 273434146/10^8⟩
theorem cell958_ok : cell958.linearCheck = true ∨ cell958.check = true :=
  Or.inr (by decide +kernel)

def cell959 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 16, 29], ![6, 102, 174, 198, 354], 6544985/10^8, 223386175/10^8⟩
theorem cell959_ok : cell959.linearCheck = true ∨ cell959.check = true :=
  Or.inr (by decide +kernel)

def cell960 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 17, 28], ![6, 102, 174, 210, 342], 6544985/10^8, 219710644/10^8⟩
theorem cell960_ok : cell960.linearCheck = true ∨ cell960.check = true :=
  Or.inr (by decide +kernel)

def cell961 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 17, 29], ![6, 102, 174, 210, 354], 6544985/10^8, 212306170/10^8⟩
theorem cell961_ok : cell961.linearCheck = true ∨ cell961.check = true :=
  Or.inr (by decide +kernel)

def cell962 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 17, 34], ![6, 102, 174, 210, 414], 6544985/10^8, 210277416/10^8⟩
theorem cell962_ok : cell962.linearCheck = true ∨ cell962.check = true :=
  Or.inl (by decide +kernel)

def cell963 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 17, 35], ![6, 102, 174, 210, 426], 6544985/10^8, 217009513/10^8⟩
theorem cell963_ok : cell963.linearCheck = true ∨ cell963.check = true :=
  Or.inr (by decide +kernel)

def cell964 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 18, 28], ![6, 102, 174, 222, 342], 6544985/10^8, 208296584/10^8⟩
theorem cell964_ok : cell964.linearCheck = true ∨ cell964.check = true :=
  Or.inl (by decide +kernel)

def cell965 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 18, 29], ![6, 102, 174, 222, 354], 6544985/10^8, 200582343/10^8⟩
theorem cell965_ok : cell965.linearCheck = true ∨ cell965.check = true :=
  Or.inl (by decide +kernel)

def cell966 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 19, 28], ![6, 102, 174, 234, 342], 6544985/10^8, 196285325/10^8⟩
theorem cell966_ok : cell966.linearCheck = true ∨ cell966.check = true :=
  Or.inl (by decide +kernel)

def cell967 : QuadraticCell :=
  ⟨48, ![0, 8, 14, 19, 29], ![6, 102, 174, 234, 354], 6544985/10^8, 188314385/10^8⟩
theorem cell967_ok : cell967.linearCheck = true ∨ cell967.check = true :=
  Or.inl (by decide +kernel)

def cell968 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 15, 24], ![6, 102, 186, 186, 294], 6544985/10^8, 274781155/10^8⟩
theorem cell968_ok : cell968.linearCheck = true ∨ cell968.check = true :=
  Or.inr (by decide +kernel)

def cell969 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 16, 29], ![6, 102, 186, 198, 354], 6544985/10^8, 214541074/10^8⟩
theorem cell969_ok : cell969.linearCheck = true ∨ cell969.check = true :=
  Or.inr (by decide +kernel)

def cell970 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 16, 34], ![6, 102, 186, 198, 414], 6544985/10^8, 211637248/10^8⟩
theorem cell970_ok : cell970.linearCheck = true ∨ cell970.check = true :=
  Or.inl (by decide +kernel)

def cell971 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 16, 35], ![6, 102, 186, 198, 426], 6544985/10^8, 218202839/10^8⟩
theorem cell971_ok : cell971.linearCheck = true ∨ cell971.check = true :=
  Or.inr (by decide +kernel)

def cell972 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 17, 28], ![6, 102, 186, 210, 342], 6544985/10^8, 211703497/10^8⟩
theorem cell972_ok : cell972.linearCheck = true ∨ cell972.check = true :=
  Or.inl (by decide +kernel)

def cell973 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 17, 29], ![6, 102, 186, 210, 354], 6544985/10^8, 203791423/10^8⟩
theorem cell973_ok : cell973.linearCheck = true ∨ cell973.check = true :=
  Or.inl (by decide +kernel)

def cell974 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 17, 34], ![6, 102, 186, 210, 414], 6544985/10^8, 199122524/10^8⟩
theorem cell974_ok : cell974.linearCheck = true ∨ cell974.check = true :=
  Or.inl (by decide +kernel)

def cell975 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 17, 35], ![6, 102, 186, 210, 426], 6544985/10^8, 205499290/10^8⟩
theorem cell975_ok : cell975.linearCheck = true ∨ cell975.check = true :=
  Or.inl (by decide +kernel)

def cell976 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 17, 36], ![6, 102, 186, 210, 438], 6544985/10^8, 213849657/10^8⟩
theorem cell976_ok : cell976.linearCheck = true ∨ cell976.check = true :=
  Or.inr (by decide +kernel)

def cell977 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 18, 28], ![6, 102, 186, 222, 342], 6544985/10^8, 200622101/10^8⟩
theorem cell977_ok : cell977.linearCheck = true ∨ cell977.check = true :=
  Or.inl (by decide +kernel)

def cell978 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 18, 29], ![6, 102, 186, 222, 354], 6544985/10^8, 192370651/10^8⟩
theorem cell978_ok : cell978.linearCheck = true ∨ cell978.check = true :=
  Or.inl (by decide +kernel)

def cell979 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 19, 28], ![6, 102, 186, 234, 342], 6544985/10^8, 188907511/10^8⟩
theorem cell979_ok : cell979.linearCheck = true ∨ cell979.check = true :=
  Or.inl (by decide +kernel)

def cell980 : QuadraticCell :=
  ⟨48, ![0, 8, 15, 19, 29], ![6, 102, 186, 234, 354], 6544985/10^8, 180365899/10^8⟩
theorem cell980_ok : cell980.linearCheck = true ∨ cell980.check = true :=
  Or.inl (by decide +kernel)

def cell981 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 16, 28], ![6, 102, 198, 198, 342], 6544985/10^8, 212860834/10^8⟩
theorem cell981_ok : cell981.linearCheck = true ∨ cell981.check = true :=
  Or.inr (by decide +kernel)

def cell982 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 16, 29], ![6, 102, 198, 198, 354], 6544985/10^8, 204884459/10^8⟩
theorem cell982_ok : cell982.linearCheck = true ∨ cell982.check = true :=
  Or.inl (by decide +kernel)

def cell983 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 16, 34], ![6, 102, 198, 198, 414], 6544985/10^8, 199747761/10^8⟩
theorem cell983_ok : cell983.linearCheck = true ∨ cell983.check = true :=
  Or.inl (by decide +kernel)

def cell984 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 16, 35], ![6, 102, 198, 198, 426], 6544985/10^8, 206033571/10^8⟩
theorem cell984_ok : cell984.linearCheck = true ∨ cell984.check = true :=
  Or.inl (by decide +kernel)

def cell985 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 16, 36], ![6, 102, 198, 198, 438], 6544985/10^8, 214305113/10^8⟩
theorem cell985_ok : cell985.linearCheck = true ∨ cell985.check = true :=
  Or.inr (by decide +kernel)

def cell986 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 27], ![6, 102, 198, 210, 330], 6544985/10^8, 212877338/10^8⟩
theorem cell986_ok : cell986.linearCheck = true ∨ cell986.check = true :=
  Or.inr (by decide +kernel)

def cell987 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 28], ![6, 102, 198, 210, 342], 6544985/10^8, 202859765/10^8⟩
theorem cell987_ok : cell987.linearCheck = true ∨ cell987.check = true :=
  Or.inl (by decide +kernel)

def cell988 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 29], ![6, 102, 198, 210, 354], 6544985/10^8, 194473626/10^8⟩
theorem cell988_ok : cell988.linearCheck = true ∨ cell988.check = true :=
  Or.inl (by decide +kernel)

def cell989 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 34], ![6, 102, 198, 210, 414], 6544985/10^8, 187344337/10^8⟩
theorem cell989_ok : cell989.linearCheck = true ∨ cell989.check = true :=
  Or.inl (by decide +kernel)

def cell990 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 35], ![6, 102, 198, 210, 426], 6544985/10^8, 193407831/10^8⟩
theorem cell990_ok : cell990.linearCheck = true ∨ cell990.check = true :=
  Or.inl (by decide +kernel)

def cell991 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 36], ![6, 102, 198, 210, 438], 6544985/10^8, 201524064/10^8⟩
theorem cell991_ok : cell991.linearCheck = true ∨ cell991.check = true :=
  Or.inl (by decide +kernel)

def cell992 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 17, 37], ![6, 102, 198, 210, 450], 6544985/10^8, 211327077/10^8⟩
theorem cell992_ok : cell992.linearCheck = true ∨ cell992.check = true :=
  Or.inl (by decide +kernel)

def cell993 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 18, 26], ![6, 102, 198, 222, 318], 6544985/10^8, 213973455/10^8⟩
theorem cell993_ok : cell993.linearCheck = true ∨ cell993.check = true :=
  Or.inr (by decide +kernel)

def cell994 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 18, 27], ![6, 102, 198, 222, 330], 6544985/10^8, 202458869/10^8⟩
theorem cell994_ok : cell994.linearCheck = true ∨ cell994.check = true :=
  Or.inl (by decide +kernel)

def cell995 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 18, 38], ![6, 102, 198, 222, 462], 6544985/10^8, 209359794/10^8⟩
theorem cell995_ok : cell995.linearCheck = true ∨ cell995.check = true :=
  Or.inl (by decide +kernel)

def cell996 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 19, 26], ![6, 102, 198, 234, 318], 6544985/10^8, 203065402/10^8⟩
theorem cell996_ok : cell996.linearCheck = true ∨ cell996.check = true :=
  Or.inl (by decide +kernel)

def cell997 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 19, 27], ![6, 102, 198, 234, 330], 6544985/10^8, 191341617/10^8⟩
theorem cell997_ok : cell997.linearCheck = true ∨ cell997.check = true :=
  Or.inl (by decide +kernel)

def cell998 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 19, 38], ![6, 102, 198, 234, 462], 6544985/10^8, 196368670/10^8⟩
theorem cell998_ok : cell998.linearCheck = true ∨ cell998.check = true :=
  Or.inl (by decide +kernel)

def cell999 : QuadraticCell :=
  ⟨48, ![0, 8, 16, 19, 39], ![6, 102, 198, 234, 474], 6544985/10^8, 208465853/10^8⟩
theorem cell999_ok : cell999.linearCheck = true ∨ cell999.check = true :=
  Or.inl (by decide +kernel)

def cell1000 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 26], ![6, 102, 210, 210, 318], 6544985/10^8, 215160597/10^8⟩
theorem cell1000_ok : cell1000.linearCheck = true ∨ cell1000.check = true :=
  Or.inr (by decide +kernel)

def cell1001 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 27], ![6, 102, 210, 210, 330], 6544985/10^8, 203609061/10^8⟩
theorem cell1001_ok : cell1001.linearCheck = true ∨ cell1001.check = true :=
  Or.inl (by decide +kernel)

def cell1002 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 28], ![6, 102, 210, 210, 342], 6544985/10^8, 193226912/10^8⟩
theorem cell1002_ok : cell1002.linearCheck = true ∨ cell1002.check = true :=
  Or.inl (by decide +kernel)

def cell1003 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 29], ![6, 102, 210, 210, 354], 6544985/10^8, 184403216/10^8⟩
theorem cell1003_ok : cell1003.linearCheck = true ∨ cell1003.check = true :=
  Or.inl (by decide +kernel)

def cell1004 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 34], ![6, 102, 210, 210, 414], 6544985/10^8, 175039535/10^8⟩
theorem cell1004_ok : cell1004.linearCheck = true ∨ cell1004.check = true :=
  Or.inl (by decide +kernel)

def cell1005 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 35], ![6, 102, 210, 210, 426], 6544985/10^8, 180846763/10^8⟩
theorem cell1005_ok : cell1005.linearCheck = true ∨ cell1005.check = true :=
  Or.inl (by decide +kernel)

def cell1006 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 36], ![6, 102, 210, 210, 438], 6544985/10^8, 188784059/10^8⟩
theorem cell1006_ok : cell1006.linearCheck = true ∨ cell1006.check = true :=
  Or.inl (by decide +kernel)

def cell1007 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 37], ![6, 102, 210, 210, 450], 6544985/10^8, 198469764/10^8⟩
theorem cell1007_ok : cell1007.linearCheck = true ∨ cell1007.check = true :=
  Or.inl (by decide +kernel)

def cell1008 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 17, 38], ![6, 102, 210, 210, 462], 6544985/10^8, 209508599/10^8⟩
theorem cell1008_ok : cell1008.linearCheck = true ∨ cell1008.check = true :=
  Or.inl (by decide +kernel)

def cell1009 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 18, 26], ![6, 102, 210, 222, 318], 6544985/10^8, 205366104/10^8⟩
theorem cell1009_ok : cell1009.linearCheck = true ∨ cell1009.check = true :=
  Or.inl (by decide +kernel)

def cell1010 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 18, 27], ![6, 102, 210, 222, 330], 6544985/10^8, 193568489/10^8⟩
theorem cell1010_ok : cell1010.linearCheck = true ∨ cell1010.check = true :=
  Or.inl (by decide +kernel)

def cell1011 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 18, 38], ![6, 102, 210, 222, 462], 6544985/10^8, 196432580/10^8⟩
theorem cell1011_ok : cell1011.linearCheck = true ∨ cell1011.check = true :=
  Or.inl (by decide +kernel)

def cell1012 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 18, 39], ![6, 102, 210, 222, 474], 6544985/10^8, 208444067/10^8⟩
theorem cell1012_ok : cell1012.linearCheck = true ∨ cell1012.check = true :=
  Or.inl (by decide +kernel)

def cell1013 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 19, 26], ![6, 102, 210, 234, 318], 6544985/10^8, 194824793/10^8⟩
theorem cell1013_ok : cell1013.linearCheck = true ∨ cell1013.check = true :=
  Or.inl (by decide +kernel)

def cell1014 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 19, 27], ![6, 102, 210, 234, 330], 6544985/10^8, 182815005/10^8⟩
theorem cell1014_ok : cell1014.linearCheck = true ∨ cell1014.check = true :=
  Or.inl (by decide +kernel)

def cell1015 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 19, 38], ![6, 102, 210, 234, 462], 6544985/10^8, 183426919/10^8⟩
theorem cell1015_ok : cell1015.linearCheck = true ∨ cell1015.check = true :=
  Or.inl (by decide +kernel)

def cell1016 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 19, 39], ![6, 102, 210, 234, 474], 6544985/10^8, 195479530/10^8⟩
theorem cell1016_ok : cell1016.linearCheck = true ∨ cell1016.check = true :=
  Or.inl (by decide +kernel)

def cell1017 : QuadraticCell :=
  ⟨48, ![0, 8, 17, 19, 40], ![6, 102, 210, 234, 486], 6544985/10^8, 208163335/10^8⟩
theorem cell1017_ok : cell1017.linearCheck = true ∨ cell1017.check = true :=
  Or.inl (by decide +kernel)

def cell1018 : QuadraticCell :=
  ⟨48, ![0, 8, 18, 18, 26], ![6, 102, 222, 222, 318], 6544985/10^8, 195955597/10^8⟩
theorem cell1018_ok : cell1018.linearCheck = true ∨ cell1018.check = true :=
  Or.inl (by decide +kernel)

def cell1019 : QuadraticCell :=
  ⟨48, ![0, 8, 18, 18, 27], ![6, 102, 222, 222, 330], 6544985/10^8, 183910511/10^8⟩
theorem cell1019_ok : cell1019.linearCheck = true ∨ cell1019.check = true :=
  Or.inl (by decide +kernel)

def cell1020 : QuadraticCell :=
  ⟨48, ![0, 8, 18, 19, 26], ![6, 102, 222, 234, 318], 6544985/10^8, 185793803/10^8⟩
theorem cell1020_ok : cell1020.linearCheck = true ∨ cell1020.check = true :=
  Or.inl (by decide +kernel)

def cell1021 : QuadraticCell :=
  ⟨48, ![0, 8, 18, 19, 27], ![6, 102, 222, 234, 330], 6544985/10^8, 173536509/10^8⟩
theorem cell1021_ok : cell1021.linearCheck = true ∨ cell1021.check = true :=
  Or.inl (by decide +kernel)

def cell1022 : QuadraticCell :=
  ⟨48, ![0, 8, 19, 19, 26], ![6, 102, 234, 234, 318], 6544985/10^8, 176017851/10^8⟩
theorem cell1022_ok : cell1022.linearCheck = true ∨ cell1022.check = true :=
  Or.inl (by decide +kernel)

def cell1023 : QuadraticCell :=
  ⟨48, ![0, 8, 19, 19, 27], ![6, 102, 234, 234, 330], 6544985/10^8, 163551122/10^8⟩
theorem cell1023_ok : cell1023.linearCheck = true ∨ cell1023.check = true :=
  Or.inl (by decide +kernel)

def cell1024 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 38], ![6, 102, 342, 366, 462], 6544985/10^8, 181226123/10^8⟩
theorem cell1024_ok : cell1024.linearCheck = true ∨ cell1024.check = true :=
  Or.inl (by decide +kernel)

def cell1025 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 39], ![6, 102, 342, 366, 474], 6544985/10^8, 186525865/10^8⟩
theorem cell1025_ok : cell1025.linearCheck = true ∨ cell1025.check = true :=
  Or.inl (by decide +kernel)

def cell1026 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 40], ![6, 102, 342, 366, 486], 6544985/10^8, 191026902/10^8⟩
theorem cell1026_ok : cell1026.linearCheck = true ∨ cell1026.check = true :=
  Or.inl (by decide +kernel)

def cell1027 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 41], ![6, 102, 342, 366, 498], 6544985/10^8, 194709960/10^8⟩
theorem cell1027_ok : cell1027.linearCheck = true ∨ cell1027.check = true :=
  Or.inl (by decide +kernel)

def cell1028 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 42], ![6, 102, 342, 366, 510], 6544985/10^8, 197559262/10^8⟩
theorem cell1028_ok : cell1028.linearCheck = true ∨ cell1028.check = true :=
  Or.inl (by decide +kernel)

def cell1029 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 43], ![6, 102, 342, 366, 522], 6544985/10^8, 199562608/10^8⟩
theorem cell1029_ok : cell1029.linearCheck = true ∨ cell1029.check = true :=
  Or.inl (by decide +kernel)

def cell1030 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 44], ![6, 102, 342, 366, 534], 6544985/10^8, 200711419/10^8⟩
theorem cell1030_ok : cell1030.linearCheck = true ∨ cell1030.check = true :=
  Or.inl (by decide +kernel)

def cell1031 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 30, 45], ![6, 102, 342, 366, 546], 6544985/10^8, 201000776/10^8⟩
theorem cell1031_ok : cell1031.linearCheck = true ∨ cell1031.check = true :=
  Or.inl (by decide +kernel)

def cell1032 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 38], ![6, 102, 342, 378, 462], 6544985/10^8, 194188693/10^8⟩
theorem cell1032_ok : cell1032.linearCheck = true ∨ cell1032.check = true :=
  Or.inl (by decide +kernel)

def cell1033 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 39], ![6, 102, 342, 378, 474], 6544985/10^8, 199572899/10^8⟩
theorem cell1033_ok : cell1033.linearCheck = true ∨ cell1033.check = true :=
  Or.inl (by decide +kernel)

def cell1034 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 40], ![6, 102, 342, 378, 486], 6544985/10^8, 204107024/10^8⟩
theorem cell1034_ok : cell1034.linearCheck = true ∨ cell1034.check = true :=
  Or.inl (by decide +kernel)

def cell1035 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 41], ![6, 102, 342, 378, 498], 6544985/10^8, 207771359/10^8⟩
theorem cell1035_ok : cell1035.linearCheck = true ∨ cell1035.check = true :=
  Or.inl (by decide +kernel)

def cell1036 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 42], ![6, 102, 342, 378, 510], 6544985/10^8, 210549990/10^8⟩
theorem cell1036_ok : cell1036.linearCheck = true ∨ cell1036.check = true :=
  Or.inl (by decide +kernel)

def cell1037 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 43], ![6, 102, 342, 378, 522], 6544985/10^8, 212430861/10^8⟩
theorem cell1037_ok : cell1037.linearCheck = true ∨ cell1037.check = true :=
  Or.inr (by decide +kernel)

def cell1038 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 44], ![6, 102, 342, 378, 534], 6544985/10^8, 213405818/10^8⟩
theorem cell1038_ok : cell1038.linearCheck = true ∨ cell1038.check = true :=
  Or.inr (by decide +kernel)

def cell1039 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 31, 45], ![6, 102, 342, 378, 546], 6544985/10^8, 213470635/10^8⟩
theorem cell1039_ok : cell1039.linearCheck = true ∨ cell1039.check = true :=
  Or.inr (by decide +kernel)

def cell1040 : QuadraticCell :=
  ⟨48, ![0, 8, 28, 32, 40], ![6, 102, 342, 390, 486], 6544985/10^8, 217068383/10^8⟩
theorem cell1040_ok : cell1040.linearCheck = true ∨ cell1040.check = true :=
  Or.inr (by decide +kernel)

def cell1041 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 38], ![6, 102, 354, 366, 462], 6544985/10^8, 194215167/10^8⟩
theorem cell1041_ok : cell1041.linearCheck = true ∨ cell1041.check = true :=
  Or.inl (by decide +kernel)

def cell1042 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 39], ![6, 102, 354, 366, 474], 6544985/10^8, 199391803/10^8⟩
theorem cell1042_ok : cell1042.linearCheck = true ∨ cell1042.check = true :=
  Or.inl (by decide +kernel)

def cell1043 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 40], ![6, 102, 354, 366, 486], 6544985/10^8, 203718278/10^8⟩
theorem cell1043_ok : cell1043.linearCheck = true ∨ cell1043.check = true :=
  Or.inl (by decide +kernel)

def cell1044 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 41], ![6, 102, 354, 366, 498], 6544985/10^8, 207175838/10^8⟩
theorem cell1044_ok : cell1044.linearCheck = true ∨ cell1044.check = true :=
  Or.inl (by decide +kernel)

def cell1045 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 42], ![6, 102, 354, 366, 510], 6544985/10^8, 209749505/10^8⟩
theorem cell1045_ok : cell1045.linearCheck = true ∨ cell1045.check = true :=
  Or.inl (by decide +kernel)

def cell1046 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 43], ![6, 102, 354, 366, 522], 6544985/10^8, 211428138/10^8⟩
theorem cell1046_ok : cell1046.linearCheck = true ∨ cell1046.check = true :=
  Or.inl (by decide +kernel)

def cell1047 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 44], ![6, 102, 354, 366, 534], 6544985/10^8, 212204478/10^8⟩
theorem cell1047_ok : cell1047.linearCheck = true ∨ cell1047.check = true :=
  Or.inl (by decide +kernel)

def cell1048 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 30, 45], ![6, 102, 354, 366, 546], 6544985/10^8, 212075166/10^8⟩
theorem cell1048_ok : cell1048.linearCheck = true ∨ cell1048.check = true :=
  Or.inl (by decide +kernel)

def cell1049 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 31, 38], ![6, 102, 354, 378, 462], 6544985/10^8, 207162779/10^8⟩
theorem cell1049_ok : cell1049.linearCheck = true ∨ cell1049.check = true :=
  Or.inl (by decide +kernel)

def cell1050 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 31, 39], ![6, 102, 354, 378, 474], 6544985/10^8, 212426645/10^8⟩
theorem cell1050_ok : cell1050.linearCheck = true ∨ cell1050.check = true :=
  Or.inr (by decide +kernel)

def cell1051 : QuadraticCell :=
  ⟨48, ![0, 8, 29, 31, 40], ![6, 102, 354, 378, 486], 6544985/10^8, 216795023/10^8⟩
theorem cell1051_ok : cell1051.linearCheck = true ∨ cell1051.check = true :=
  Or.inr (by decide +kernel)

def cell1052 : QuadraticCell :=
  ⟨48, ![0, 8, 30, 30, 38], ![6, 102, 366, 366, 462], 6544985/10^8, 207294115/10^8⟩
theorem cell1052_ok : cell1052.linearCheck = true ∨ cell1052.check = true :=
  Or.inl (by decide +kernel)

def cell1053 : QuadraticCell :=
  ⟨48, ![0, 8, 30, 30, 39], ![6, 102, 366, 366, 474], 6544985/10^8, 212460270/10^8⟩
theorem cell1053_ok : cell1053.linearCheck = true ∨ cell1053.check = true :=
  Or.inr (by decide +kernel)

def cell1054 : QuadraticCell :=
  ⟨48, ![0, 8, 30, 30, 40], ![6, 102, 366, 366, 486], 6544985/10^8, 216730205/10^8⟩
theorem cell1054_ok : cell1054.linearCheck = true ∨ cell1054.check = true :=
  Or.inr (by decide +kernel)

def cell1055 : QuadraticCell :=
  ⟨48, ![0, 8, 31, 33, 42], ![6, 102, 378, 402, 510], 6544985/10^8, 274520176/10^8⟩
theorem cell1055_ok : cell1055.linearCheck = true ∨ cell1055.check = true :=
  Or.inr (by decide +kernel)

def cell1056 : QuadraticCell :=
  ⟨48, ![0, 8, 31, 33, 43], ![6, 102, 378, 402, 522], 6544985/10^8, 275965395/10^8⟩
theorem cell1056_ok : cell1056.linearCheck = true ∨ cell1056.check = true :=
  Or.inr (by decide +kernel)

def cell1057 : QuadraticCell :=
  ⟨48, ![0, 8, 31, 33, 44], ![6, 102, 378, 402, 534], 6544985/10^8, 276319645/10^8⟩
theorem cell1057_ok : cell1057.linearCheck = true ∨ cell1057.check = true :=
  Or.inr (by decide +kernel)

def cell1058 : QuadraticCell :=
  ⟨48, ![0, 8, 31, 33, 45], ![6, 102, 378, 402, 546], 6544985/10^8, 275581058/10^8⟩
theorem cell1058_ok : cell1058.linearCheck = true ∨ cell1058.check = true :=
  Or.inr (by decide +kernel)

def cell1059 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 32, 42], ![6, 102, 390, 390, 510], 6544985/10^8, 274712063/10^8⟩
theorem cell1059_ok : cell1059.linearCheck = true ∨ cell1059.check = true :=
  Or.inr (by decide +kernel)

def cell1060 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 32, 43], ![6, 102, 390, 390, 522], 6544985/10^8, 276076778/10^8⟩
theorem cell1060_ok : cell1060.linearCheck = true ∨ cell1060.check = true :=
  Or.inr (by decide +kernel)

def cell1061 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 32, 44], ![6, 102, 390, 390, 534], 6544985/10^8, 276350082/10^8⟩
theorem cell1061_ok : cell1061.linearCheck = true ∨ cell1061.check = true :=
  Or.inr (by decide +kernel)

def cell1062 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 32, 45], ![6, 102, 390, 390, 546], 6544985/10^8, 275530532/10^8⟩
theorem cell1062_ok : cell1062.linearCheck = true ∨ cell1062.check = true :=
  Or.inr (by decide +kernel)

def cell1063 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 33, 40], ![6, 102, 390, 402, 486], 6544985/10^8, 281356275/10^8⟩
theorem cell1063_ok : cell1063.linearCheck = true ∨ cell1063.check = true :=
  Or.inl (by decide +kernel)

def cell1064 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 33, 41], ![6, 102, 390, 402, 498], 6544985/10^8, 285020816/10^8⟩
theorem cell1064_ok : cell1064.linearCheck = true ∨ cell1064.check = true :=
  Or.inl (by decide +kernel)

def cell1065 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 33, 42], ![6, 102, 390, 402, 510], 6544985/10^8, 287588806/10^8⟩
theorem cell1065_ok : cell1065.linearCheck = true ∨ cell1065.check = true :=
  Or.inl (by decide +kernel)

def cell1066 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 33, 43], ![6, 102, 390, 402, 522], 6544985/10^8, 289045948/10^8⟩
theorem cell1066_ok : cell1066.linearCheck = true ∨ cell1066.check = true :=
  Or.inl (by decide +kernel)

def cell1067 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 33, 44], ![6, 102, 390, 402, 534], 6544985/10^8, 289384186/10^8⟩
theorem cell1067_ok : cell1067.linearCheck = true ∨ cell1067.check = true :=
  Or.inl (by decide +kernel)

def cell1068 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 33, 45], ![6, 102, 390, 402, 546], 6544985/10^8, 288601652/10^8⟩
theorem cell1068_ok : cell1068.linearCheck = true ∨ cell1068.check = true :=
  Or.inl (by decide +kernel)

def cell1069 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 34, 42], ![6, 102, 390, 414, 510], 6544985/10^8, 300096523/10^8⟩
theorem cell1069_ok : cell1069.linearCheck = true ∨ cell1069.check = true :=
  Or.inl (by decide +kernel)

def cell1070 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 34, 43], ![6, 102, 390, 414, 522], 6544985/10^8, 301710323/10^8⟩
theorem cell1070_ok : cell1070.linearCheck = true ∨ cell1070.check = true :=
  Or.inl (by decide +kernel)

def cell1071 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 34, 44], ![6, 102, 390, 414, 534], 6544985/10^8, 302180964/10^8⟩
theorem cell1071_ok : cell1071.linearCheck = true ∨ cell1071.check = true :=
  Or.inl (by decide +kernel)

def cell1072 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 34, 45], ![6, 102, 390, 414, 546], 6544985/10^8, 301505736/10^8⟩
theorem cell1072_ok : cell1072.linearCheck = true ∨ cell1072.check = true :=
  Or.inl (by decide +kernel)

def cell1073 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 34, 46], ![6, 102, 390, 414, 558], 6544985/10^8, 299688527/10^8⟩
theorem cell1073_ok : cell1073.linearCheck = true ∨ cell1073.check = true :=
  Or.inl (by decide +kernel)

def cell1074 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 34, 47], ![6, 102, 390, 414, 570], 6544985/10^8, 296739857/10^8⟩
theorem cell1074_ok : cell1074.linearCheck = true ∨ cell1074.check = true :=
  Or.inl (by decide +kernel)

def cell1075 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 35, 42], ![6, 102, 390, 426, 510], 6544985/10^8, 312078119/10^8⟩
theorem cell1075_ok : cell1075.linearCheck = true ∨ cell1075.check = true :=
  Or.inl (by decide +kernel)

def cell1076 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 35, 43], ![6, 102, 390, 426, 522], 6544985/10^8, 313902932/10^8⟩
theorem cell1076_ok : cell1076.linearCheck = true ∨ cell1076.check = true :=
  Or.inl (by decide +kernel)

def cell1077 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 35, 44], ![6, 102, 390, 426, 534], 6544985/10^8, 314563544/10^8⟩
theorem cell1077_ok : cell1077.linearCheck = true ∨ cell1077.check = true :=
  Or.inl (by decide +kernel)

def cell1078 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 35, 45], ![6, 102, 390, 426, 546], 6544985/10^8, 314055992/10^8⟩
theorem cell1078_ok : cell1078.linearCheck = true ∨ cell1078.check = true :=
  Or.inl (by decide +kernel)

def cell1079 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 35, 46], ![6, 102, 390, 426, 558], 6544985/10^8, 312383319/10^8⟩
theorem cell1079_ok : cell1079.linearCheck = true ∨ cell1079.check = true :=
  Or.inl (by decide +kernel)

def cell1080 : QuadraticCell :=
  ⟨48, ![0, 8, 32, 35, 47], ![6, 102, 390, 426, 570], 6544985/10^8, 309555597/10^8⟩
theorem cell1080_ok : cell1080.linearCheck = true ∨ cell1080.check = true :=
  Or.inl (by decide +kernel)

def cell1081 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 33, 40], ![6, 102, 402, 402, 486], 6544985/10^8, 294010380/10^8⟩
theorem cell1081_ok : cell1081.linearCheck = true ∨ cell1081.check = true :=
  Or.inl (by decide +kernel)

def cell1082 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 33, 41], ![6, 102, 402, 402, 498], 6544985/10^8, 297806511/10^8⟩
theorem cell1082_ok : cell1082.linearCheck = true ∨ cell1082.check = true :=
  Or.inl (by decide +kernel)

def cell1083 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 33, 42], ![6, 102, 402, 402, 510], 6544985/10^8, 300483161/10^8⟩
theorem cell1083_ok : cell1083.linearCheck = true ∨ cell1083.check = true :=
  Or.inl (by decide +kernel)

def cell1084 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 33, 43], ![6, 102, 402, 402, 522], 6544985/10^8, 302024731/10^8⟩
theorem cell1084_ok : cell1084.linearCheck = true ∨ cell1084.check = true :=
  Or.inl (by decide +kernel)

def cell1085 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 33, 44], ![6, 102, 402, 402, 534], 6544985/10^8, 302422307/10^8⟩
theorem cell1085_ok : cell1085.linearCheck = true ∨ cell1085.check = true :=
  Or.inl (by decide +kernel)

def cell1086 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 33, 45], ![6, 102, 402, 402, 546], 6544985/10^8, 301673596/10^8⟩
theorem cell1086_ok : cell1086.linearCheck = true ∨ cell1086.check = true :=
  Or.inl (by decide +kernel)

def cell1087 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 34, 42], ![6, 102, 402, 414, 510], 6544985/10^8, 313017588/10^8⟩
theorem cell1087_ok : cell1087.linearCheck = true ∨ cell1087.check = true :=
  Or.inl (by decide +kernel)

def cell1088 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 34, 43], ![6, 102, 402, 414, 522], 6544985/10^8, 314705855/10^8⟩
theorem cell1088_ok : cell1088.linearCheck = true ∨ cell1088.check = true :=
  Or.inl (by decide +kernel)

def cell1089 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 34, 44], ![6, 102, 402, 414, 534], 6544985/10^8, 315227946/10^8⟩
theorem cell1089_ok : cell1089.linearCheck = true ∨ cell1089.check = true :=
  Or.inl (by decide +kernel)

def cell1090 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 34, 45], ![6, 102, 402, 414, 546], 6544985/10^8, 314580723/10^8⟩
theorem cell1090_ok : cell1090.linearCheck = true ∨ cell1090.check = true :=
  Or.inl (by decide +kernel)

def cell1091 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 34, 46], ![6, 102, 402, 414, 558], 6544985/10^8, 312768076/10^8⟩
theorem cell1091_ok : cell1091.linearCheck = true ∨ cell1091.check = true :=
  Or.inl (by decide +kernel)

def cell1092 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 34, 47], ![6, 102, 402, 414, 570], 6544985/10^8, 309800952/10^8⟩
theorem cell1092_ok : cell1092.linearCheck = true ∨ cell1092.check = true :=
  Or.inl (by decide +kernel)

def cell1093 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 35, 42], ![6, 102, 402, 426, 510], 6544985/10^8, 325031360/10^8⟩
theorem cell1093_ok : cell1093.linearCheck = true ∨ cell1093.check = true :=
  Or.inl (by decide +kernel)

def cell1094 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 35, 43], ![6, 102, 402, 426, 522], 6544985/10^8, 326919336/10^8⟩
theorem cell1094_ok : cell1094.linearCheck = true ∨ cell1094.check = true :=
  Or.inl (by decide +kernel)

def cell1095 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 35, 44], ![6, 102, 402, 426, 534], 6544985/10^8, 327621873/10^8⟩
theorem cell1095_ok : cell1095.linearCheck = true ∨ cell1095.check = true :=
  Or.inl (by decide +kernel)

def cell1096 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 35, 45], ![6, 102, 402, 426, 546], 6544985/10^8, 327134582/10^8⟩
theorem cell1096_ok : cell1096.linearCheck = true ∨ cell1096.check = true :=
  Or.inl (by decide +kernel)

def cell1097 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 35, 46], ![6, 102, 402, 426, 558], 6544985/10^8, 325460503/10^8⟩
theorem cell1097_ok : cell1097.linearCheck = true ∨ cell1097.check = true :=
  Or.inl (by decide +kernel)

def cell1098 : QuadraticCell :=
  ⟨48, ![0, 8, 33, 35, 47], ![6, 102, 402, 426, 570], 6544985/10^8, 322610136/10^8⟩
theorem cell1098_ok : cell1098.linearCheck = true ∨ cell1098.check = true :=
  Or.inl (by decide +kernel)

def cell1099 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 14, 24], ![6, 114, 150, 174, 294], 6544985/10^8, 303899838/10^8⟩
theorem cell1099_ok : cell1099.linearCheck = true ∨ cell1099.check = true :=
  Or.inl (by decide +kernel)

def cell1100 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 14, 25], ![6, 114, 150, 174, 306], 6544985/10^8, 292138623/10^8⟩
theorem cell1100_ok : cell1100.linearCheck = true ∨ cell1100.check = true :=
  Or.inl (by decide +kernel)

def cell1101 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 15, 24], ![6, 114, 150, 186, 294], 6544985/10^8, 295588007/10^8⟩
theorem cell1101_ok : cell1101.linearCheck = true ∨ cell1101.check = true :=
  Or.inl (by decide +kernel)

def cell1102 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 15, 25], ![6, 114, 150, 186, 306], 6544985/10^8, 283638331/10^8⟩
theorem cell1102_ok : cell1102.linearCheck = true ∨ cell1102.check = true :=
  Or.inl (by decide +kernel)

def cell1103 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 16, 24], ![6, 114, 150, 198, 294], 6544985/10^8, 286326124/10^8⟩
theorem cell1103_ok : cell1103.linearCheck = true ∨ cell1103.check = true :=
  Or.inl (by decide +kernel)

def cell1104 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 16, 25], ![6, 114, 150, 198, 306], 6544985/10^8, 274211668/10^8⟩
theorem cell1104_ok : cell1104.linearCheck = true ∨ cell1104.check = true :=
  Or.inr (by decide +kernel)

def cell1105 : QuadraticCell :=
  ⟨48, ![0, 9, 12, 17, 24], ![6, 114, 150, 210, 294], 6544985/10^8, 276185568/10^8⟩
theorem cell1105_ok : cell1105.linearCheck = true ∨ cell1105.check = true :=
  Or.inr (by decide +kernel)

def cell1106 : QuadraticCell :=
  ⟨48, ![0, 9, 13, 14, 24], ![6, 114, 162, 174, 294], 6544985/10^8, 298520797/10^8⟩
theorem cell1106_ok : cell1106.linearCheck = true ∨ cell1106.check = true :=
  Or.inl (by decide +kernel)

def cell1107 : QuadraticCell :=
  ⟨48, ![0, 9, 13, 14, 25], ![6, 114, 162, 174, 306], 6544985/10^8, 286538880/10^8⟩
theorem cell1107_ok : cell1107.linearCheck = true ∨ cell1107.check = true :=
  Or.inl (by decide +kernel)

def cell1108 : QuadraticCell :=
  ⟨48, ![0, 9, 13, 15, 24], ![6, 114, 162, 186, 294], 6544985/10^8, 290624104/10^8⟩
theorem cell1108_ok : cell1108.linearCheck = true ∨ cell1108.check = true :=
  Or.inl (by decide +kernel)

def cell1109 : QuadraticCell :=
  ⟨48, ![0, 9, 13, 15, 25], ![6, 114, 162, 186, 306], 6544985/10^8, 278461492/10^8⟩
theorem cell1109_ok : cell1109.linearCheck = true ∨ cell1109.check = true :=
  Or.inl (by decide +kernel)

def cell1110 : QuadraticCell :=
  ⟨48, ![0, 9, 13, 16, 24], ![6, 114, 162, 198, 294], 6544985/10^8, 281760369/10^8⟩
theorem cell1110_ok : cell1110.linearCheck = true ∨ cell1110.check = true :=
  Or.inl (by decide +kernel)

def cell1111 : QuadraticCell :=
  ⟨48, ![0, 9, 13, 17, 24], ![6, 114, 162, 210, 294], 6544985/10^8, 271994638/10^8⟩
theorem cell1111_ok : cell1111.linearCheck = true ∨ cell1111.check = true :=
  Or.inr (by decide +kernel)

def cell1112 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 14, 24], ![6, 114, 174, 174, 294], 6544985/10^8, 292070787/10^8⟩
theorem cell1112_ok : cell1112.linearCheck = true ∨ cell1112.check = true :=
  Or.inl (by decide +kernel)

def cell1113 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 14, 25], ![6, 114, 174, 174, 306], 6544985/10^8, 279892613/10^8⟩
theorem cell1113_ok : cell1113.linearCheck = true ∨ cell1113.check = true :=
  Or.inl (by decide +kernel)

def cell1114 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 14, 26], ![6, 114, 174, 174, 318], 6544985/10^8, 268572303/10^8⟩
theorem cell1114_ok : cell1114.linearCheck = true ∨ cell1114.check = true :=
  Or.inr (by decide +kernel)

def cell1115 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 15, 24], ![6, 114, 174, 186, 294], 6544985/10^8, 284591507/10^8⟩
theorem cell1115_ok : cell1115.linearCheck = true ∨ cell1115.check = true :=
  Or.inl (by decide +kernel)

def cell1116 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 15, 25], ![6, 114, 174, 186, 306], 6544985/10^8, 272241484/10^8⟩
theorem cell1116_ok : cell1116.linearCheck = true ∨ cell1116.check = true :=
  Or.inr (by decide +kernel)

def cell1117 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 16, 24], ![6, 114, 174, 198, 294], 6544985/10^8, 276132953/10^8⟩
theorem cell1117_ok : cell1117.linearCheck = true ∨ cell1117.check = true :=
  Or.inr (by decide +kernel)

def cell1118 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 16, 34], ![6, 114, 174, 198, 414], 6544985/10^8, 219804789/10^8⟩
theorem cell1118_ok : cell1118.linearCheck = true ∨ cell1118.check = true :=
  Or.inr (by decide +kernel)

def cell1119 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 17, 28], ![6, 114, 174, 210, 342], 6544985/10^8, 221436571/10^8⟩
theorem cell1119_ok : cell1119.linearCheck = true ∨ cell1119.check = true :=
  Or.inr (by decide +kernel)

def cell1120 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 17, 29], ![6, 114, 174, 210, 354], 6544985/10^8, 213398545/10^8⟩
theorem cell1120_ok : cell1120.linearCheck = true ∨ cell1120.check = true :=
  Or.inr (by decide +kernel)

def cell1121 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 17, 34], ![6, 114, 174, 210, 414], 6544985/10^8, 207398548/10^8⟩
theorem cell1121_ok : cell1121.linearCheck = true ∨ cell1121.check = true :=
  Or.inl (by decide +kernel)

def cell1122 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 17, 35], ![6, 114, 174, 210, 426], 6544985/10^8, 213448237/10^8⟩
theorem cell1122_ok : cell1122.linearCheck = true ∨ cell1122.check = true :=
  Or.inr (by decide +kernel)

def cell1123 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 18, 28], ![6, 114, 174, 222, 342], 6544985/10^8, 210427687/10^8⟩
theorem cell1123_ok : cell1123.linearCheck = true ∨ cell1123.check = true :=
  Or.inl (by decide +kernel)

def cell1124 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 18, 29], ![6, 114, 174, 222, 354], 6544985/10^8, 202062521/10^8⟩
theorem cell1124_ok : cell1124.linearCheck = true ∨ cell1124.check = true :=
  Or.inl (by decide +kernel)

def cell1125 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 19, 28], ![6, 114, 174, 234, 342], 6544985/10^8, 198768314/10^8⟩
theorem cell1125_ok : cell1125.linearCheck = true ∨ cell1125.check = true :=
  Or.inl (by decide +kernel)

def cell1126 : QuadraticCell :=
  ⟨48, ![0, 9, 14, 19, 29], ![6, 114, 174, 234, 354], 6544985/10^8, 190123283/10^8⟩
theorem cell1126_ok : cell1126.linearCheck = true ∨ cell1126.check = true :=
  Or.inl (by decide +kernel)

def cell1127 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 15, 24], ![6, 114, 186, 186, 294], 6544985/10^8, 277527500/10^8⟩
theorem cell1127_ok : cell1127.linearCheck = true ∨ cell1127.check = true :=
  Or.inr (by decide +kernel)

def cell1128 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 16, 29], ![6, 114, 186, 198, 354], 6544985/10^8, 215786410/10^8⟩
theorem cell1128_ok : cell1128.linearCheck = true ∨ cell1128.check = true :=
  Or.inr (by decide +kernel)

def cell1129 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 16, 34], ![6, 114, 186, 198, 414], 6544985/10^8, 208946797/10^8⟩
theorem cell1129_ok : cell1129.linearCheck = true ∨ cell1129.check = true :=
  Or.inl (by decide +kernel)

def cell1130 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 16, 35], ![6, 114, 186, 198, 426], 6544985/10^8, 214826379/10^8⟩
theorem cell1130_ok : cell1130.linearCheck = true ∨ cell1130.check = true :=
  Or.inr (by decide +kernel)

def cell1131 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 17, 28], ![6, 114, 186, 210, 342], 6544985/10^8, 214060119/10^8⟩
theorem cell1131_ok : cell1131.linearCheck = true ∨ cell1131.check = true :=
  Or.inr (by decide +kernel)

def cell1132 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 17, 29], ![6, 114, 186, 210, 354], 6544985/10^8, 205518732/10^8⟩
theorem cell1132_ok : cell1132.linearCheck = true ∨ cell1132.check = true :=
  Or.inl (by decide +kernel)

def cell1133 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 17, 34], ![6, 114, 186, 210, 414], 6544985/10^8, 196696013/10^8⟩
theorem cell1133_ok : cell1133.linearCheck = true ∨ cell1133.check = true :=
  Or.inl (by decide +kernel)

def cell1134 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 17, 35], ![6, 114, 186, 210, 426], 6544985/10^8, 202333771/10^8⟩
theorem cell1134_ok : cell1134.linearCheck = true ∨ cell1134.check = true :=
  Or.inl (by decide +kernel)

def cell1135 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 17, 36], ![6, 114, 186, 210, 438], 6544985/10^8, 210058363/10^8⟩
theorem cell1135_ok : cell1135.linearCheck = true ∨ cell1135.check = true :=
  Or.inl (by decide +kernel)

def cell1136 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 18, 28], ![6, 114, 186, 222, 342], 6544985/10^8, 203429466/10^8⟩
theorem cell1136_ok : cell1136.linearCheck = true ∨ cell1136.check = true :=
  Or.inl (by decide +kernel)

def cell1137 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 18, 29], ![6, 114, 186, 222, 354], 6544985/10^8, 194536447/10^8⟩
theorem cell1137_ok : cell1137.linearCheck = true ∨ cell1137.check = true :=
  Or.inl (by decide +kernel)

def cell1138 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 19, 28], ![6, 114, 186, 234, 342], 6544985/10^8, 192116989/10^8⟩
theorem cell1138_ok : cell1138.linearCheck = true ∨ cell1138.check = true :=
  Or.inl (by decide +kernel)

def cell1139 : QuadraticCell :=
  ⟨48, ![0, 9, 15, 19, 29], ![6, 114, 186, 234, 354], 6544985/10^8, 182916343/10^8⟩
theorem cell1139_ok : cell1139.linearCheck = true ∨ cell1139.check = true :=
  Or.inl (by decide +kernel)

def cell1140 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 16, 28], ![6, 114, 198, 198, 342], 6544985/10^8, 215291239/10^8⟩
theorem cell1140_ok : cell1140.linearCheck = true ∨ cell1140.check = true :=
  Or.inr (by decide +kernel)

def cell1141 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 16, 29], ![6, 114, 198, 198, 354], 6544985/10^8, 206692684/10^8⟩
theorem cell1141_ok : cell1141.linearCheck = true ∨ cell1141.check = true :=
  Or.inl (by decide +kernel)

def cell1142 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 16, 34], ![6, 114, 198, 198, 414], 6544985/10^8, 197423222/10^8⟩
theorem cell1142_ok : cell1142.linearCheck = true ∨ cell1142.check = true :=
  Or.inl (by decide +kernel)

def cell1143 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 16, 35], ![6, 114, 198, 198, 426], 6544985/10^8, 202968096/10^8⟩
theorem cell1143_ok : cell1143.linearCheck = true ∨ cell1143.check = true :=
  Or.inl (by decide +kernel)

def cell1144 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 16, 36], ![6, 114, 198, 198, 438], 6544985/10^8, 210610400/10^8⟩
theorem cell1144_ok : cell1144.linearCheck = true ∨ cell1144.check = true :=
  Or.inl (by decide +kernel)

def cell1145 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 27], ![6, 114, 198, 210, 330], 6544985/10^8, 216332930/10^8⟩
theorem cell1145_ok : cell1145.linearCheck = true ∨ cell1145.check = true :=
  Or.inr (by decide +kernel)

def cell1146 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 28], ![6, 114, 198, 210, 342], 6544985/10^8, 205824609/10^8⟩
theorem cell1146_ok : cell1146.linearCheck = true ∨ cell1146.check = true :=
  Or.inl (by decide +kernel)

def cell1147 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 29], ![6, 114, 198, 210, 354], 6544985/10^8, 196812901/10^8⟩
theorem cell1147_ok : cell1147.linearCheck = true ∨ cell1147.check = true :=
  Or.inl (by decide +kernel)

def cell1148 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 34], ![6, 114, 198, 210, 414], 6544985/10^8, 185326102/10^8⟩
theorem cell1148_ok : cell1148.linearCheck = true ∨ cell1148.check = true :=
  Or.inl (by decide +kernel)

def cell1149 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 35], ![6, 114, 198, 210, 426], 6544985/10^8, 190588320/10^8⟩
theorem cell1149_ok : cell1149.linearCheck = true ∨ cell1149.check = true :=
  Or.inl (by decide +kernel)

def cell1150 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 36], ![6, 114, 198, 210, 438], 6544985/10^8, 198023004/10^8⟩
theorem cell1150_ok : cell1150.linearCheck = true ∨ cell1150.check = true :=
  Or.inl (by decide +kernel)

def cell1151 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 17, 37], ![6, 114, 198, 210, 450], 6544985/10^8, 207277438/10^8⟩
theorem cell1151_ok : cell1151.linearCheck = true ∨ cell1151.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell768, cell769, cell770, cell771, cell772, cell773, cell774, cell775, cell776, cell777, cell778, cell779]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell768_ok
  · exact cell769_ok
  · exact cell770_ok
  · exact cell771_ok
  · exact cell772_ok
  · exact cell773_ok
  · exact cell774_ok
  · exact cell775_ok
  · exact cell776_ok
  · exact cell777_ok
  · exact cell778_ok
  · exact cell779_ok

def part1 : List QuadraticCell := [cell780, cell781, cell782, cell783, cell784, cell785, cell786, cell787, cell788, cell789, cell790, cell791]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell780_ok
  · exact cell781_ok
  · exact cell782_ok
  · exact cell783_ok
  · exact cell784_ok
  · exact cell785_ok
  · exact cell786_ok
  · exact cell787_ok
  · exact cell788_ok
  · exact cell789_ok
  · exact cell790_ok
  · exact cell791_ok

def part2 : List QuadraticCell := [cell792, cell793, cell794, cell795, cell796, cell797, cell798, cell799, cell800, cell801, cell802, cell803]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell792_ok
  · exact cell793_ok
  · exact cell794_ok
  · exact cell795_ok
  · exact cell796_ok
  · exact cell797_ok
  · exact cell798_ok
  · exact cell799_ok
  · exact cell800_ok
  · exact cell801_ok
  · exact cell802_ok
  · exact cell803_ok

def part3 : List QuadraticCell := [cell804, cell805, cell806, cell807, cell808, cell809, cell810, cell811, cell812, cell813, cell814, cell815]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell804_ok
  · exact cell805_ok
  · exact cell806_ok
  · exact cell807_ok
  · exact cell808_ok
  · exact cell809_ok
  · exact cell810_ok
  · exact cell811_ok
  · exact cell812_ok
  · exact cell813_ok
  · exact cell814_ok
  · exact cell815_ok

def part4 : List QuadraticCell := [cell816, cell817, cell818, cell819, cell820, cell821, cell822, cell823, cell824, cell825, cell826, cell827]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell816_ok
  · exact cell817_ok
  · exact cell818_ok
  · exact cell819_ok
  · exact cell820_ok
  · exact cell821_ok
  · exact cell822_ok
  · exact cell823_ok
  · exact cell824_ok
  · exact cell825_ok
  · exact cell826_ok
  · exact cell827_ok

def part5 : List QuadraticCell := [cell828, cell829, cell830, cell831, cell832, cell833, cell834, cell835, cell836, cell837, cell838, cell839]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell828_ok
  · exact cell829_ok
  · exact cell830_ok
  · exact cell831_ok
  · exact cell832_ok
  · exact cell833_ok
  · exact cell834_ok
  · exact cell835_ok
  · exact cell836_ok
  · exact cell837_ok
  · exact cell838_ok
  · exact cell839_ok

def part6 : List QuadraticCell := [cell840, cell841, cell842, cell843, cell844, cell845, cell846, cell847, cell848, cell849, cell850, cell851]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell840_ok
  · exact cell841_ok
  · exact cell842_ok
  · exact cell843_ok
  · exact cell844_ok
  · exact cell845_ok
  · exact cell846_ok
  · exact cell847_ok
  · exact cell848_ok
  · exact cell849_ok
  · exact cell850_ok
  · exact cell851_ok

def part7 : List QuadraticCell := [cell852, cell853, cell854, cell855, cell856, cell857, cell858, cell859, cell860, cell861, cell862, cell863]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell852_ok
  · exact cell853_ok
  · exact cell854_ok
  · exact cell855_ok
  · exact cell856_ok
  · exact cell857_ok
  · exact cell858_ok
  · exact cell859_ok
  · exact cell860_ok
  · exact cell861_ok
  · exact cell862_ok
  · exact cell863_ok

def part8 : List QuadraticCell := [cell864, cell865, cell866, cell867, cell868, cell869, cell870, cell871, cell872, cell873, cell874, cell875]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell864_ok
  · exact cell865_ok
  · exact cell866_ok
  · exact cell867_ok
  · exact cell868_ok
  · exact cell869_ok
  · exact cell870_ok
  · exact cell871_ok
  · exact cell872_ok
  · exact cell873_ok
  · exact cell874_ok
  · exact cell875_ok

def part9 : List QuadraticCell := [cell876, cell877, cell878, cell879, cell880, cell881, cell882, cell883, cell884, cell885, cell886, cell887]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell876_ok
  · exact cell877_ok
  · exact cell878_ok
  · exact cell879_ok
  · exact cell880_ok
  · exact cell881_ok
  · exact cell882_ok
  · exact cell883_ok
  · exact cell884_ok
  · exact cell885_ok
  · exact cell886_ok
  · exact cell887_ok

def part10 : List QuadraticCell := [cell888, cell889, cell890, cell891, cell892, cell893, cell894, cell895, cell896, cell897, cell898, cell899]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell888_ok
  · exact cell889_ok
  · exact cell890_ok
  · exact cell891_ok
  · exact cell892_ok
  · exact cell893_ok
  · exact cell894_ok
  · exact cell895_ok
  · exact cell896_ok
  · exact cell897_ok
  · exact cell898_ok
  · exact cell899_ok

def part11 : List QuadraticCell := [cell900, cell901, cell902, cell903, cell904, cell905, cell906, cell907, cell908, cell909, cell910, cell911]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell900_ok
  · exact cell901_ok
  · exact cell902_ok
  · exact cell903_ok
  · exact cell904_ok
  · exact cell905_ok
  · exact cell906_ok
  · exact cell907_ok
  · exact cell908_ok
  · exact cell909_ok
  · exact cell910_ok
  · exact cell911_ok

def part12 : List QuadraticCell := [cell912, cell913, cell914, cell915, cell916, cell917, cell918, cell919, cell920, cell921, cell922, cell923]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell912_ok
  · exact cell913_ok
  · exact cell914_ok
  · exact cell915_ok
  · exact cell916_ok
  · exact cell917_ok
  · exact cell918_ok
  · exact cell919_ok
  · exact cell920_ok
  · exact cell921_ok
  · exact cell922_ok
  · exact cell923_ok

def part13 : List QuadraticCell := [cell924, cell925, cell926, cell927, cell928, cell929, cell930, cell931, cell932, cell933, cell934, cell935]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell924_ok
  · exact cell925_ok
  · exact cell926_ok
  · exact cell927_ok
  · exact cell928_ok
  · exact cell929_ok
  · exact cell930_ok
  · exact cell931_ok
  · exact cell932_ok
  · exact cell933_ok
  · exact cell934_ok
  · exact cell935_ok

def part14 : List QuadraticCell := [cell936, cell937, cell938, cell939, cell940, cell941, cell942, cell943, cell944, cell945, cell946, cell947]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell936_ok
  · exact cell937_ok
  · exact cell938_ok
  · exact cell939_ok
  · exact cell940_ok
  · exact cell941_ok
  · exact cell942_ok
  · exact cell943_ok
  · exact cell944_ok
  · exact cell945_ok
  · exact cell946_ok
  · exact cell947_ok

def part15 : List QuadraticCell := [cell948, cell949, cell950, cell951, cell952, cell953, cell954, cell955, cell956, cell957, cell958, cell959]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell948_ok
  · exact cell949_ok
  · exact cell950_ok
  · exact cell951_ok
  · exact cell952_ok
  · exact cell953_ok
  · exact cell954_ok
  · exact cell955_ok
  · exact cell956_ok
  · exact cell957_ok
  · exact cell958_ok
  · exact cell959_ok

def part16 : List QuadraticCell := [cell960, cell961, cell962, cell963, cell964, cell965, cell966, cell967, cell968, cell969, cell970, cell971]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell960_ok
  · exact cell961_ok
  · exact cell962_ok
  · exact cell963_ok
  · exact cell964_ok
  · exact cell965_ok
  · exact cell966_ok
  · exact cell967_ok
  · exact cell968_ok
  · exact cell969_ok
  · exact cell970_ok
  · exact cell971_ok

def part17 : List QuadraticCell := [cell972, cell973, cell974, cell975, cell976, cell977, cell978, cell979, cell980, cell981, cell982, cell983]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell972_ok
  · exact cell973_ok
  · exact cell974_ok
  · exact cell975_ok
  · exact cell976_ok
  · exact cell977_ok
  · exact cell978_ok
  · exact cell979_ok
  · exact cell980_ok
  · exact cell981_ok
  · exact cell982_ok
  · exact cell983_ok

def part18 : List QuadraticCell := [cell984, cell985, cell986, cell987, cell988, cell989, cell990, cell991, cell992, cell993, cell994, cell995]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell984_ok
  · exact cell985_ok
  · exact cell986_ok
  · exact cell987_ok
  · exact cell988_ok
  · exact cell989_ok
  · exact cell990_ok
  · exact cell991_ok
  · exact cell992_ok
  · exact cell993_ok
  · exact cell994_ok
  · exact cell995_ok

def part19 : List QuadraticCell := [cell996, cell997, cell998, cell999, cell1000, cell1001, cell1002, cell1003, cell1004, cell1005, cell1006, cell1007]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell996_ok
  · exact cell997_ok
  · exact cell998_ok
  · exact cell999_ok
  · exact cell1000_ok
  · exact cell1001_ok
  · exact cell1002_ok
  · exact cell1003_ok
  · exact cell1004_ok
  · exact cell1005_ok
  · exact cell1006_ok
  · exact cell1007_ok

def part20 : List QuadraticCell := [cell1008, cell1009, cell1010, cell1011, cell1012, cell1013, cell1014, cell1015, cell1016, cell1017, cell1018, cell1019]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1008_ok
  · exact cell1009_ok
  · exact cell1010_ok
  · exact cell1011_ok
  · exact cell1012_ok
  · exact cell1013_ok
  · exact cell1014_ok
  · exact cell1015_ok
  · exact cell1016_ok
  · exact cell1017_ok
  · exact cell1018_ok
  · exact cell1019_ok

def part21 : List QuadraticCell := [cell1020, cell1021, cell1022, cell1023, cell1024, cell1025, cell1026, cell1027, cell1028, cell1029, cell1030, cell1031]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1020_ok
  · exact cell1021_ok
  · exact cell1022_ok
  · exact cell1023_ok
  · exact cell1024_ok
  · exact cell1025_ok
  · exact cell1026_ok
  · exact cell1027_ok
  · exact cell1028_ok
  · exact cell1029_ok
  · exact cell1030_ok
  · exact cell1031_ok

def part22 : List QuadraticCell := [cell1032, cell1033, cell1034, cell1035, cell1036, cell1037, cell1038, cell1039, cell1040, cell1041, cell1042, cell1043]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1032_ok
  · exact cell1033_ok
  · exact cell1034_ok
  · exact cell1035_ok
  · exact cell1036_ok
  · exact cell1037_ok
  · exact cell1038_ok
  · exact cell1039_ok
  · exact cell1040_ok
  · exact cell1041_ok
  · exact cell1042_ok
  · exact cell1043_ok

def part23 : List QuadraticCell := [cell1044, cell1045, cell1046, cell1047, cell1048, cell1049, cell1050, cell1051, cell1052, cell1053, cell1054, cell1055]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1044_ok
  · exact cell1045_ok
  · exact cell1046_ok
  · exact cell1047_ok
  · exact cell1048_ok
  · exact cell1049_ok
  · exact cell1050_ok
  · exact cell1051_ok
  · exact cell1052_ok
  · exact cell1053_ok
  · exact cell1054_ok
  · exact cell1055_ok

def part24 : List QuadraticCell := [cell1056, cell1057, cell1058, cell1059, cell1060, cell1061, cell1062, cell1063, cell1064, cell1065, cell1066, cell1067]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1056_ok
  · exact cell1057_ok
  · exact cell1058_ok
  · exact cell1059_ok
  · exact cell1060_ok
  · exact cell1061_ok
  · exact cell1062_ok
  · exact cell1063_ok
  · exact cell1064_ok
  · exact cell1065_ok
  · exact cell1066_ok
  · exact cell1067_ok

def part25 : List QuadraticCell := [cell1068, cell1069, cell1070, cell1071, cell1072, cell1073, cell1074, cell1075, cell1076, cell1077, cell1078, cell1079]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1068_ok
  · exact cell1069_ok
  · exact cell1070_ok
  · exact cell1071_ok
  · exact cell1072_ok
  · exact cell1073_ok
  · exact cell1074_ok
  · exact cell1075_ok
  · exact cell1076_ok
  · exact cell1077_ok
  · exact cell1078_ok
  · exact cell1079_ok

def part26 : List QuadraticCell := [cell1080, cell1081, cell1082, cell1083, cell1084, cell1085, cell1086, cell1087, cell1088, cell1089, cell1090, cell1091]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1080_ok
  · exact cell1081_ok
  · exact cell1082_ok
  · exact cell1083_ok
  · exact cell1084_ok
  · exact cell1085_ok
  · exact cell1086_ok
  · exact cell1087_ok
  · exact cell1088_ok
  · exact cell1089_ok
  · exact cell1090_ok
  · exact cell1091_ok

def part27 : List QuadraticCell := [cell1092, cell1093, cell1094, cell1095, cell1096, cell1097, cell1098, cell1099, cell1100, cell1101, cell1102, cell1103]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1092_ok
  · exact cell1093_ok
  · exact cell1094_ok
  · exact cell1095_ok
  · exact cell1096_ok
  · exact cell1097_ok
  · exact cell1098_ok
  · exact cell1099_ok
  · exact cell1100_ok
  · exact cell1101_ok
  · exact cell1102_ok
  · exact cell1103_ok

def part28 : List QuadraticCell := [cell1104, cell1105, cell1106, cell1107, cell1108, cell1109, cell1110, cell1111, cell1112, cell1113, cell1114, cell1115]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1104_ok
  · exact cell1105_ok
  · exact cell1106_ok
  · exact cell1107_ok
  · exact cell1108_ok
  · exact cell1109_ok
  · exact cell1110_ok
  · exact cell1111_ok
  · exact cell1112_ok
  · exact cell1113_ok
  · exact cell1114_ok
  · exact cell1115_ok

def part29 : List QuadraticCell := [cell1116, cell1117, cell1118, cell1119, cell1120, cell1121, cell1122, cell1123, cell1124, cell1125, cell1126, cell1127]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1116_ok
  · exact cell1117_ok
  · exact cell1118_ok
  · exact cell1119_ok
  · exact cell1120_ok
  · exact cell1121_ok
  · exact cell1122_ok
  · exact cell1123_ok
  · exact cell1124_ok
  · exact cell1125_ok
  · exact cell1126_ok
  · exact cell1127_ok

def part30 : List QuadraticCell := [cell1128, cell1129, cell1130, cell1131, cell1132, cell1133, cell1134, cell1135, cell1136, cell1137, cell1138, cell1139]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1128_ok
  · exact cell1129_ok
  · exact cell1130_ok
  · exact cell1131_ok
  · exact cell1132_ok
  · exact cell1133_ok
  · exact cell1134_ok
  · exact cell1135_ok
  · exact cell1136_ok
  · exact cell1137_ok
  · exact cell1138_ok
  · exact cell1139_ok

def part31 : List QuadraticCell := [cell1140, cell1141, cell1142, cell1143, cell1144, cell1145, cell1146, cell1147, cell1148, cell1149, cell1150, cell1151]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1140_ok
  · exact cell1141_ok
  · exact cell1142_ok
  · exact cell1143_ok
  · exact cell1144_ok
  · exact cell1145_ok
  · exact cell1146_ok
  · exact cell1147_ok
  · exact cell1148_ok
  · exact cell1149_ok
  · exact cell1150_ok
  · exact cell1151_ok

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
end Profiles48_768_1152
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_768_1152.all_physical
