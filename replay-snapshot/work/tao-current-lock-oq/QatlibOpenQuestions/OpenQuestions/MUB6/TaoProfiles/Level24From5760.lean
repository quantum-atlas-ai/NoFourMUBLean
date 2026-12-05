module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_5760_6144

def cell5760 : QuadraticCell :=
  ⟨24, ![1, 16, 16, 16, 17], ![36, 396, 396, 396, 420], 13089970/10^8, 344144161/10^8⟩
theorem cell5760_ok : cell5760.linearCheck = true ∨ cell5760.check = true :=
  Or.inl (by decide +kernel)

def cell5761 : QuadraticCell :=
  ⟨24, ![1, 16, 16, 17, 17], ![36, 396, 396, 420, 420], 13089970/10^8, 356284999/10^8⟩
theorem cell5761_ok : cell5761.linearCheck = true ∨ cell5761.check = true :=
  Or.inl (by decide +kernel)

def cell5762 : QuadraticCell :=
  ⟨24, ![1, 16, 17, 17, 17], ![36, 396, 420, 420, 420], 13089970/10^8, 369872633/10^8⟩
theorem cell5762_ok : cell5762.linearCheck = true ∨ cell5762.check = true :=
  Or.inl (by decide +kernel)

def cell5763 : QuadraticCell :=
  ⟨24, ![1, 17, 17, 17, 17], ![36, 420, 420, 420, 420], 13089970/10^8, 384753812/10^8⟩
theorem cell5763_ok : cell5763.linearCheck = true ∨ cell5763.check = true :=
  Or.inl (by decide +kernel)

def cell5764 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 8, 10], ![60, 60, 60, 204, 252], 13089970/10^8, 352517928/10^8⟩
theorem cell5764_ok : cell5764.linearCheck = true ∨ cell5764.check = true :=
  Or.inl (by decide +kernel)

def cell5765 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 8, 11], ![60, 60, 60, 204, 276], 13089970/10^8, 327586330/10^8⟩
theorem cell5765_ok : cell5765.linearCheck = true ∨ cell5765.check = true :=
  Or.inl (by decide +kernel)

def cell5766 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 9, 10], ![60, 60, 60, 228, 252], 13089970/10^8, 327178724/10^8⟩
theorem cell5766_ok : cell5766.linearCheck = true ∨ cell5766.check = true :=
  Or.inl (by decide +kernel)

def cell5767 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 9, 11], ![60, 60, 60, 228, 276], 13089970/10^8, 302109575/10^8⟩
theorem cell5767_ok : cell5767.linearCheck = true ∨ cell5767.check = true :=
  Or.inr (by decide +kernel)

def cell5768 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 12, 13], ![60, 60, 60, 300, 324], 13089970/10^8, 196713385/10^8⟩
theorem cell5768_ok : cell5768.linearCheck = true ∨ cell5768.check = true :=
  Or.inr (by decide +kernel)

def cell5769 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 12, 14], ![60, 60, 60, 300, 348], 13089970/10^8, 193039427/10^8⟩
theorem cell5769_ok : cell5769.linearCheck = true ∨ cell5769.check = true :=
  Or.inr (by decide +kernel)

def cell5770 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 12, 15], ![60, 60, 60, 300, 372], 13089970/10^8, 199554846/10^8⟩
theorem cell5770_ok : cell5770.linearCheck = true ∨ cell5770.check = true :=
  Or.inr (by decide +kernel)

def cell5771 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 13, 13], ![60, 60, 60, 324, 324], 13089970/10^8, 186373068/10^8⟩
theorem cell5771_ok : cell5771.linearCheck = true ∨ cell5771.check = true :=
  Or.inr (by decide +kernel)

def cell5772 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 13, 14], ![60, 60, 60, 324, 348], 13089970/10^8, 186063189/10^8⟩
theorem cell5772_ok : cell5772.linearCheck = true ∨ cell5772.check = true :=
  Or.inr (by decide +kernel)

def cell5773 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 13, 15], ![60, 60, 60, 324, 372], 13089970/10^8, 195851450/10^8⟩
theorem cell5773_ok : cell5773.linearCheck = true ∨ cell5773.check = true :=
  Or.inr (by decide +kernel)

def cell5774 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 14, 14], ![60, 60, 60, 348, 348], 13089970/10^8, 189386026/10^8⟩
theorem cell5774_ok : cell5774.linearCheck = true ∨ cell5774.check = true :=
  Or.inr (by decide +kernel)

def cell5775 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 14, 15], ![60, 60, 60, 348, 372], 13089970/10^8, 202291552/10^8⟩
theorem cell5775_ok : cell5775.linearCheck = true ∨ cell5775.check = true :=
  Or.inr (by decide +kernel)

def cell5776 : QuadraticCell :=
  ⟨24, ![2, 2, 2, 17, 17], ![60, 60, 60, 420, 420], 13089970/10^8, 312293675/10^8⟩
theorem cell5776_ok : cell5776.linearCheck = true ∨ cell5776.check = true :=
  Or.inl (by decide +kernel)

def cell5777 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 8, 10], ![60, 60, 84, 204, 252], 13089970/10^8, 359463607/10^8⟩
theorem cell5777_ok : cell5777.linearCheck = true ∨ cell5777.check = true :=
  Or.inl (by decide +kernel)

def cell5778 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 8, 11], ![60, 60, 84, 204, 276], 13089970/10^8, 334030710/10^8⟩
theorem cell5778_ok : cell5778.linearCheck = true ∨ cell5778.check = true :=
  Or.inl (by decide +kernel)

def cell5779 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 9, 10], ![60, 60, 84, 228, 252], 13089970/10^8, 334650731/10^8⟩
theorem cell5779_ok : cell5779.linearCheck = true ∨ cell5779.check = true :=
  Or.inl (by decide +kernel)

def cell5780 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 9, 11], ![60, 60, 84, 228, 276], 13089970/10^8, 309085598/10^8⟩
theorem cell5780_ok : cell5780.linearCheck = true ∨ cell5780.check = true :=
  Or.inr (by decide +kernel)

def cell5781 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 10, 10], ![60, 60, 84, 252, 252], 13089970/10^8, 308607279/10^8⟩
theorem cell5781_ok : cell5781.linearCheck = true ∨ cell5781.check = true :=
  Or.inr (by decide +kernel)

def cell5782 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 12, 13], ![60, 60, 84, 300, 324], 13089970/10^8, 197022160/10^8⟩
theorem cell5782_ok : cell5782.linearCheck = true ∨ cell5782.check = true :=
  Or.inr (by decide +kernel)

def cell5783 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 12, 14], ![60, 60, 84, 300, 348], 13089970/10^8, 189919118/10^8⟩
theorem cell5783_ok : cell5783.linearCheck = true ∨ cell5783.check = true :=
  Or.inr (by decide +kernel)

def cell5784 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 12, 15], ![60, 60, 84, 300, 372], 13089970/10^8, 193039427/10^8⟩
theorem cell5784_ok : cell5784.linearCheck = true ∨ cell5784.check = true :=
  Or.inr (by decide +kernel)

def cell5785 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 13, 13], ![60, 60, 84, 324, 324], 13089970/10^8, 183510578/10^8⟩
theorem cell5785_ok : cell5785.linearCheck = true ∨ cell5785.check = true :=
  Or.inr (by decide +kernel)

def cell5786 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 13, 14], ![60, 60, 84, 324, 348], 13089970/10^8, 179566692/10^8⟩
theorem cell5786_ok : cell5786.linearCheck = true ∨ cell5786.check = true :=
  Or.inr (by decide +kernel)

def cell5787 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 13, 15], ![60, 60, 84, 324, 372], 13089970/10^8, 186063189/10^8⟩
theorem cell5787_ok : cell5787.linearCheck = true ∨ cell5787.check = true :=
  Or.inr (by decide +kernel)

def cell5788 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 14, 14], ![60, 60, 84, 348, 348], 13089970/10^8, 179374549/10^8⟩
theorem cell5788_ok : cell5788.linearCheck = true ∨ cell5788.check = true :=
  Or.inl (by decide +kernel)

def cell5789 : QuadraticCell :=
  ⟨24, ![2, 2, 3, 14, 15], ![60, 60, 84, 348, 372], 13089970/10^8, 189386026/10^8⟩
theorem cell5789_ok : cell5789.linearCheck = true ∨ cell5789.check = true :=
  Or.inr (by decide +kernel)

def cell5790 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 8, 10], ![60, 60, 108, 204, 252], 13089970/10^8, 361519719/10^8⟩
theorem cell5790_ok : cell5790.linearCheck = true ∨ cell5790.check = true :=
  Or.inl (by decide +kernel)

def cell5791 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 8, 11], ![60, 60, 108, 204, 276], 13089970/10^8, 335717405/10^8⟩
theorem cell5791_ok : cell5791.linearCheck = true ∨ cell5791.check = true :=
  Or.inl (by decide +kernel)

def cell5792 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 8, 12], ![60, 60, 108, 204, 300], 13089970/10^8, 312063578/10^8⟩
theorem cell5792_ok : cell5792.linearCheck = true ∨ cell5792.check = true :=
  Or.inl (by decide +kernel)

def cell5793 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 8, 13], ![60, 60, 108, 204, 324], 13089970/10^8, 292870640/10^8⟩
theorem cell5793_ok : cell5793.linearCheck = true ∨ cell5793.check = true :=
  Or.inr (by decide +kernel)

def cell5794 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 8, 20], ![60, 60, 108, 204, 492], 13089970/10^8, 366099465/10^8⟩
theorem cell5794_ok : cell5794.linearCheck = true ∨ cell5794.check = true :=
  Or.inl (by decide +kernel)

def cell5795 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 8, 21], ![60, 60, 108, 204, 516], 13089970/10^8, 391890956/10^8⟩
theorem cell5795_ok : cell5795.linearCheck = true ∨ cell5795.check = true :=
  Or.inl (by decide +kernel)

def cell5796 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 9, 10], ![60, 60, 108, 228, 252], 13089970/10^8, 337381530/10^8⟩
theorem cell5796_ok : cell5796.linearCheck = true ∨ cell5796.check = true :=
  Or.inl (by decide +kernel)

def cell5797 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 9, 11], ![60, 60, 108, 228, 276], 13089970/10^8, 311474445/10^8⟩
theorem cell5797_ok : cell5797.linearCheck = true ∨ cell5797.check = true :=
  Or.inl (by decide +kernel)

def cell5798 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 9, 20], ![60, 60, 108, 228, 492], 13089970/10^8, 340355818/10^8⟩
theorem cell5798_ok : cell5798.linearCheck = true ∨ cell5798.check = true :=
  Or.inl (by decide +kernel)

def cell5799 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 9, 21], ![60, 60, 108, 228, 516], 13089970/10^8, 366099465/10^8⟩
theorem cell5799_ok : cell5799.linearCheck = true ∨ cell5799.check = true :=
  Or.inl (by decide +kernel)

def cell5800 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 10, 10], ![60, 60, 108, 252, 252], 13089970/10^8, 311566425/10^8⟩
theorem cell5800_ok : cell5800.linearCheck = true ∨ cell5800.check = true :=
  Or.inl (by decide +kernel)

def cell5801 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 12, 13], ![60, 60, 108, 300, 324], 13089970/10^8, 193960467/10^8⟩
theorem cell5801_ok : cell5801.linearCheck = true ∨ cell5801.check = true :=
  Or.inr (by decide +kernel)

def cell5802 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 12, 14], ![60, 60, 108, 300, 348], 13089970/10^8, 183553367/10^8⟩
theorem cell5802_ok : cell5802.linearCheck = true ∨ cell5802.check = true :=
  Or.inr (by decide +kernel)

def cell5803 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 12, 15], ![60, 60, 108, 300, 372], 13089970/10^8, 183221895/10^8⟩
theorem cell5803_ok : cell5803.linearCheck = true ∨ cell5803.check = true :=
  Or.inr (by decide +kernel)

def cell5804 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 13, 13], ![60, 60, 108, 324, 324], 13089970/10^8, 177525491/10^8⟩
theorem cell5804_ok : cell5804.linearCheck = true ∨ cell5804.check = true :=
  Or.inl (by decide +kernel)

def cell5805 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 13, 14], ![60, 60, 108, 324, 348], 13089970/10^8, 170008826/10^8⟩
theorem cell5805_ok : cell5805.linearCheck = true ∨ cell5805.check = true :=
  Or.inl (by decide +kernel)

def cell5806 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 13, 15], ![60, 60, 108, 324, 372], 13089970/10^8, 173094740/10^8⟩
theorem cell5806_ok : cell5806.linearCheck = true ∨ cell5806.check = true :=
  Or.inl (by decide +kernel)

def cell5807 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 14, 16], ![60, 60, 108, 348, 396], 13089970/10^8, 189386026/10^8⟩
theorem cell5807_ok : cell5807.linearCheck = true ∨ cell5807.check = true :=
  Or.inr (by decide +kernel)

def cell5808 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 17, 19], ![60, 60, 108, 420, 468], 13089970/10^8, 322947033/10^8⟩
theorem cell5808_ok : cell5808.linearCheck = true ∨ cell5808.check = true :=
  Or.inl (by decide +kernel)

def cell5809 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 18, 18], ![60, 60, 108, 444, 444], 13089970/10^8, 323432914/10^8⟩
theorem cell5809_ok : cell5809.linearCheck = true ∨ cell5809.check = true :=
  Or.inl (by decide +kernel)

def cell5810 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 18, 19], ![60, 60, 108, 444, 468], 13089970/10^8, 348993011/10^8⟩
theorem cell5810_ok : cell5810.linearCheck = true ∨ cell5810.check = true :=
  Or.inl (by decide +kernel)

def cell5811 : QuadraticCell :=
  ⟨24, ![2, 2, 4, 19, 19], ![60, 60, 108, 468, 468], 13089970/10^8, 374628297/10^8⟩
theorem cell5811_ok : cell5811.linearCheck = true ∨ cell5811.check = true :=
  Or.inl (by decide +kernel)

def cell5812 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 8, 10], ![60, 60, 132, 204, 252], 13089970/10^8, 358629522/10^8⟩
theorem cell5812_ok : cell5812.linearCheck = true ∨ cell5812.check = true :=
  Or.inl (by decide +kernel)

def cell5813 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 8, 11], ![60, 60, 132, 204, 276], 13089970/10^8, 332603071/10^8⟩
theorem cell5813_ok : cell5813.linearCheck = true ∨ cell5813.check = true :=
  Or.inl (by decide +kernel)

def cell5814 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 8, 12], ![60, 60, 132, 204, 300], 13089970/10^8, 308138835/10^8⟩
theorem cell5814_ok : cell5814.linearCheck = true ∨ cell5814.check = true :=
  Or.inr (by decide +kernel)

def cell5815 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 8, 20], ![60, 60, 132, 204, 492], 13089970/10^8, 350184136/10^8⟩
theorem cell5815_ok : cell5815.linearCheck = true ∨ cell5815.check = true :=
  Or.inl (by decide +kernel)

def cell5816 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 8, 21], ![60, 60, 132, 204, 516], 13089970/10^8, 376161066/10^8⟩
theorem cell5816_ok : cell5816.linearCheck = true ∨ cell5816.check = true :=
  Or.inl (by decide +kernel)

def cell5817 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 9, 10], ![60, 60, 132, 228, 252], 13089970/10^8, 335300473/10^8⟩
theorem cell5817_ok : cell5817.linearCheck = true ∨ cell5817.check = true :=
  Or.inl (by decide +kernel)

def cell5818 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 9, 11], ![60, 60, 132, 228, 276], 13089970/10^8, 309219081/10^8⟩
theorem cell5818_ok : cell5818.linearCheck = true ∨ cell5818.check = true :=
  Or.inr (by decide +kernel)

def cell5819 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 9, 20], ![60, 60, 132, 228, 492], 13089970/10^8, 324227816/10^8⟩
theorem cell5819_ok : cell5819.linearCheck = true ∨ cell5819.check = true :=
  Or.inl (by decide +kernel)

def cell5820 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 9, 21], ![60, 60, 132, 228, 516], 13089970/10^8, 350184136/10^8⟩
theorem cell5820_ok : cell5820.linearCheck = true ∨ cell5820.check = true :=
  Or.inl (by decide +kernel)

def cell5821 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 10, 10], ![60, 60, 132, 252, 252], 13089970/10^8, 309881444/10^8⟩
theorem cell5821_ok : cell5821.linearCheck = true ∨ cell5821.check = true :=
  Or.inr (by decide +kernel)

def cell5822 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 12, 13], ![60, 60, 132, 300, 324], 13089970/10^8, 187580723/10^8⟩
theorem cell5822_ok : cell5822.linearCheck = true ∨ cell5822.check = true :=
  Or.inr (by decide +kernel)

def cell5823 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 12, 14], ![60, 60, 132, 300, 348], 13089970/10^8, 174051545/10^8⟩
theorem cell5823_ok : cell5823.linearCheck = true ∨ cell5823.check = true :=
  Or.inl (by decide +kernel)

def cell5824 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 12, 15], ![60, 60, 132, 300, 372], 13089970/10^8, 170270375/10^8⟩
theorem cell5824_ok : cell5824.linearCheck = true ∨ cell5824.check = true :=
  Or.inl (by decide +kernel)

def cell5825 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 13, 13], ![60, 60, 132, 324, 324], 13089970/10^8, 168522051/10^8⟩
theorem cell5825_ok : cell5825.linearCheck = true ∨ cell5825.check = true :=
  Or.inl (by decide +kernel)

def cell5826 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 13, 14], ![60, 60, 132, 324, 348], 13089970/10^8, 157555131/10^8⟩
theorem cell5826_ok : cell5826.linearCheck = true ∨ cell5826.check = true :=
  Or.inl (by decide +kernel)

def cell5827 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 13, 15], ![60, 60, 132, 324, 372], 13089970/10^8, 157168838/10^8⟩
theorem cell5827_ok : cell5827.linearCheck = true ∨ cell5827.check = true :=
  Or.inl (by decide +kernel)

def cell5828 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 14, 16], ![60, 60, 132, 348, 396], 13089970/10^8, 168306367/10^8⟩
theorem cell5828_ok : cell5828.linearCheck = true ∨ cell5828.check = true :=
  Or.inl (by decide +kernel)

def cell5829 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 14, 17], ![60, 60, 132, 348, 420], 13089970/10^8, 189386026/10^8⟩
theorem cell5829_ok : cell5829.linearCheck = true ∨ cell5829.check = true :=
  Or.inr (by decide +kernel)

def cell5830 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 15, 16], ![60, 60, 132, 372, 396], 13089970/10^8, 179447693/10^8⟩
theorem cell5830_ok : cell5830.linearCheck = true ∨ cell5830.check = true :=
  Or.inl (by decide +kernel)

def cell5831 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 18, 19], ![60, 60, 132, 444, 468], 13089970/10^8, 324376095/10^8⟩
theorem cell5831_ok : cell5831.linearCheck = true ∨ cell5831.check = true :=
  Or.inl (by decide +kernel)

def cell5832 : QuadraticCell :=
  ⟨24, ![2, 2, 5, 19, 19], ![60, 60, 132, 468, 468], 13089970/10^8, 350128157/10^8⟩
theorem cell5832_ok : cell5832.linearCheck = true ∨ cell5832.check = true :=
  Or.inl (by decide +kernel)

def cell5833 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 10], ![60, 60, 156, 156, 252], 13089970/10^8, 384753812/10^8⟩
theorem cell5833_ok : cell5833.linearCheck = true ∨ cell5833.check = true :=
  Or.inl (by decide +kernel)

def cell5834 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 11], ![60, 60, 156, 156, 276], 13089970/10^8, 358821236/10^8⟩
theorem cell5834_ok : cell5834.linearCheck = true ∨ cell5834.check = true :=
  Or.inl (by decide +kernel)

def cell5835 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 12], ![60, 60, 156, 156, 300], 13089970/10^8, 334728507/10^8⟩
theorem cell5835_ok : cell5835.linearCheck = true ∨ cell5835.check = true :=
  Or.inl (by decide +kernel)

def cell5836 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 13], ![60, 60, 156, 156, 324], 13089970/10^8, 314715270/10^8⟩
theorem cell5836_ok : cell5836.linearCheck = true ∨ cell5836.check = true :=
  Or.inl (by decide +kernel)

def cell5837 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 18], ![60, 60, 156, 156, 444], 13089970/10^8, 330338630/10^8⟩
theorem cell5837_ok : cell5837.linearCheck = true ∨ cell5837.check = true :=
  Or.inl (by decide +kernel)

def cell5838 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 19], ![60, 60, 156, 156, 468], 13089970/10^8, 353803562/10^8⟩
theorem cell5838_ok : cell5838.linearCheck = true ∨ cell5838.check = true :=
  Or.inl (by decide +kernel)

def cell5839 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 20], ![60, 60, 156, 156, 492], 13089970/10^8, 379535636/10^8⟩
theorem cell5839_ok : cell5839.linearCheck = true ∨ cell5839.check = true :=
  Or.inl (by decide +kernel)

def cell5840 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 6, 21], ![60, 60, 156, 156, 516], 13089970/10^8, 405522680/10^8⟩
theorem cell5840_ok : cell5840.linearCheck = true ∨ cell5840.check = true :=
  Or.inl (by decide +kernel)

def cell5841 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 10], ![60, 60, 156, 180, 252], 13089970/10^8, 369872633/10^8⟩
theorem cell5841_ok : cell5841.linearCheck = true ∨ cell5841.check = true :=
  Or.inl (by decide +kernel)

def cell5842 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 11], ![60, 60, 156, 180, 276], 13089970/10^8, 343808714/10^8⟩
theorem cell5842_ok : cell5842.linearCheck = true ∨ cell5842.check = true :=
  Or.inl (by decide +kernel)

def cell5843 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 12], ![60, 60, 156, 180, 300], 13089970/10^8, 319135845/10^8⟩
theorem cell5843_ok : cell5843.linearCheck = true ∨ cell5843.check = true :=
  Or.inl (by decide +kernel)

def cell5844 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 18], ![60, 60, 156, 180, 444], 13089970/10^8, 307299898/10^8⟩
theorem cell5844_ok : cell5844.linearCheck = true ∨ cell5844.check = true :=
  Or.inr (by decide +kernel)

def cell5845 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 19], ![60, 60, 156, 180, 468], 13089970/10^8, 330338630/10^8⟩
theorem cell5845_ok : cell5845.linearCheck = true ∨ cell5845.check = true :=
  Or.inl (by decide +kernel)

def cell5846 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 20], ![60, 60, 156, 180, 492], 13089970/10^8, 355917721/10^8⟩
theorem cell5846_ok : cell5846.linearCheck = true ∨ cell5846.check = true :=
  Or.inl (by decide +kernel)

def cell5847 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 7, 21], ![60, 60, 156, 180, 516], 13089970/10^8, 381966497/10^8⟩
theorem cell5847_ok : cell5847.linearCheck = true ∨ cell5847.check = true :=
  Or.inl (by decide +kernel)

def cell5848 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 8, 10], ![60, 60, 156, 204, 252], 13089970/10^8, 350872921/10^8⟩
theorem cell5848_ok : cell5848.linearCheck = true ∨ cell5848.check = true :=
  Or.inl (by decide +kernel)

def cell5849 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 8, 11], ![60, 60, 156, 204, 276], 13089970/10^8, 324767975/10^8⟩
theorem cell5849_ok : cell5849.linearCheck = true ∨ cell5849.check = true :=
  Or.inl (by decide +kernel)

def cell5850 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 8, 19], ![60, 60, 156, 204, 468], 13089970/10^8, 304848755/10^8⟩
theorem cell5850_ok : cell5850.linearCheck = true ∨ cell5850.check = true :=
  Or.inr (by decide +kernel)

def cell5851 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 8, 20], ![60, 60, 156, 204, 492], 13089970/10^8, 330338630/10^8⟩
theorem cell5851_ok : cell5851.linearCheck = true ∨ cell5851.check = true :=
  Or.inl (by decide +kernel)

def cell5852 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 8, 21], ![60, 60, 156, 204, 516], 13089970/10^8, 356409969/10^8⟩
theorem cell5852_ok : cell5852.linearCheck = true ∨ cell5852.check = true :=
  Or.inl (by decide +kernel)

def cell5853 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 9, 10], ![60, 60, 156, 228, 252], 13089970/10^8, 328461326/10^8⟩
theorem cell5853_ok : cell5853.linearCheck = true ∨ cell5853.check = true :=
  Or.inl (by decide +kernel)

def cell5854 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 9, 20], ![60, 60, 156, 228, 492], 13089970/10^8, 304273103/10^8⟩
theorem cell5854_ok : cell5854.linearCheck = true ∨ cell5854.check = true :=
  Or.inr (by decide +kernel)

def cell5855 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 9, 21], ![60, 60, 156, 228, 516], 13089970/10^8, 330338630/10^8⟩
theorem cell5855_ok : cell5855.linearCheck = true ∨ cell5855.check = true :=
  Or.inl (by decide +kernel)

def cell5856 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 10, 21], ![60, 60, 156, 252, 516], 13089970/10^8, 305622637/10^8⟩
theorem cell5856_ok : cell5856.linearCheck = true ∨ cell5856.check = true :=
  Or.inr (by decide +kernel)

def cell5857 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 11, 14], ![60, 60, 156, 276, 348], 13089970/10^8, 185639142/10^8⟩
theorem cell5857_ok : cell5857.linearCheck = true ∨ cell5857.check = true :=
  Or.inr (by decide +kernel)

def cell5858 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 11, 15], ![60, 60, 156, 276, 372], 13089970/10^8, 176726979/10^8⟩
theorem cell5858_ok : cell5858.linearCheck = true ∨ cell5858.check = true :=
  Or.inl (by decide +kernel)

def cell5859 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 12, 13], ![60, 60, 156, 300, 324], 13089970/10^8, 177992159/10^8⟩
theorem cell5859_ok : cell5859.linearCheck = true ∨ cell5859.check = true :=
  Or.inl (by decide +kernel)

def cell5860 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 12, 14], ![60, 60, 156, 300, 348], 13089970/10^8, 161577034/10^8⟩
theorem cell5860_ok : cell5860.linearCheck = true ∨ cell5860.check = true :=
  Or.inl (by decide +kernel)

def cell5861 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 12, 15], ![60, 60, 156, 300, 372], 13089970/10^8, 154406719/10^8⟩
theorem cell5861_ok : cell5861.linearCheck = true ∨ cell5861.check = true :=
  Or.inl (by decide +kernel)

def cell5862 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 13, 13], ![60, 60, 156, 324, 324], 13089970/10^8, 156657591/10^8⟩
theorem cell5862_ok : cell5862.linearCheck = true ∨ cell5862.check = true :=
  Or.inl (by decide +kernel)

def cell5863 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 13, 14], ![60, 60, 156, 324, 348], 13089970/10^8, 142422102/10^8⟩
theorem cell5863_ok : cell5863.linearCheck = true ∨ cell5863.check = true :=
  Or.inl (by decide +kernel)

def cell5864 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 13, 15], ![60, 60, 156, 324, 372], 13089970/10^8, 138559432/10^8⟩
theorem cell5864_ok : cell5864.linearCheck = true ∨ cell5864.check = true :=
  Or.inl (by decide +kernel)

def cell5865 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 14, 18], ![60, 60, 156, 348, 444], 13089970/10^8, 189386026/10^8⟩
theorem cell5865_ok : cell5865.linearCheck = true ∨ cell5865.check = true :=
  Or.inr (by decide +kernel)

def cell5866 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 16, 16], ![60, 60, 156, 396, 396], 13089970/10^8, 172896572/10^8⟩
theorem cell5866_ok : cell5866.linearCheck = true ∨ cell5866.check = true :=
  Or.inl (by decide +kernel)

def cell5867 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 17, 21], ![60, 60, 156, 420, 516], 13089970/10^8, 317786078/10^8⟩
theorem cell5867_ok : cell5867.linearCheck = true ∨ cell5867.check = true :=
  Or.inl (by decide +kernel)

def cell5868 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 18, 20], ![60, 60, 156, 444, 492], 13089970/10^8, 322349752/10^8⟩
theorem cell5868_ok : cell5868.linearCheck = true ∨ cell5868.check = true :=
  Or.inl (by decide +kernel)

def cell5869 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 18, 21], ![60, 60, 156, 444, 516], 13089970/10^8, 343444264/10^8⟩
theorem cell5869_ok : cell5869.linearCheck = true ∨ cell5869.check = true :=
  Or.inl (by decide +kernel)

def cell5870 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 19, 19], ![60, 60, 156, 468, 468], 13089970/10^8, 324173396/10^8⟩
theorem cell5870_ok : cell5870.linearCheck = true ∨ cell5870.check = true :=
  Or.inl (by decide +kernel)

def cell5871 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 19, 20], ![60, 60, 156, 468, 492], 13089970/10^8, 348251687/10^8⟩
theorem cell5871_ok : cell5871.linearCheck = true ∨ cell5871.check = true :=
  Or.inl (by decide +kernel)

def cell5872 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 19, 21], ![60, 60, 156, 468, 516], 13089970/10^8, 369464750/10^8⟩
theorem cell5872_ok : cell5872.linearCheck = true ∨ cell5872.check = true :=
  Or.inl (by decide +kernel)

def cell5873 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 20, 20], ![60, 60, 156, 492, 492], 13089970/10^8, 372603075/10^8⟩
theorem cell5873_ok : cell5873.linearCheck = true ∨ cell5873.check = true :=
  Or.inl (by decide +kernel)

def cell5874 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 20, 21], ![60, 60, 156, 492, 516], 13089970/10^8, 394175773/10^8⟩
theorem cell5874_ok : cell5874.linearCheck = true ∨ cell5874.check = true :=
  Or.inl (by decide +kernel)

def cell5875 : QuadraticCell :=
  ⟨24, ![2, 2, 6, 21, 21], ![60, 60, 156, 516, 516], 13089970/10^8, 416267938/10^8⟩
theorem cell5875_ok : cell5875.linearCheck = true ∨ cell5875.check = true :=
  Or.inl (by decide +kernel)

def cell5876 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 7, 10], ![60, 60, 180, 180, 252], 13089970/10^8, 356284999/10^8⟩
theorem cell5876_ok : cell5876.linearCheck = true ∨ cell5876.check = true :=
  Or.inl (by decide +kernel)

def cell5877 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 7, 11], ![60, 60, 180, 180, 276], 13089970/10^8, 330180483/10^8⟩
theorem cell5877_ok : cell5877.linearCheck = true ∨ cell5877.check = true :=
  Or.inl (by decide +kernel)

def cell5878 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 7, 19], ![60, 60, 180, 180, 468], 13089970/10^8, 307299898/10^8⟩
theorem cell5878_ok : cell5878.linearCheck = true ∨ cell5878.check = true :=
  Or.inr (by decide +kernel)

def cell5879 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 7, 20], ![60, 60, 180, 180, 492], 13089970/10^8, 332671784/10^8⟩
theorem cell5879_ok : cell5879.linearCheck = true ∨ cell5879.check = true :=
  Or.inl (by decide +kernel)

def cell5880 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 7, 21], ![60, 60, 180, 180, 516], 13089970/10^8, 358763338/10^8⟩
theorem cell5880_ok : cell5880.linearCheck = true ∨ cell5880.check = true :=
  Or.inl (by decide +kernel)

def cell5881 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 8, 10], ![60, 60, 180, 204, 252], 13089970/10^8, 338469449/10^8⟩
theorem cell5881_ok : cell5881.linearCheck = true ∨ cell5881.check = true :=
  Or.inl (by decide +kernel)

def cell5882 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 8, 11], ![60, 60, 180, 204, 276], 13089970/10^8, 312418761/10^8⟩
theorem cell5882_ok : cell5882.linearCheck = true ∨ cell5882.check = true :=
  Or.inl (by decide +kernel)

def cell5883 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 8, 20], ![60, 60, 180, 204, 492], 13089970/10^8, 307299898/10^8⟩
theorem cell5883_ok : cell5883.linearCheck = true ∨ cell5883.check = true :=
  Or.inr (by decide +kernel)

def cell5884 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 8, 21], ![60, 60, 180, 204, 516], 13089970/10^8, 333402638/10^8⟩
theorem cell5884_ok : cell5884.linearCheck = true ∨ cell5884.check = true :=
  Or.inl (by decide +kernel)

def cell5885 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 9, 10], ![60, 60, 180, 228, 252], 13089970/10^8, 317044110/10^8⟩
theorem cell5885_ok : cell5885.linearCheck = true ∨ cell5885.check = true :=
  Or.inl (by decide +kernel)

def cell5886 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 9, 21], ![60, 60, 180, 228, 516], 13089970/10^8, 307299898/10^8⟩
theorem cell5886_ok : cell5886.linearCheck = true ∨ cell5886.check = true :=
  Or.inr (by decide +kernel)

def cell5887 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 10, 15], ![60, 60, 180, 252, 372], 13089970/10^8, 185639142/10^8⟩
theorem cell5887_ok : cell5887.linearCheck = true ∨ cell5887.check = true :=
  Or.inr (by decide +kernel)

def cell5888 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 11, 14], ![60, 60, 180, 276, 348], 13089970/10^8, 171518939/10^8⟩
theorem cell5888_ok : cell5888.linearCheck = true ∨ cell5888.check = true :=
  Or.inl (by decide +kernel)

def cell5889 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 11, 15], ![60, 60, 180, 276, 372], 13089970/10^8, 159711605/10^8⟩
theorem cell5889_ok : cell5889.linearCheck = true ∨ cell5889.check = true :=
  Or.inl (by decide +kernel)

def cell5890 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 12, 13], ![60, 60, 180, 300, 324], 13089970/10^8, 165358965/10^8⟩
theorem cell5890_ok : cell5890.linearCheck = true ∨ cell5890.check = true :=
  Or.inl (by decide +kernel)

def cell5891 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 12, 14], ![60, 60, 180, 300, 348], 13089970/10^8, 146344644/10^8⟩
theorem cell5891_ok : cell5891.linearCheck = true ∨ cell5891.check = true :=
  Or.inl (by decide +kernel)

def cell5892 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 12, 15], ![60, 60, 180, 300, 372], 13089970/10^8, 135902791/10^8⟩
theorem cell5892_ok : cell5892.linearCheck = true ∨ cell5892.check = true :=
  Or.inl (by decide +kernel)

def cell5893 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 13, 13], ![60, 60, 180, 324, 324], 13089970/10^8, 142140704/10^8⟩
theorem cell5893_ok : cell5893.linearCheck = true ∨ cell5893.check = true :=
  Or.inl (by decide +kernel)

def cell5894 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 13, 14], ![60, 60, 180, 324, 348], 13089970/10^8, 124874625/10^8⟩
theorem cell5894_ok : cell5894.linearCheck = true ∨ cell5894.check = true :=
  Or.inl (by decide +kernel)

def cell5895 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 13, 15], ![60, 60, 180, 324, 372], 13089970/10^8, 117587626/10^8⟩
theorem cell5895_ok : cell5895.linearCheck = true ∨ cell5895.check = true :=
  Or.inl (by decide +kernel)

def cell5896 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 14, 18], ![60, 60, 180, 348, 444], 13089970/10^8, 163345605/10^8⟩
theorem cell5896_ok : cell5896.linearCheck = true ∨ cell5896.check = true :=
  Or.inl (by decide +kernel)

def cell5897 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 14, 19], ![60, 60, 180, 348, 468], 13089970/10^8, 189386026/10^8⟩
theorem cell5897_ok : cell5897.linearCheck = true ∨ cell5897.check = true :=
  Or.inr (by decide +kernel)

def cell5898 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 15, 18], ![60, 60, 180, 372, 444], 13089970/10^8, 176224596/10^8⟩
theorem cell5898_ok : cell5898.linearCheck = true ∨ cell5898.check = true :=
  Or.inl (by decide +kernel)

def cell5899 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 16, 16], ![60, 60, 180, 396, 396], 13089970/10^8, 146831830/10^8⟩
theorem cell5899_ok : cell5899.linearCheck = true ∨ cell5899.check = true :=
  Or.inl (by decide +kernel)

def cell5900 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 16, 17], ![60, 60, 180, 396, 420], 13089970/10^8, 170586108/10^8⟩
theorem cell5900_ok : cell5900.linearCheck = true ∨ cell5900.check = true :=
  Or.inl (by decide +kernel)

def cell5901 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 18, 21], ![60, 60, 180, 444, 516], 13089970/10^8, 317437695/10^8⟩
theorem cell5901_ok : cell5901.linearCheck = true ∨ cell5901.check = true :=
  Or.inl (by decide +kernel)

def cell5902 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 19, 20], ![60, 60, 180, 468, 492], 13089970/10^8, 322349752/10^8⟩
theorem cell5902_ok : cell5902.linearCheck = true ∨ cell5902.check = true :=
  Or.inl (by decide +kernel)

def cell5903 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 19, 21], ![60, 60, 180, 468, 516], 13089970/10^8, 343444264/10^8⟩
theorem cell5903_ok : cell5903.linearCheck = true ∨ cell5903.check = true :=
  Or.inl (by decide +kernel)

def cell5904 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 20, 20], ![60, 60, 180, 492, 492], 13089970/10^8, 346621770/10^8⟩
theorem cell5904_ok : cell5904.linearCheck = true ∨ cell5904.check = true :=
  Or.inl (by decide +kernel)

def cell5905 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 20, 21], ![60, 60, 180, 492, 516], 13089970/10^8, 368113809/10^8⟩
theorem cell5905_ok : cell5905.linearCheck = true ∨ cell5905.check = true :=
  Or.inl (by decide +kernel)

def cell5906 : QuadraticCell :=
  ⟨24, ![2, 2, 7, 21, 21], ![60, 60, 180, 516, 516], 13089970/10^8, 390169025/10^8⟩
theorem cell5906_ok : cell5906.linearCheck = true ∨ cell5906.check = true :=
  Or.inl (by decide +kernel)

def cell5907 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 8, 21], ![60, 60, 204, 204, 516], 13089970/10^8, 308166306/10^8⟩
theorem cell5907_ok : cell5907.linearCheck = true ∨ cell5907.check = true :=
  Or.inr (by decide +kernel)

def cell5908 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 9, 16], ![60, 60, 204, 228, 396], 13089970/10^8, 187580723/10^8⟩
theorem cell5908_ok : cell5908.linearCheck = true ∨ cell5908.check = true :=
  Or.inr (by decide +kernel)

def cell5909 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 9, 17], ![60, 60, 204, 228, 420], 13089970/10^8, 193960467/10^8⟩
theorem cell5909_ok : cell5909.linearCheck = true ∨ cell5909.check = true :=
  Or.inr (by decide +kernel)

def cell5910 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 12, 12], ![60, 60, 204, 300, 300], 13089970/10^8, 174983081/10^8⟩
theorem cell5910_ok : cell5910.linearCheck = true ∨ cell5910.check = true :=
  Or.inl (by decide +kernel)

def cell5911 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 12, 13], ![60, 60, 204, 300, 324], 13089970/10^8, 149897517/10^8⟩
theorem cell5911_ok : cell5911.linearCheck = true ∨ cell5911.check = true :=
  Or.inl (by decide +kernel)

def cell5912 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 13, 13], ![60, 60, 204, 324, 324], 13089970/10^8, 125229468/10^8⟩
theorem cell5912_ok : cell5912.linearCheck = true ∨ cell5912.check = true :=
  Or.inl (by decide +kernel)

def cell5913 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 14, 18], ![60, 60, 204, 348, 444], 13089970/10^8, 137774650/10^8⟩
theorem cell5913_ok : cell5913.linearCheck = true ∨ cell5913.check = true :=
  Or.inl (by decide +kernel)

def cell5914 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 14, 19], ![60, 60, 204, 348, 468], 13089970/10^8, 163861556/10^8⟩
theorem cell5914_ok : cell5914.linearCheck = true ∨ cell5914.check = true :=
  Or.inl (by decide +kernel)

def cell5915 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 15, 18], ![60, 60, 204, 372, 444], 13089970/10^8, 151665467/10^8⟩
theorem cell5915_ok : cell5915.linearCheck = true ∨ cell5915.check = true :=
  Or.inl (by decide +kernel)

def cell5916 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 15, 19], ![60, 60, 204, 372, 468], 13089970/10^8, 177630664/10^8⟩
theorem cell5916_ok : cell5916.linearCheck = true ∨ cell5916.check = true :=
  Or.inl (by decide +kernel)

def cell5917 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 16, 18], ![60, 60, 204, 396, 444], 13089970/10^8, 172843120/10^8⟩
theorem cell5917_ok : cell5917.linearCheck = true ∨ cell5917.check = true :=
  Or.inl (by decide +kernel)

def cell5918 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 19, 21], ![60, 60, 204, 468, 516], 13089970/10^8, 319003316/10^8⟩
theorem cell5918_ok : cell5918.linearCheck = true ∨ cell5918.check = true :=
  Or.inl (by decide +kernel)

def cell5919 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 20, 20], ![60, 60, 204, 492, 492], 13089970/10^8, 322349752/10^8⟩
theorem cell5919_ok : cell5919.linearCheck = true ∨ cell5919.check = true :=
  Or.inl (by decide +kernel)

def cell5920 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 20, 21], ![60, 60, 204, 492, 516], 13089970/10^8, 343444264/10^8⟩
theorem cell5920_ok : cell5920.linearCheck = true ∨ cell5920.check = true :=
  Or.inl (by decide +kernel)

def cell5921 : QuadraticCell :=
  ⟨24, ![2, 2, 8, 21, 21], ![60, 60, 204, 516, 516], 13089970/10^8, 365186979/10^8⟩
theorem cell5921_ok : cell5921.linearCheck = true ∨ cell5921.check = true :=
  Or.inl (by decide +kernel)

def cell5922 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 9, 16], ![60, 60, 228, 228, 396], 13089970/10^8, 163239181/10^8⟩
theorem cell5922_ok : cell5922.linearCheck = true ∨ cell5922.check = true :=
  Or.inl (by decide +kernel)

def cell5923 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 9, 17], ![60, 60, 228, 228, 420], 13089970/10^8, 168522051/10^8⟩
theorem cell5923_ok : cell5923.linearCheck = true ∨ cell5923.check = true :=
  Or.inl (by decide +kernel)

def cell5924 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 9, 18], ![60, 60, 228, 228, 444], 13089970/10^8, 183359563/10^8⟩
theorem cell5924_ok : cell5924.linearCheck = true ∨ cell5924.check = true :=
  Or.inr (by decide +kernel)

def cell5925 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 11, 20], ![60, 60, 228, 276, 492], 13089970/10^8, 182855739/10^8⟩
theorem cell5925_ok : cell5925.linearCheck = true ∨ cell5925.check = true :=
  Or.inr (by decide +kernel)

def cell5926 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 12, 12], ![60, 60, 228, 300, 300], 13089970/10^8, 157666578/10^8⟩
theorem cell5926_ok : cell5926.linearCheck = true ∨ cell5926.check = true :=
  Or.inl (by decide +kernel)

def cell5927 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 12, 13], ![60, 60, 228, 300, 324], 13089970/10^8, 131872743/10^8⟩
theorem cell5927_ok : cell5927.linearCheck = true ∨ cell5927.check = true :=
  Or.inl (by decide +kernel)

def cell5928 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 13, 13], ![60, 60, 228, 324, 324], 13089970/10^8, 106231153/10^8⟩
theorem cell5928_ok : cell5928.linearCheck = true ∨ cell5928.check = true :=
  Or.inl (by decide +kernel)

def cell5929 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 14, 18], ![60, 60, 228, 348, 444], 13089970/10^8, 115290968/10^8⟩
theorem cell5929_ok : cell5929.linearCheck = true ∨ cell5929.check = true :=
  Or.inl (by decide +kernel)

def cell5930 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 14, 19], ![60, 60, 228, 348, 468], 13089970/10^8, 141352039/10^8⟩
theorem cell5930_ok : cell5930.linearCheck = true ∨ cell5930.check = true :=
  Or.inl (by decide +kernel)

def cell5931 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 15, 18], ![60, 60, 228, 372, 444], 13089970/10^8, 131577229/10^8⟩
theorem cell5931_ok : cell5931.linearCheck = true ∨ cell5931.check = true :=
  Or.inl (by decide +kernel)

def cell5932 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 15, 19], ![60, 60, 228, 372, 468], 13089970/10^8, 157106468/10^8⟩
theorem cell5932_ok : cell5932.linearCheck = true ∨ cell5932.check = true :=
  Or.inl (by decide +kernel)

def cell5933 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 16, 18], ![60, 60, 228, 396, 444], 13089970/10^8, 154376604/10^8⟩
theorem cell5933_ok : cell5933.linearCheck = true ∨ cell5933.check = true :=
  Or.inl (by decide +kernel)

def cell5934 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 16, 19], ![60, 60, 228, 396, 468], 13089970/10^8, 179348192/10^8⟩
theorem cell5934_ok : cell5934.linearCheck = true ∨ cell5934.check = true :=
  Or.inl (by decide +kernel)

def cell5935 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 17, 18], ![60, 60, 228, 420, 444], 13089970/10^8, 180017818/10^8⟩
theorem cell5935_ok : cell5935.linearCheck = true ∨ cell5935.check = true :=
  Or.inr (by decide +kernel)

def cell5936 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 20, 21], ![60, 60, 228, 492, 516], 13089970/10^8, 322349752/10^8⟩
theorem cell5936_ok : cell5936.linearCheck = true ∨ cell5936.check = true :=
  Or.inl (by decide +kernel)

def cell5937 : QuadraticCell :=
  ⟨24, ![2, 2, 9, 21, 21], ![60, 60, 228, 516, 516], 13089970/10^8, 343444264/10^8⟩
theorem cell5937_ok : cell5937.linearCheck = true ∨ cell5937.check = true :=
  Or.inl (by decide +kernel)

def cell5938 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 10, 20], ![60, 60, 252, 252, 492], 13089970/10^8, 179758630/10^8⟩
theorem cell5938_ok : cell5938.linearCheck = true ∨ cell5938.check = true :=
  Or.inr (by decide +kernel)

def cell5939 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 11, 20], ![60, 60, 252, 276, 492], 13089970/10^8, 158664666/10^8⟩
theorem cell5939_ok : cell5939.linearCheck = true ∨ cell5939.check = true :=
  Or.inl (by decide +kernel)

def cell5940 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 11, 21], ![60, 60, 252, 276, 516], 13089970/10^8, 184506626/10^8⟩
theorem cell5940_ok : cell5940.linearCheck = true ∨ cell5940.check = true :=
  Or.inr (by decide +kernel)

def cell5941 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 16, 18], ![60, 60, 252, 396, 444], 13089970/10^8, 144543731/10^8⟩
theorem cell5941_ok : cell5941.linearCheck = true ∨ cell5941.check = true :=
  Or.inl (by decide +kernel)

def cell5942 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 16, 19], ![60, 60, 252, 396, 468], 13089970/10^8, 168115333/10^8⟩
theorem cell5942_ok : cell5942.linearCheck = true ∨ cell5942.check = true :=
  Or.inl (by decide +kernel)

def cell5943 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 16, 20], ![60, 60, 252, 396, 492], 13089970/10^8, 189252686/10^8⟩
theorem cell5943_ok : cell5943.linearCheck = true ∨ cell5943.check = true :=
  Or.inr (by decide +kernel)

def cell5944 : QuadraticCell :=
  ⟨24, ![2, 2, 10, 17, 18], ![60, 60, 252, 420, 444], 13089970/10^8, 170629445/10^8⟩
theorem cell5944_ok : cell5944.linearCheck = true ∨ cell5944.check = true :=
  Or.inl (by decide +kernel)

def cell5945 : QuadraticCell :=
  ⟨24, ![2, 2, 11, 11, 20], ![60, 60, 276, 276, 492], 13089970/10^8, 139279410/10^8⟩
theorem cell5945_ok : cell5945.linearCheck = true ∨ cell5945.check = true :=
  Or.inl (by decide +kernel)

def cell5946 : QuadraticCell :=
  ⟨24, ![2, 2, 11, 11, 21], ![60, 60, 276, 276, 516], 13089970/10^8, 164580100/10^8⟩
theorem cell5946_ok : cell5946.linearCheck = true ∨ cell5946.check = true :=
  Or.inl (by decide +kernel)

def cell5947 : QuadraticCell :=
  ⟨24, ![2, 2, 11, 16, 18], ![60, 60, 276, 396, 444], 13089970/10^8, 145798876/10^8⟩
theorem cell5947_ok : cell5947.linearCheck = true ∨ cell5947.check = true :=
  Or.inl (by decide +kernel)

def cell5948 : QuadraticCell :=
  ⟨24, ![2, 2, 11, 16, 19], ![60, 60, 276, 396, 468], 13089970/10^8, 167169686/10^8⟩
theorem cell5948_ok : cell5948.linearCheck = true ∨ cell5948.check = true :=
  Or.inl (by decide +kernel)

def cell5949 : QuadraticCell :=
  ⟨24, ![2, 2, 11, 16, 20], ![60, 60, 276, 396, 492], 13089970/10^8, 185837979/10^8⟩
theorem cell5949_ok : cell5949.linearCheck = true ∨ cell5949.check = true :=
  Or.inr (by decide +kernel)

def cell5950 : QuadraticCell :=
  ⟨24, ![2, 2, 11, 17, 18], ![60, 60, 276, 420, 444], 13089970/10^8, 171694000/10^8⟩
theorem cell5950_ok : cell5950.linearCheck = true ∨ cell5950.check = true :=
  Or.inl (by decide +kernel)

def cell5951 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 14, 20], ![60, 60, 300, 348, 492], 13089970/10^8, 144543731/10^8⟩
theorem cell5951_ok : cell5951.linearCheck = true ∨ cell5951.check = true :=
  Or.inl (by decide +kernel)

def cell5952 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 14, 21], ![60, 60, 300, 348, 516], 13089970/10^8, 160059282/10^8⟩
theorem cell5952_ok : cell5952.linearCheck = true ∨ cell5952.check = true :=
  Or.inl (by decide +kernel)

def cell5953 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 15, 20], ![60, 60, 300, 372, 492], 13089970/10^8, 167169686/10^8⟩
theorem cell5953_ok : cell5953.linearCheck = true ∨ cell5953.check = true :=
  Or.inl (by decide +kernel)

def cell5954 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 15, 21], ![60, 60, 300, 372, 516], 13089970/10^8, 180753388/10^8⟩
theorem cell5954_ok : cell5954.linearCheck = true ∨ cell5954.check = true :=
  Or.inr (by decide +kernel)

def cell5955 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 16, 16], ![60, 60, 300, 396, 396], 13089970/10^8, 112582639/10^8⟩
theorem cell5955_ok : cell5955.linearCheck = true ∨ cell5955.check = true :=
  Or.inl (by decide +kernel)

def cell5956 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 16, 17], ![60, 60, 300, 396, 420], 13089970/10^8, 136270459/10^8⟩
theorem cell5956_ok : cell5956.linearCheck = true ∨ cell5956.check = true :=
  Or.inl (by decide +kernel)

def cell5957 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 16, 18], ![60, 60, 300, 396, 444], 13089970/10^8, 157799136/10^8⟩
theorem cell5957_ok : cell5957.linearCheck = true ∨ cell5957.check = true :=
  Or.inl (by decide +kernel)

def cell5958 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 16, 19], ![60, 60, 300, 396, 468], 13089970/10^8, 176737650/10^8⟩
theorem cell5958_ok : cell5958.linearCheck = true ∨ cell5958.check = true :=
  Or.inl (by decide +kernel)

def cell5959 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 17, 17], ![60, 60, 300, 420, 420], 13089970/10^8, 160709029/10^8⟩
theorem cell5959_ok : cell5959.linearCheck = true ∨ cell5959.check = true :=
  Or.inl (by decide +kernel)

def cell5960 : QuadraticCell :=
  ⟨24, ![2, 2, 12, 17, 18], ![60, 60, 300, 420, 444], 13089970/10^8, 182961325/10^8⟩
theorem cell5960_ok : cell5960.linearCheck = true ∨ cell5960.check = true :=
  Or.inr (by decide +kernel)

def cell5961 : QuadraticCell :=
  ⟨24, ![2, 2, 13, 14, 20], ![60, 60, 324, 348, 492], 13089970/10^8, 158334480/10^8⟩
theorem cell5961_ok : cell5961.linearCheck = true ∨ cell5961.check = true :=
  Or.inl (by decide +kernel)

def cell5962 : QuadraticCell :=
  ⟨24, ![2, 2, 13, 14, 21], ![60, 60, 324, 348, 516], 13089970/10^8, 170629445/10^8⟩
theorem cell5962_ok : cell5962.linearCheck = true ∨ cell5962.check = true :=
  Or.inl (by decide +kernel)

def cell5963 : QuadraticCell :=
  ⟨24, ![2, 2, 13, 15, 20], ![60, 60, 324, 372, 492], 13089970/10^8, 182491055/10^8⟩
theorem cell5963_ok : cell5963.linearCheck = true ∨ cell5963.check = true :=
  Or.inr (by decide +kernel)

def cell5964 : QuadraticCell :=
  ⟨24, ![2, 2, 13, 16, 16], ![60, 60, 324, 396, 396], 13089970/10^8, 135330749/10^8⟩
theorem cell5964_ok : cell5964.linearCheck = true ∨ cell5964.check = true :=
  Or.inl (by decide +kernel)

def cell5965 : QuadraticCell :=
  ⟨24, ![2, 2, 13, 16, 17], ![60, 60, 324, 396, 420], 13089970/10^8, 157767811/10^8⟩
theorem cell5965_ok : cell5965.linearCheck = true ∨ cell5965.check = true :=
  Or.inl (by decide +kernel)

def cell5966 : QuadraticCell :=
  ⟨24, ![2, 2, 13, 16, 18], ![60, 60, 324, 396, 444], 13089970/10^8, 177691794/10^8⟩
theorem cell5966_ok : cell5966.linearCheck = true ∨ cell5966.check = true :=
  Or.inl (by decide +kernel)

def cell5967 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 14, 18], ![60, 60, 348, 348, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell5967_ok : cell5967.linearCheck = true ∨ cell5967.check = true :=
  Or.inl (by decide +kernel)

def cell5968 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 14, 19], ![60, 60, 348, 348, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell5968_ok : cell5968.linearCheck = true ∨ cell5968.check = true :=
  Or.inl (by decide +kernel)

def cell5969 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 14, 20], ![60, 60, 348, 348, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell5969_ok : cell5969.linearCheck = true ∨ cell5969.check = true :=
  Or.inl (by decide +kernel)

def cell5970 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 14, 21], ![60, 60, 348, 348, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell5970_ok : cell5970.linearCheck = true ∨ cell5970.check = true :=
  Or.inr (by decide +kernel)

def cell5971 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 15, 18], ![60, 60, 348, 372, 444], 13089970/10^8, 176425568/10^8⟩
theorem cell5971_ok : cell5971.linearCheck = true ∨ cell5971.check = true :=
  Or.inl (by decide +kernel)

def cell5972 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 19, 21], ![60, 60, 348, 468, 516], 13089970/10^8, 310979598/10^8⟩
theorem cell5972_ok : cell5972.linearCheck = true ∨ cell5972.check = true :=
  Or.inl (by decide +kernel)

def cell5973 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 20, 20], ![60, 60, 348, 492, 492], 13089970/10^8, 316571515/10^8⟩
theorem cell5973_ok : cell5973.linearCheck = true ∨ cell5973.check = true :=
  Or.inl (by decide +kernel)

def cell5974 : QuadraticCell :=
  ⟨24, ![2, 2, 14, 20, 21], ![60, 60, 348, 492, 516], 13089970/10^8, 329248022/10^8⟩
theorem cell5974_ok : cell5974.linearCheck = true ∨ cell5974.check = true :=
  Or.inl (by decide +kernel)

def cell5975 : QuadraticCell :=
  ⟨24, ![2, 2, 15, 18, 21], ![60, 60, 372, 444, 516], 13089970/10^8, 313107802/10^8⟩
theorem cell5975_ok : cell5975.linearCheck = true ∨ cell5975.check = true :=
  Or.inl (by decide +kernel)

def cell5976 : QuadraticCell :=
  ⟨24, ![2, 2, 15, 19, 20], ![60, 60, 372, 468, 492], 13089970/10^8, 323871741/10^8⟩
theorem cell5976_ok : cell5976.linearCheck = true ∨ cell5976.check = true :=
  Or.inl (by decide +kernel)

def cell5977 : QuadraticCell :=
  ⟨24, ![2, 2, 15, 19, 21], ![60, 60, 372, 468, 516], 13089970/10^8, 334309909/10^8⟩
theorem cell5977_ok : cell5977.linearCheck = true ∨ cell5977.check = true :=
  Or.inl (by decide +kernel)

def cell5978 : QuadraticCell :=
  ⟨24, ![2, 2, 15, 20, 20], ![60, 60, 372, 492, 492], 13089970/10^8, 340036897/10^8⟩
theorem cell5978_ok : cell5978.linearCheck = true ∨ cell5978.check = true :=
  Or.inl (by decide +kernel)

def cell5979 : QuadraticCell :=
  ⟨24, ![2, 2, 15, 20, 21], ![60, 60, 372, 492, 516], 13089970/10^8, 351869048/10^8⟩
theorem cell5979_ok : cell5979.linearCheck = true ∨ cell5979.check = true :=
  Or.inl (by decide +kernel)

def cell5980 : QuadraticCell :=
  ⟨24, ![2, 2, 16, 17, 21], ![60, 60, 396, 420, 516], 13089970/10^8, 315054567/10^8⟩
theorem cell5980_ok : cell5980.linearCheck = true ∨ cell5980.check = true :=
  Or.inl (by decide +kernel)

def cell5981 : QuadraticCell :=
  ⟨24, ![2, 2, 16, 20, 20], ![60, 60, 396, 492, 492], 13089970/10^8, 365773026/10^8⟩
theorem cell5981_ok : cell5981.linearCheck = true ∨ cell5981.check = true :=
  Or.inl (by decide +kernel)

def cell5982 : QuadraticCell :=
  ⟨24, ![2, 2, 16, 20, 21], ![60, 60, 396, 492, 516], 13089970/10^8, 377265694/10^8⟩
theorem cell5982_ok : cell5982.linearCheck = true ∨ cell5982.check = true :=
  Or.inl (by decide +kernel)

def cell5983 : QuadraticCell :=
  ⟨24, ![2, 2, 17, 17, 20], ![60, 60, 420, 420, 492], 13089970/10^8, 332271040/10^8⟩
theorem cell5983_ok : cell5983.linearCheck = true ∨ cell5983.check = true :=
  Or.inl (by decide +kernel)

def cell5984 : QuadraticCell :=
  ⟨24, ![2, 2, 17, 17, 21], ![60, 60, 420, 420, 516], 13089970/10^8, 340828949/10^8⟩
theorem cell5984_ok : cell5984.linearCheck = true ∨ cell5984.check = true :=
  Or.inl (by decide +kernel)

def cell5985 : QuadraticCell :=
  ⟨24, ![2, 2, 17, 20, 20], ![60, 60, 420, 492, 492], 13089970/10^8, 391757664/10^8⟩
theorem cell5985_ok : cell5985.linearCheck = true ∨ cell5985.check = true :=
  Or.inl (by decide +kernel)

def cell5986 : QuadraticCell :=
  ⟨24, ![2, 2, 17, 20, 21], ![60, 60, 420, 492, 516], 13089970/10^8, 403354743/10^8⟩
theorem cell5986_ok : cell5986.linearCheck = true ∨ cell5986.check = true :=
  Or.inl (by decide +kernel)

def cell5987 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 8, 10], ![60, 84, 84, 204, 252], 13089970/10^8, 368133462/10^8⟩
theorem cell5987_ok : cell5987.linearCheck = true ∨ cell5987.check = true :=
  Or.inl (by decide +kernel)

def cell5988 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 8, 11], ![60, 84, 84, 204, 276], 13089970/10^8, 342349519/10^8⟩
theorem cell5988_ok : cell5988.linearCheck = true ∨ cell5988.check = true :=
  Or.inl (by decide +kernel)

def cell5989 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 9, 10], ![60, 84, 84, 228, 252], 13089970/10^8, 343946615/10^8⟩
theorem cell5989_ok : cell5989.linearCheck = true ∨ cell5989.check = true :=
  Or.inl (by decide +kernel)

def cell5990 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 9, 11], ![60, 84, 84, 228, 276], 13089970/10^8, 318057518/10^8⟩
theorem cell5990_ok : cell5990.linearCheck = true ∨ cell5990.check = true :=
  Or.inl (by decide +kernel)

def cell5991 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 10, 10], ![60, 84, 84, 252, 252], 13089970/10^8, 318109812/10^8⟩
theorem cell5991_ok : cell5991.linearCheck = true ∨ cell5991.check = true :=
  Or.inl (by decide +kernel)

def cell5992 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 12, 13], ![60, 84, 84, 300, 324], 13089970/10^8, 200754263/10^8⟩
theorem cell5992_ok : cell5992.linearCheck = true ∨ cell5992.check = true :=
  Or.inr (by decide +kernel)

def cell5993 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 12, 14], ![60, 84, 84, 300, 348], 13089970/10^8, 190360944/10^8⟩
theorem cell5993_ok : cell5993.linearCheck = true ∨ cell5993.check = true :=
  Or.inr (by decide +kernel)

def cell5994 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 12, 15], ![60, 84, 84, 300, 372], 13089970/10^8, 189919118/10^8⟩
theorem cell5994_ok : cell5994.linearCheck = true ∨ cell5994.check = true :=
  Or.inr (by decide +kernel)

def cell5995 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 13, 13], ![60, 84, 84, 324, 324], 13089970/10^8, 184337492/10^8⟩
theorem cell5995_ok : cell5995.linearCheck = true ∨ cell5995.check = true :=
  Or.inr (by decide +kernel)

def cell5996 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 13, 14], ![60, 84, 84, 324, 348], 13089970/10^8, 176725354/10^8⟩
theorem cell5996_ok : cell5996.linearCheck = true ∨ cell5996.check = true :=
  Or.inl (by decide +kernel)

def cell5997 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 13, 15], ![60, 84, 84, 324, 372], 13089970/10^8, 179566692/10^8⟩
theorem cell5997_ok : cell5997.linearCheck = true ∨ cell5997.check = true :=
  Or.inr (by decide +kernel)

def cell5998 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 14, 14], ![60, 84, 84, 348, 348], 13089970/10^8, 172760984/10^8⟩
theorem cell5998_ok : cell5998.linearCheck = true ∨ cell5998.check = true :=
  Or.inl (by decide +kernel)

def cell5999 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 14, 15], ![60, 84, 84, 348, 372], 13089970/10^8, 179374549/10^8⟩
theorem cell5999_ok : cell5999.linearCheck = true ∨ cell5999.check = true :=
  Or.inl (by decide +kernel)

def cell6000 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 14, 16], ![60, 84, 84, 348, 396], 13089970/10^8, 195089097/10^8⟩
theorem cell6000_ok : cell6000.linearCheck = true ∨ cell6000.check = true :=
  Or.inr (by decide +kernel)

def cell6001 : QuadraticCell :=
  ⟨24, ![2, 3, 3, 15, 15], ![60, 84, 84, 372, 372], 13089970/10^8, 189386026/10^8⟩
theorem cell6001_ok : cell6001.linearCheck = true ∨ cell6001.check = true :=
  Or.inr (by decide +kernel)

def cell6002 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 8, 10], ![60, 84, 108, 204, 252], 13089970/10^8, 371915574/10^8⟩
theorem cell6002_ok : cell6002.linearCheck = true ∨ cell6002.check = true :=
  Or.inl (by decide +kernel)

def cell6003 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 8, 11], ![60, 84, 108, 204, 276], 13089970/10^8, 345903714/10^8⟩
theorem cell6003_ok : cell6003.linearCheck = true ∨ cell6003.check = true :=
  Or.inl (by decide +kernel)

def cell6004 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 8, 12], ![60, 84, 108, 204, 300], 13089970/10^8, 321501348/10^8⟩
theorem cell6004_ok : cell6004.linearCheck = true ∨ cell6004.check = true :=
  Or.inl (by decide +kernel)

def cell6005 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 8, 13], ![60, 84, 108, 204, 324], 13089970/10^8, 300952302/10^8⟩
theorem cell6005_ok : cell6005.linearCheck = true ∨ cell6005.check = true :=
  Or.inr (by decide +kernel)

def cell6006 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 8, 20], ![60, 84, 108, 204, 492], 13089970/10^8, 362840882/10^8⟩
theorem cell6006_ok : cell6006.linearCheck = true ∨ cell6006.check = true :=
  Or.inl (by decide +kernel)

def cell6007 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 8, 21], ![60, 84, 108, 204, 516], 13089970/10^8, 388848567/10^8⟩
theorem cell6007_ok : cell6007.linearCheck = true ∨ cell6007.check = true :=
  Or.inl (by decide +kernel)

def cell6008 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 9, 10], ![60, 84, 108, 228, 252], 13089970/10^8, 348498183/10^8⟩
theorem cell6008_ok : cell6008.linearCheck = true ∨ cell6008.check = true :=
  Or.inl (by decide +kernel)

def cell6009 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 9, 11], ![60, 84, 108, 228, 276], 13089970/10^8, 322427562/10^8⟩
theorem cell6009_ok : cell6009.linearCheck = true ∨ cell6009.check = true :=
  Or.inl (by decide +kernel)

def cell6010 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 9, 12], ![60, 84, 108, 228, 300], 13089970/10^8, 297719723/10^8⟩
theorem cell6010_ok : cell6010.linearCheck = true ∨ cell6010.check = true :=
  Or.inr (by decide +kernel)

def cell6011 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 9, 20], ![60, 84, 108, 228, 492], 13089970/10^8, 336848289/10^8⟩
theorem cell6011_ok : cell6011.linearCheck = true ∨ cell6011.check = true :=
  Or.inl (by decide +kernel)

def cell6012 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 9, 21], ![60, 84, 108, 228, 516], 13089970/10^8, 362840882/10^8⟩
theorem cell6012_ok : cell6012.linearCheck = true ∨ cell6012.check = true :=
  Or.inl (by decide +kernel)

def cell6013 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 10, 10], ![60, 84, 108, 252, 252], 13089970/10^8, 323025637/10^8⟩
theorem cell6013_ok : cell6013.linearCheck = true ∨ cell6013.check = true :=
  Or.inl (by decide +kernel)

def cell6014 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 12, 13], ![60, 84, 108, 300, 324], 13089970/10^8, 201051561/10^8⟩
theorem cell6014_ok : cell6014.linearCheck = true ∨ cell6014.check = true :=
  Or.inr (by decide +kernel)

def cell6015 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 12, 14], ![60, 84, 108, 300, 348], 13089970/10^8, 187553675/10^8⟩
theorem cell6015_ok : cell6015.linearCheck = true ∨ cell6015.check = true :=
  Or.inr (by decide +kernel)

def cell6016 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 12, 15], ![60, 84, 108, 300, 372], 13089970/10^8, 183553367/10^8⟩
theorem cell6016_ok : cell6016.linearCheck = true ∨ cell6016.check = true :=
  Or.inr (by decide +kernel)

def cell6017 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 13, 13], ![60, 84, 108, 324, 324], 13089970/10^8, 182032974/10^8⟩
theorem cell6017_ok : cell6017.linearCheck = true ∨ cell6017.check = true :=
  Or.inr (by decide +kernel)

def cell6018 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 13, 14], ![60, 84, 108, 324, 348], 13089970/10^8, 170901081/10^8⟩
theorem cell6018_ok : cell6018.linearCheck = true ∨ cell6018.check = true :=
  Or.inl (by decide +kernel)

def cell6019 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 13, 15], ![60, 84, 108, 324, 372], 13089970/10^8, 170008826/10^8⟩
theorem cell6019_ok : cell6019.linearCheck = true ∨ cell6019.check = true :=
  Or.inl (by decide +kernel)

def cell6020 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 14, 16], ![60, 84, 108, 348, 396], 13089970/10^8, 179374549/10^8⟩
theorem cell6020_ok : cell6020.linearCheck = true ∨ cell6020.check = true :=
  Or.inl (by decide +kernel)

def cell6021 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 14, 17], ![60, 84, 108, 348, 420], 13089970/10^8, 199744501/10^8⟩
theorem cell6021_ok : cell6021.linearCheck = true ∨ cell6021.check = true :=
  Or.inr (by decide +kernel)

def cell6022 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 15, 16], ![60, 84, 108, 372, 396], 13089970/10^8, 189386026/10^8⟩
theorem cell6022_ok : cell6022.linearCheck = true ∨ cell6022.check = true :=
  Or.inr (by decide +kernel)

def cell6023 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 18, 19], ![60, 84, 108, 444, 468], 13089970/10^8, 332347791/10^8⟩
theorem cell6023_ok : cell6023.linearCheck = true ∨ cell6023.check = true :=
  Or.inl (by decide +kernel)

def cell6024 : QuadraticCell :=
  ⟨24, ![2, 3, 4, 19, 19], ![60, 84, 108, 468, 468], 13089970/10^8, 358223128/10^8⟩
theorem cell6024_ok : cell6024.linearCheck = true ∨ cell6024.check = true :=
  Or.inl (by decide +kernel)

def cell6025 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 8, 10], ![60, 84, 132, 204, 252], 13089970/10^8, 370702286/10^8⟩
theorem cell6025_ok : cell6025.linearCheck = true ∨ cell6025.check = true :=
  Or.inl (by decide +kernel)

def cell6026 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 8, 11], ![60, 84, 132, 204, 276], 13089970/10^8, 344598854/10^8⟩
theorem cell6026_ok : cell6026.linearCheck = true ∨ cell6026.check = true :=
  Or.inl (by decide +kernel)

def cell6027 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 8, 12], ![60, 84, 132, 204, 300], 13089970/10^8, 319545530/10^8⟩
theorem cell6027_ok : cell6027.linearCheck = true ∨ cell6027.check = true :=
  Or.inl (by decide +kernel)

def cell6028 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 8, 13], ![60, 84, 132, 204, 324], 13089970/10^8, 297719723/10^8⟩
theorem cell6028_ok : cell6028.linearCheck = true ∨ cell6028.check = true :=
  Or.inr (by decide +kernel)

def cell6029 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 8, 20], ![60, 84, 132, 204, 492], 13089970/10^8, 348473786/10^8⟩
theorem cell6029_ok : cell6029.linearCheck = true ∨ cell6029.check = true :=
  Or.inl (by decide +kernel)

def cell6030 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 8, 21], ![60, 84, 132, 204, 516], 13089970/10^8, 374569351/10^8⟩
theorem cell6030_ok : cell6030.linearCheck = true ∨ cell6030.check = true :=
  Or.inl (by decide +kernel)

def cell6031 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 9, 10], ![60, 84, 132, 228, 252], 13089970/10^8, 348183081/10^8⟩
theorem cell6031_ok : cell6031.linearCheck = true ∨ cell6031.check = true :=
  Or.inl (by decide +kernel)

def cell6032 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 9, 11], ![60, 84, 132, 228, 276], 13089970/10^8, 322086956/10^8⟩
theorem cell6032_ok : cell6032.linearCheck = true ∨ cell6032.check = true :=
  Or.inl (by decide +kernel)

def cell6033 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 9, 20], ![60, 84, 132, 228, 492], 13089970/10^8, 322379788/10^8⟩
theorem cell6033_ok : cell6033.linearCheck = true ∨ cell6033.check = true :=
  Or.inl (by decide +kernel)

def cell6034 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 9, 21], ![60, 84, 132, 228, 516], 13089970/10^8, 348473786/10^8⟩
theorem cell6034_ok : cell6034.linearCheck = true ∨ cell6034.check = true :=
  Or.inl (by decide +kernel)

def cell6035 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 10, 10], ![60, 84, 132, 252, 252], 13089970/10^8, 323231803/10^8⟩
theorem cell6035_ok : cell6035.linearCheck = true ∨ cell6035.check = true :=
  Or.inl (by decide +kernel)

def cell6036 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 12, 13], ![60, 84, 132, 300, 324], 13089970/10^8, 197908967/10^8⟩
theorem cell6036_ok : cell6036.linearCheck = true ∨ cell6036.check = true :=
  Or.inr (by decide +kernel)

def cell6037 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 12, 14], ![60, 84, 132, 300, 348], 13089970/10^8, 181545716/10^8⟩
theorem cell6037_ok : cell6037.linearCheck = true ∨ cell6037.check = true :=
  Or.inr (by decide +kernel)

def cell6038 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 12, 15], ![60, 84, 132, 300, 372], 13089970/10^8, 174051545/10^8⟩
theorem cell6038_ok : cell6038.linearCheck = true ∨ cell6038.check = true :=
  Or.inl (by decide +kernel)

def cell6039 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 13, 13], ![60, 84, 132, 324, 324], 13089970/10^8, 176637338/10^8⟩
theorem cell6039_ok : cell6039.linearCheck = true ∨ cell6039.check = true :=
  Or.inl (by decide +kernel)

def cell6040 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 13, 14], ![60, 84, 132, 324, 348], 13089970/10^8, 162197910/10^8⟩
theorem cell6040_ok : cell6040.linearCheck = true ∨ cell6040.check = true :=
  Or.inl (by decide +kernel)

def cell6041 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 13, 15], ![60, 84, 132, 324, 372], 13089970/10^8, 157555131/10^8⟩
theorem cell6041_ok : cell6041.linearCheck = true ∨ cell6041.check = true :=
  Or.inl (by decide +kernel)

def cell6042 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 14, 16], ![60, 84, 132, 348, 396], 13089970/10^8, 160672210/10^8⟩
theorem cell6042_ok : cell6042.linearCheck = true ∨ cell6042.check = true :=
  Or.inl (by decide +kernel)

def cell6043 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 14, 17], ![60, 84, 132, 348, 420], 13089970/10^8, 179374549/10^8⟩
theorem cell6043_ok : cell6043.linearCheck = true ∨ cell6043.check = true :=
  Or.inl (by decide +kernel)

def cell6044 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 15, 16], ![60, 84, 132, 372, 396], 13089970/10^8, 168306367/10^8⟩
theorem cell6044_ok : cell6044.linearCheck = true ∨ cell6044.check = true :=
  Or.inl (by decide +kernel)

def cell6045 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 15, 17], ![60, 84, 132, 372, 420], 13089970/10^8, 189386026/10^8⟩
theorem cell6045_ok : cell6045.linearCheck = true ∨ cell6045.check = true :=
  Or.inr (by decide +kernel)

def cell6046 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 16, 16], ![60, 84, 132, 396, 396], 13089970/10^8, 184963673/10^8⟩
theorem cell6046_ok : cell6046.linearCheck = true ∨ cell6046.check = true :=
  Or.inr (by decide +kernel)

def cell6047 : QuadraticCell :=
  ⟨24, ![2, 3, 5, 19, 19], ![60, 84, 132, 468, 468], 13089970/10^8, 334286612/10^8⟩
theorem cell6047_ok : cell6047.linearCheck = true ∨ cell6047.check = true :=
  Or.inl (by decide +kernel)

def cell6048 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 10], ![60, 84, 156, 156, 252], 13089970/10^8, 395941996/10^8⟩
theorem cell6048_ok : cell6048.linearCheck = true ∨ cell6048.check = true :=
  Or.inl (by decide +kernel)

def cell6049 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 11], ![60, 84, 156, 156, 276], 13089970/10^8, 369872633/10^8⟩
theorem cell6049_ok : cell6049.linearCheck = true ∨ cell6049.check = true :=
  Or.inl (by decide +kernel)

def cell6050 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 12], ![60, 84, 156, 156, 300], 13089970/10^8, 345155755/10^8⟩
theorem cell6050_ok : cell6050.linearCheck = true ∨ cell6050.check = true :=
  Or.inl (by decide +kernel)

def cell6051 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 13], ![60, 84, 156, 156, 324], 13089970/10^8, 323967065/10^8⟩
theorem cell6051_ok : cell6051.linearCheck = true ∨ cell6051.check = true :=
  Or.inl (by decide +kernel)

def cell6052 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 18], ![60, 84, 156, 156, 444], 13089970/10^8, 329988521/10^8⟩
theorem cell6052_ok : cell6052.linearCheck = true ∨ cell6052.check = true :=
  Or.inl (by decide +kernel)

def cell6053 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 19], ![60, 84, 156, 156, 468], 13089970/10^8, 352511405/10^8⟩
theorem cell6053_ok : cell6053.linearCheck = true ∨ cell6053.check = true :=
  Or.inl (by decide +kernel)

def cell6054 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 20], ![60, 84, 156, 156, 492], 13089970/10^8, 377864880/10^8⟩
theorem cell6054_ok : cell6054.linearCheck = true ∨ cell6054.check = true :=
  Or.inl (by decide +kernel)

def cell6055 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 6, 21], ![60, 84, 156, 156, 516], 13089970/10^8, 403959419/10^8⟩
theorem cell6055_ok : cell6055.linearCheck = true ∨ cell6055.check = true :=
  Or.inl (by decide +kernel)

def cell6056 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 10], ![60, 84, 156, 180, 252], 13089970/10^8, 382389614/10^8⟩
theorem cell6056_ok : cell6056.linearCheck = true ∨ cell6056.check = true :=
  Or.inl (by decide +kernel)

def cell6057 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 11], ![60, 84, 156, 180, 276], 13089970/10^8, 356284999/10^8⟩
theorem cell6057_ok : cell6057.linearCheck = true ∨ cell6057.check = true :=
  Or.inl (by decide +kernel)

def cell6058 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 12], ![60, 84, 156, 180, 300], 13089970/10^8, 331086836/10^8⟩
theorem cell6058_ok : cell6058.linearCheck = true ∨ cell6058.check = true :=
  Or.inl (by decide +kernel)

def cell6059 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 13], ![60, 84, 156, 180, 324], 13089970/10^8, 308934713/10^8⟩
theorem cell6059_ok : cell6059.linearCheck = true ∨ cell6059.check = true :=
  Or.inr (by decide +kernel)

def cell6060 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 18], ![60, 84, 156, 180, 444], 13089970/10^8, 308031694/10^8⟩
theorem cell6060_ok : cell6060.linearCheck = true ∨ cell6060.check = true :=
  Or.inr (by decide +kernel)

def cell6061 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 19], ![60, 84, 156, 180, 468], 13089970/10^8, 329988521/10^8⟩
theorem cell6061_ok : cell6061.linearCheck = true ∨ cell6061.check = true :=
  Or.inl (by decide +kernel)

def cell6062 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 20], ![60, 84, 156, 180, 492], 13089970/10^8, 355096432/10^8⟩
theorem cell6062_ok : cell6062.linearCheck = true ∨ cell6062.check = true :=
  Or.inl (by decide +kernel)

def cell6063 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 7, 21], ![60, 84, 156, 180, 516], 13089970/10^8, 381201334/10^8⟩
theorem cell6063_ok : cell6063.linearCheck = true ∨ cell6063.check = true :=
  Or.inl (by decide +kernel)

def cell6064 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 8, 10], ![60, 84, 156, 204, 252], 13089970/10^8, 364527942/10^8⟩
theorem cell6064_ok : cell6064.linearCheck = true ∨ cell6064.check = true :=
  Or.inl (by decide +kernel)

def cell6065 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 8, 11], ![60, 84, 156, 204, 276], 13089970/10^8, 338469449/10^8⟩
theorem cell6065_ok : cell6065.linearCheck = true ∨ cell6065.check = true :=
  Or.inl (by decide +kernel)

def cell6066 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 8, 12], ![60, 84, 156, 204, 300], 13089970/10^8, 312925780/10^8⟩
theorem cell6066_ok : cell6066.linearCheck = true ∨ cell6066.check = true :=
  Or.inl (by decide +kernel)

def cell6067 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 8, 19], ![60, 84, 156, 204, 468], 13089970/10^8, 305048093/10^8⟩
theorem cell6067_ok : cell6067.linearCheck = true ∨ cell6067.check = true :=
  Or.inr (by decide +kernel)

def cell6068 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 8, 20], ![60, 84, 156, 204, 492], 13089970/10^8, 329988521/10^8⟩
theorem cell6068_ok : cell6068.linearCheck = true ∨ cell6068.check = true :=
  Or.inl (by decide +kernel)

def cell6069 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 8, 21], ![60, 84, 156, 204, 516], 13089970/10^8, 356085495/10^8⟩
theorem cell6069_ok : cell6069.linearCheck = true ∨ cell6069.check = true :=
  Or.inl (by decide +kernel)

def cell6070 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 9, 10], ![60, 84, 156, 228, 252], 13089970/10^8, 343009704/10^8⟩
theorem cell6070_ok : cell6070.linearCheck = true ∨ cell6070.check = true :=
  Or.inl (by decide +kernel)

def cell6071 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 9, 11], ![60, 84, 156, 228, 276], 13089970/10^8, 317044110/10^8⟩
theorem cell6071_ok : cell6071.linearCheck = true ∨ cell6071.check = true :=
  Or.inl (by decide +kernel)

def cell6072 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 9, 20], ![60, 84, 156, 228, 492], 13089970/10^8, 303892967/10^8⟩
theorem cell6072_ok : cell6072.linearCheck = true ∨ cell6072.check = true :=
  Or.inr (by decide +kernel)

def cell6073 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 9, 21], ![60, 84, 156, 228, 516], 13089970/10^8, 329988521/10^8⟩
theorem cell6073_ok : cell6073.linearCheck = true ∨ cell6073.check = true :=
  Or.inl (by decide +kernel)

def cell6074 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 10, 10], ![60, 84, 156, 252, 252], 13089970/10^8, 318723204/10^8⟩
theorem cell6074_ok : cell6074.linearCheck = true ∨ cell6074.check = true :=
  Or.inl (by decide +kernel)

def cell6075 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 10, 21], ![60, 84, 156, 252, 516], 13089970/10^8, 304665797/10^8⟩
theorem cell6075_ok : cell6075.linearCheck = true ∨ cell6075.check = true :=
  Or.inr (by decide +kernel)

def cell6076 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 11, 15], ![60, 84, 156, 276, 372], 13089970/10^8, 185639142/10^8⟩
theorem cell6076_ok : cell6076.linearCheck = true ∨ cell6076.check = true :=
  Or.inr (by decide +kernel)

def cell6077 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 12, 13], ![60, 84, 156, 300, 324], 13089970/10^8, 191380259/10^8⟩
theorem cell6077_ok : cell6077.linearCheck = true ∨ cell6077.check = true :=
  Or.inr (by decide +kernel)

def cell6078 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 12, 14], ![60, 84, 156, 300, 348], 13089970/10^8, 172440737/10^8⟩
theorem cell6078_ok : cell6078.linearCheck = true ∨ cell6078.check = true :=
  Or.inl (by decide +kernel)

def cell6079 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 12, 15], ![60, 84, 156, 300, 372], 13089970/10^8, 161577034/10^8⟩
theorem cell6079_ok : cell6079.linearCheck = true ∨ cell6079.check = true :=
  Or.inl (by decide +kernel)

def cell6080 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 13, 13], ![60, 84, 156, 324, 324], 13089970/10^8, 168245154/10^8⟩
theorem cell6080_ok : cell6080.linearCheck = true ∨ cell6080.check = true :=
  Or.inl (by decide +kernel)

def cell6081 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 13, 14], ![60, 84, 156, 324, 348], 13089970/10^8, 150772547/10^8⟩
theorem cell6081_ok : cell6081.linearCheck = true ∨ cell6081.check = true :=
  Or.inl (by decide +kernel)

def cell6082 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 13, 15], ![60, 84, 156, 324, 372], 13089970/10^8, 142422102/10^8⟩
theorem cell6082_ok : cell6082.linearCheck = true ∨ cell6082.check = true :=
  Or.inl (by decide +kernel)

def cell6083 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 14, 18], ![60, 84, 156, 348, 444], 13089970/10^8, 179374549/10^8⟩
theorem cell6083_ok : cell6083.linearCheck = true ∨ cell6083.check = true :=
  Or.inl (by decide +kernel)

def cell6084 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 15, 18], ![60, 84, 156, 372, 444], 13089970/10^8, 189386026/10^8⟩
theorem cell6084_ok : cell6084.linearCheck = true ∨ cell6084.check = true :=
  Or.inr (by decide +kernel)

def cell6085 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 16, 16], ![60, 84, 156, 396, 396], 13089970/10^8, 160206184/10^8⟩
theorem cell6085_ok : cell6085.linearCheck = true ∨ cell6085.check = true :=
  Or.inl (by decide +kernel)

def cell6086 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 16, 17], ![60, 84, 156, 396, 420], 13089970/10^8, 182225287/10^8⟩
theorem cell6086_ok : cell6086.linearCheck = true ∨ cell6086.check = true :=
  Or.inr (by decide +kernel)

def cell6087 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 18, 21], ![60, 84, 156, 444, 516], 13089970/10^8, 329248022/10^8⟩
theorem cell6087_ok : cell6087.linearCheck = true ∨ cell6087.check = true :=
  Or.inl (by decide +kernel)

def cell6088 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 19, 20], ![60, 84, 156, 468, 492], 13089970/10^8, 333238730/10^8⟩
theorem cell6088_ok : cell6088.linearCheck = true ∨ cell6088.check = true :=
  Or.inl (by decide +kernel)

def cell6089 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 19, 21], ![60, 84, 156, 468, 516], 13089970/10^8, 355349146/10^8⟩
theorem cell6089_ok : cell6089.linearCheck = true ∨ cell6089.check = true :=
  Or.inl (by decide +kernel)

def cell6090 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 20, 20], ![60, 84, 156, 492, 492], 13089970/10^8, 358118840/10^8⟩
theorem cell6090_ok : cell6090.linearCheck = true ∨ cell6090.check = true :=
  Or.inl (by decide +kernel)

def cell6091 : QuadraticCell :=
  ⟨24, ![2, 3, 6, 20, 21], ![60, 84, 156, 492, 516], 13089970/10^8, 380513590/10^8⟩
theorem cell6091_ok : cell6091.linearCheck = true ∨ cell6091.check = true :=
  Or.inl (by decide +kernel)

def cell6092 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 7, 10], ![60, 84, 180, 180, 252], 13089970/10^8, 370184462/10^8⟩
theorem cell6092_ok : cell6092.linearCheck = true ∨ cell6092.check = true :=
  Or.inl (by decide +kernel)

def cell6093 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 7, 11], ![60, 84, 180, 180, 276], 13089970/10^8, 344144161/10^8⟩
theorem cell6093_ok : cell6093.linearCheck = true ∨ cell6093.check = true :=
  Or.inl (by decide +kernel)

def cell6094 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 7, 12], ![60, 84, 180, 180, 300], 13089970/10^8, 318539570/10^8⟩
theorem cell6094_ok : cell6094.linearCheck = true ∨ cell6094.check = true :=
  Or.inl (by decide +kernel)

def cell6095 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 7, 19], ![60, 84, 180, 180, 468], 13089970/10^8, 308031694/10^8⟩
theorem cell6095_ok : cell6095.linearCheck = true ∨ cell6095.check = true :=
  Or.inr (by decide +kernel)

def cell6096 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 7, 20], ![60, 84, 180, 180, 492], 13089970/10^8, 332818346/10^8⟩
theorem cell6096_ok : cell6096.linearCheck = true ∨ cell6096.check = true :=
  Or.inl (by decide +kernel)

def cell6097 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 7, 21], ![60, 84, 180, 180, 516], 13089970/10^8, 358899245/10^8⟩
theorem cell6097_ok : cell6097.linearCheck = true ∨ cell6097.check = true :=
  Or.inl (by decide +kernel)

def cell6098 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 8, 10], ![60, 84, 180, 204, 252], 13089970/10^8, 353570170/10^8⟩
theorem cell6098_ok : cell6098.linearCheck = true ∨ cell6098.check = true :=
  Or.inl (by decide +kernel)

def cell6099 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 8, 11], ![60, 84, 180, 204, 276], 13089970/10^8, 327680173/10^8⟩
theorem cell6099_ok : cell6099.linearCheck = true ∨ cell6099.check = true :=
  Or.inl (by decide +kernel)

def cell6100 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 8, 20], ![60, 84, 180, 204, 492], 13089970/10^8, 308031694/10^8⟩
theorem cell6100_ok : cell6100.linearCheck = true ∨ cell6100.check = true :=
  Or.inr (by decide +kernel)

def cell6101 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 8, 21], ![60, 84, 180, 204, 516], 13089970/10^8, 334077261/10^8⟩
theorem cell6101_ok : cell6101.linearCheck = true ∨ cell6101.check = true :=
  Or.inl (by decide +kernel)

def cell6102 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 9, 10], ![60, 84, 180, 228, 252], 13089970/10^8, 333117495/10^8⟩
theorem cell6102_ok : cell6102.linearCheck = true ∨ cell6102.check = true :=
  Or.inl (by decide +kernel)

def cell6103 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 9, 21], ![60, 84, 180, 228, 516], 13089970/10^8, 308031694/10^8⟩
theorem cell6103_ok : cell6103.linearCheck = true ∨ cell6103.check = true :=
  Or.inr (by decide +kernel)

def cell6104 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 11, 14], ![60, 84, 180, 276, 348], 13089970/10^8, 186259665/10^8⟩
theorem cell6104_ok : cell6104.linearCheck = true ∨ cell6104.check = true :=
  Or.inr (by decide +kernel)

def cell6105 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 11, 15], ![60, 84, 180, 276, 372], 13089970/10^8, 171518939/10^8⟩
theorem cell6105_ok : cell6105.linearCheck = true ∨ cell6105.check = true :=
  Or.inl (by decide +kernel)

def cell6106 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 12, 13], ![60, 84, 180, 300, 324], 13089970/10^8, 181577162/10^8⟩
theorem cell6106_ok : cell6106.linearCheck = true ∨ cell6106.check = true :=
  Or.inr (by decide +kernel)

def cell6107 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 12, 14], ![60, 84, 180, 300, 348], 13089970/10^8, 160396098/10^8⟩
theorem cell6107_ok : cell6107.linearCheck = true ∨ cell6107.check = true :=
  Or.inl (by decide +kernel)

def cell6108 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 12, 15], ![60, 84, 180, 300, 372], 13089970/10^8, 146344644/10^8⟩
theorem cell6108_ok : cell6108.linearCheck = true ∨ cell6108.check = true :=
  Or.inl (by decide +kernel)

def cell6109 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 13, 13], ![60, 84, 180, 324, 324], 13089970/10^8, 157004121/10^8⟩
theorem cell6109_ok : cell6109.linearCheck = true ∨ cell6109.check = true :=
  Or.inl (by decide +kernel)

def cell6110 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 13, 14], ![60, 84, 180, 324, 348], 13089970/10^8, 136833700/10^8⟩
theorem cell6110_ok : cell6110.linearCheck = true ∨ cell6110.check = true :=
  Or.inl (by decide +kernel)

def cell6111 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 13, 15], ![60, 84, 180, 324, 372], 13089970/10^8, 124874625/10^8⟩
theorem cell6111_ok : cell6111.linearCheck = true ∨ cell6111.check = true :=
  Or.inl (by decide +kernel)

def cell6112 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 14, 18], ![60, 84, 180, 348, 444], 13089970/10^8, 153855230/10^8⟩
theorem cell6112_ok : cell6112.linearCheck = true ∨ cell6112.check = true :=
  Or.inl (by decide +kernel)

def cell6113 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 14, 19], ![60, 84, 180, 348, 468], 13089970/10^8, 179374549/10^8⟩
theorem cell6113_ok : cell6113.linearCheck = true ∨ cell6113.check = true :=
  Or.inl (by decide +kernel)

def cell6114 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 15, 18], ![60, 84, 180, 372, 444], 13089970/10^8, 163345605/10^8⟩
theorem cell6114_ok : cell6114.linearCheck = true ∨ cell6114.check = true :=
  Or.inl (by decide +kernel)

def cell6115 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 15, 19], ![60, 84, 180, 372, 468], 13089970/10^8, 189386026/10^8⟩
theorem cell6115_ok : cell6115.linearCheck = true ∨ cell6115.check = true :=
  Or.inr (by decide +kernel)

def cell6116 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 16, 16], ![60, 84, 180, 396, 396], 13089970/10^8, 134215747/10^8⟩
theorem cell6116_ok : cell6116.linearCheck = true ∨ cell6116.check = true :=
  Or.inl (by decide +kernel)

def cell6117 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 16, 17], ![60, 84, 180, 396, 420], 13089970/10^8, 156120263/10^8⟩
theorem cell6117_ok : cell6117.linearCheck = true ∨ cell6117.check = true :=
  Or.inl (by decide +kernel)

def cell6118 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 16, 18], ![60, 84, 180, 396, 444], 13089970/10^8, 181436147/10^8⟩
theorem cell6118_ok : cell6118.linearCheck = true ∨ cell6118.check = true :=
  Or.inr (by decide +kernel)

def cell6119 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 17, 17], ![60, 84, 180, 420, 420], 13089970/10^8, 179154049/10^8⟩
theorem cell6119_ok : cell6119.linearCheck = true ∨ cell6119.check = true :=
  Or.inl (by decide +kernel)

def cell6120 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 19, 21], ![60, 84, 180, 468, 516], 13089970/10^8, 329248022/10^8⟩
theorem cell6120_ok : cell6120.linearCheck = true ∨ cell6120.check = true :=
  Or.inl (by decide +kernel)

def cell6121 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 20, 20], ![60, 84, 180, 492, 492], 13089970/10^8, 332030401/10^8⟩
theorem cell6121_ok : cell6121.linearCheck = true ∨ cell6121.check = true :=
  Or.inl (by decide +kernel)

def cell6122 : QuadraticCell :=
  ⟨24, ![2, 3, 7, 20, 21], ![60, 84, 180, 492, 516], 13089970/10^8, 354408397/10^8⟩
theorem cell6122_ok : cell6122.linearCheck = true ∨ cell6122.check = true :=
  Or.inl (by decide +kernel)

def cell6123 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 8, 21], ![60, 84, 204, 204, 516], 13089970/10^8, 309466527/10^8⟩
theorem cell6123_ok : cell6123.linearCheck = true ∨ cell6123.check = true :=
  Or.inr (by decide +kernel)

def cell6124 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 9, 16], ![60, 84, 204, 228, 396], 13089970/10^8, 197908967/10^8⟩
theorem cell6124_ok : cell6124.linearCheck = true ∨ cell6124.check = true :=
  Or.inr (by decide +kernel)

def cell6125 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 12, 13], ![60, 84, 204, 300, 324], 13089970/10^8, 168667441/10^8⟩
theorem cell6125_ok : cell6125.linearCheck = true ∨ cell6125.check = true :=
  Or.inl (by decide +kernel)

def cell6126 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 13, 13], ![60, 84, 204, 324, 324], 13089970/10^8, 143113577/10^8⟩
theorem cell6126_ok : cell6126.linearCheck = true ∨ cell6126.check = true :=
  Or.inl (by decide +kernel)

def cell6127 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 14, 18], ![60, 84, 204, 348, 444], 13089970/10^8, 127766432/10^8⟩
theorem cell6127_ok : cell6127.linearCheck = true ∨ cell6127.check = true :=
  Or.inl (by decide +kernel)

def cell6128 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 14, 19], ![60, 84, 204, 348, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell6128_ok : cell6128.linearCheck = true ∨ cell6128.check = true :=
  Or.inl (by decide +kernel)

def cell6129 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 15, 18], ![60, 84, 204, 372, 444], 13089970/10^8, 137774650/10^8⟩
theorem cell6129_ok : cell6129.linearCheck = true ∨ cell6129.check = true :=
  Or.inl (by decide +kernel)

def cell6130 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 15, 19], ![60, 84, 204, 372, 468], 13089970/10^8, 163861556/10^8⟩
theorem cell6130_ok : cell6130.linearCheck = true ∨ cell6130.check = true :=
  Or.inl (by decide +kernel)

def cell6131 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 16, 18], ![60, 84, 204, 396, 444], 13089970/10^8, 156645011/10^8⟩
theorem cell6131_ok : cell6131.linearCheck = true ∨ cell6131.check = true :=
  Or.inl (by decide +kernel)

def cell6132 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 16, 19], ![60, 84, 204, 396, 468], 13089970/10^8, 182675061/10^8⟩
theorem cell6132_ok : cell6132.linearCheck = true ∨ cell6132.check = true :=
  Or.inr (by decide +kernel)

def cell6133 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 17, 18], ![60, 84, 204, 420, 444], 13089970/10^8, 180590858/10^8⟩
theorem cell6133_ok : cell6133.linearCheck = true ∨ cell6133.check = true :=
  Or.inr (by decide +kernel)

def cell6134 : QuadraticCell :=
  ⟨24, ![2, 3, 8, 20, 21], ![60, 84, 204, 492, 516], 13089970/10^8, 329248022/10^8⟩
theorem cell6134_ok : cell6134.linearCheck = true ∨ cell6134.check = true :=
  Or.inl (by decide +kernel)

def cell6135 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 9, 16], ![60, 84, 228, 228, 396], 13089970/10^8, 175009891/10^8⟩
theorem cell6135_ok : cell6135.linearCheck = true ∨ cell6135.check = true :=
  Or.inl (by decide +kernel)

def cell6136 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 9, 17], ![60, 84, 228, 228, 420], 13089970/10^8, 176637338/10^8⟩
theorem cell6136_ok : cell6136.linearCheck = true ∨ cell6136.check = true :=
  Or.inl (by decide +kernel)

def cell6137 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 9, 18], ![60, 84, 228, 228, 444], 13089970/10^8, 188303037/10^8⟩
theorem cell6137_ok : cell6137.linearCheck = true ∨ cell6137.check = true :=
  Or.inr (by decide +kernel)

def cell6138 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 11, 20], ![60, 84, 228, 276, 492], 13089970/10^8, 182222488/10^8⟩
theorem cell6138_ok : cell6138.linearCheck = true ∨ cell6138.check = true :=
  Or.inr (by decide +kernel)

def cell6139 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 12, 12], ![60, 84, 228, 300, 300], 13089970/10^8, 178937291/10^8⟩
theorem cell6139_ok : cell6139.linearCheck = true ∨ cell6139.check = true :=
  Or.inl (by decide +kernel)

def cell6140 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 12, 13], ![60, 84, 228, 300, 324], 13089970/10^8, 152872040/10^8⟩
theorem cell6140_ok : cell6140.linearCheck = true ∨ cell6140.check = true :=
  Or.inl (by decide +kernel)

def cell6141 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 13, 13], ![60, 84, 228, 324, 324], 13089970/10^8, 126823239/10^8⟩
theorem cell6141_ok : cell6141.linearCheck = true ∨ cell6141.check = true :=
  Or.inl (by decide +kernel)

def cell6142 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 14, 18], ![60, 84, 228, 348, 444], 13089970/10^8, 103123297/10^8⟩
theorem cell6142_ok : cell6142.linearCheck = true ∨ cell6142.check = true :=
  Or.inl (by decide +kernel)

def cell6143 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 14, 19], ![60, 84, 228, 348, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell6143_ok : cell6143.linearCheck = true ∨ cell6143.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell5760, cell5761, cell5762, cell5763, cell5764, cell5765, cell5766, cell5767, cell5768, cell5769, cell5770, cell5771]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5760_ok
  · exact cell5761_ok
  · exact cell5762_ok
  · exact cell5763_ok
  · exact cell5764_ok
  · exact cell5765_ok
  · exact cell5766_ok
  · exact cell5767_ok
  · exact cell5768_ok
  · exact cell5769_ok
  · exact cell5770_ok
  · exact cell5771_ok

def part1 : List QuadraticCell := [cell5772, cell5773, cell5774, cell5775, cell5776, cell5777, cell5778, cell5779, cell5780, cell5781, cell5782, cell5783]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5772_ok
  · exact cell5773_ok
  · exact cell5774_ok
  · exact cell5775_ok
  · exact cell5776_ok
  · exact cell5777_ok
  · exact cell5778_ok
  · exact cell5779_ok
  · exact cell5780_ok
  · exact cell5781_ok
  · exact cell5782_ok
  · exact cell5783_ok

def part2 : List QuadraticCell := [cell5784, cell5785, cell5786, cell5787, cell5788, cell5789, cell5790, cell5791, cell5792, cell5793, cell5794, cell5795]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5784_ok
  · exact cell5785_ok
  · exact cell5786_ok
  · exact cell5787_ok
  · exact cell5788_ok
  · exact cell5789_ok
  · exact cell5790_ok
  · exact cell5791_ok
  · exact cell5792_ok
  · exact cell5793_ok
  · exact cell5794_ok
  · exact cell5795_ok

def part3 : List QuadraticCell := [cell5796, cell5797, cell5798, cell5799, cell5800, cell5801, cell5802, cell5803, cell5804, cell5805, cell5806, cell5807]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5796_ok
  · exact cell5797_ok
  · exact cell5798_ok
  · exact cell5799_ok
  · exact cell5800_ok
  · exact cell5801_ok
  · exact cell5802_ok
  · exact cell5803_ok
  · exact cell5804_ok
  · exact cell5805_ok
  · exact cell5806_ok
  · exact cell5807_ok

def part4 : List QuadraticCell := [cell5808, cell5809, cell5810, cell5811, cell5812, cell5813, cell5814, cell5815, cell5816, cell5817, cell5818, cell5819]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5808_ok
  · exact cell5809_ok
  · exact cell5810_ok
  · exact cell5811_ok
  · exact cell5812_ok
  · exact cell5813_ok
  · exact cell5814_ok
  · exact cell5815_ok
  · exact cell5816_ok
  · exact cell5817_ok
  · exact cell5818_ok
  · exact cell5819_ok

def part5 : List QuadraticCell := [cell5820, cell5821, cell5822, cell5823, cell5824, cell5825, cell5826, cell5827, cell5828, cell5829, cell5830, cell5831]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5820_ok
  · exact cell5821_ok
  · exact cell5822_ok
  · exact cell5823_ok
  · exact cell5824_ok
  · exact cell5825_ok
  · exact cell5826_ok
  · exact cell5827_ok
  · exact cell5828_ok
  · exact cell5829_ok
  · exact cell5830_ok
  · exact cell5831_ok

def part6 : List QuadraticCell := [cell5832, cell5833, cell5834, cell5835, cell5836, cell5837, cell5838, cell5839, cell5840, cell5841, cell5842, cell5843]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5832_ok
  · exact cell5833_ok
  · exact cell5834_ok
  · exact cell5835_ok
  · exact cell5836_ok
  · exact cell5837_ok
  · exact cell5838_ok
  · exact cell5839_ok
  · exact cell5840_ok
  · exact cell5841_ok
  · exact cell5842_ok
  · exact cell5843_ok

def part7 : List QuadraticCell := [cell5844, cell5845, cell5846, cell5847, cell5848, cell5849, cell5850, cell5851, cell5852, cell5853, cell5854, cell5855]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5844_ok
  · exact cell5845_ok
  · exact cell5846_ok
  · exact cell5847_ok
  · exact cell5848_ok
  · exact cell5849_ok
  · exact cell5850_ok
  · exact cell5851_ok
  · exact cell5852_ok
  · exact cell5853_ok
  · exact cell5854_ok
  · exact cell5855_ok

def part8 : List QuadraticCell := [cell5856, cell5857, cell5858, cell5859, cell5860, cell5861, cell5862, cell5863, cell5864, cell5865, cell5866, cell5867]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5856_ok
  · exact cell5857_ok
  · exact cell5858_ok
  · exact cell5859_ok
  · exact cell5860_ok
  · exact cell5861_ok
  · exact cell5862_ok
  · exact cell5863_ok
  · exact cell5864_ok
  · exact cell5865_ok
  · exact cell5866_ok
  · exact cell5867_ok

def part9 : List QuadraticCell := [cell5868, cell5869, cell5870, cell5871, cell5872, cell5873, cell5874, cell5875, cell5876, cell5877, cell5878, cell5879]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5868_ok
  · exact cell5869_ok
  · exact cell5870_ok
  · exact cell5871_ok
  · exact cell5872_ok
  · exact cell5873_ok
  · exact cell5874_ok
  · exact cell5875_ok
  · exact cell5876_ok
  · exact cell5877_ok
  · exact cell5878_ok
  · exact cell5879_ok

def part10 : List QuadraticCell := [cell5880, cell5881, cell5882, cell5883, cell5884, cell5885, cell5886, cell5887, cell5888, cell5889, cell5890, cell5891]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5880_ok
  · exact cell5881_ok
  · exact cell5882_ok
  · exact cell5883_ok
  · exact cell5884_ok
  · exact cell5885_ok
  · exact cell5886_ok
  · exact cell5887_ok
  · exact cell5888_ok
  · exact cell5889_ok
  · exact cell5890_ok
  · exact cell5891_ok

def part11 : List QuadraticCell := [cell5892, cell5893, cell5894, cell5895, cell5896, cell5897, cell5898, cell5899, cell5900, cell5901, cell5902, cell5903]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5892_ok
  · exact cell5893_ok
  · exact cell5894_ok
  · exact cell5895_ok
  · exact cell5896_ok
  · exact cell5897_ok
  · exact cell5898_ok
  · exact cell5899_ok
  · exact cell5900_ok
  · exact cell5901_ok
  · exact cell5902_ok
  · exact cell5903_ok

def part12 : List QuadraticCell := [cell5904, cell5905, cell5906, cell5907, cell5908, cell5909, cell5910, cell5911, cell5912, cell5913, cell5914, cell5915]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5904_ok
  · exact cell5905_ok
  · exact cell5906_ok
  · exact cell5907_ok
  · exact cell5908_ok
  · exact cell5909_ok
  · exact cell5910_ok
  · exact cell5911_ok
  · exact cell5912_ok
  · exact cell5913_ok
  · exact cell5914_ok
  · exact cell5915_ok

def part13 : List QuadraticCell := [cell5916, cell5917, cell5918, cell5919, cell5920, cell5921, cell5922, cell5923, cell5924, cell5925, cell5926, cell5927]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5916_ok
  · exact cell5917_ok
  · exact cell5918_ok
  · exact cell5919_ok
  · exact cell5920_ok
  · exact cell5921_ok
  · exact cell5922_ok
  · exact cell5923_ok
  · exact cell5924_ok
  · exact cell5925_ok
  · exact cell5926_ok
  · exact cell5927_ok

def part14 : List QuadraticCell := [cell5928, cell5929, cell5930, cell5931, cell5932, cell5933, cell5934, cell5935, cell5936, cell5937, cell5938, cell5939]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5928_ok
  · exact cell5929_ok
  · exact cell5930_ok
  · exact cell5931_ok
  · exact cell5932_ok
  · exact cell5933_ok
  · exact cell5934_ok
  · exact cell5935_ok
  · exact cell5936_ok
  · exact cell5937_ok
  · exact cell5938_ok
  · exact cell5939_ok

def part15 : List QuadraticCell := [cell5940, cell5941, cell5942, cell5943, cell5944, cell5945, cell5946, cell5947, cell5948, cell5949, cell5950, cell5951]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5940_ok
  · exact cell5941_ok
  · exact cell5942_ok
  · exact cell5943_ok
  · exact cell5944_ok
  · exact cell5945_ok
  · exact cell5946_ok
  · exact cell5947_ok
  · exact cell5948_ok
  · exact cell5949_ok
  · exact cell5950_ok
  · exact cell5951_ok

def part16 : List QuadraticCell := [cell5952, cell5953, cell5954, cell5955, cell5956, cell5957, cell5958, cell5959, cell5960, cell5961, cell5962, cell5963]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5952_ok
  · exact cell5953_ok
  · exact cell5954_ok
  · exact cell5955_ok
  · exact cell5956_ok
  · exact cell5957_ok
  · exact cell5958_ok
  · exact cell5959_ok
  · exact cell5960_ok
  · exact cell5961_ok
  · exact cell5962_ok
  · exact cell5963_ok

def part17 : List QuadraticCell := [cell5964, cell5965, cell5966, cell5967, cell5968, cell5969, cell5970, cell5971, cell5972, cell5973, cell5974, cell5975]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5964_ok
  · exact cell5965_ok
  · exact cell5966_ok
  · exact cell5967_ok
  · exact cell5968_ok
  · exact cell5969_ok
  · exact cell5970_ok
  · exact cell5971_ok
  · exact cell5972_ok
  · exact cell5973_ok
  · exact cell5974_ok
  · exact cell5975_ok

def part18 : List QuadraticCell := [cell5976, cell5977, cell5978, cell5979, cell5980, cell5981, cell5982, cell5983, cell5984, cell5985, cell5986, cell5987]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5976_ok
  · exact cell5977_ok
  · exact cell5978_ok
  · exact cell5979_ok
  · exact cell5980_ok
  · exact cell5981_ok
  · exact cell5982_ok
  · exact cell5983_ok
  · exact cell5984_ok
  · exact cell5985_ok
  · exact cell5986_ok
  · exact cell5987_ok

def part19 : List QuadraticCell := [cell5988, cell5989, cell5990, cell5991, cell5992, cell5993, cell5994, cell5995, cell5996, cell5997, cell5998, cell5999]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5988_ok
  · exact cell5989_ok
  · exact cell5990_ok
  · exact cell5991_ok
  · exact cell5992_ok
  · exact cell5993_ok
  · exact cell5994_ok
  · exact cell5995_ok
  · exact cell5996_ok
  · exact cell5997_ok
  · exact cell5998_ok
  · exact cell5999_ok

def part20 : List QuadraticCell := [cell6000, cell6001, cell6002, cell6003, cell6004, cell6005, cell6006, cell6007, cell6008, cell6009, cell6010, cell6011]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6000_ok
  · exact cell6001_ok
  · exact cell6002_ok
  · exact cell6003_ok
  · exact cell6004_ok
  · exact cell6005_ok
  · exact cell6006_ok
  · exact cell6007_ok
  · exact cell6008_ok
  · exact cell6009_ok
  · exact cell6010_ok
  · exact cell6011_ok

def part21 : List QuadraticCell := [cell6012, cell6013, cell6014, cell6015, cell6016, cell6017, cell6018, cell6019, cell6020, cell6021, cell6022, cell6023]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6012_ok
  · exact cell6013_ok
  · exact cell6014_ok
  · exact cell6015_ok
  · exact cell6016_ok
  · exact cell6017_ok
  · exact cell6018_ok
  · exact cell6019_ok
  · exact cell6020_ok
  · exact cell6021_ok
  · exact cell6022_ok
  · exact cell6023_ok

def part22 : List QuadraticCell := [cell6024, cell6025, cell6026, cell6027, cell6028, cell6029, cell6030, cell6031, cell6032, cell6033, cell6034, cell6035]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6024_ok
  · exact cell6025_ok
  · exact cell6026_ok
  · exact cell6027_ok
  · exact cell6028_ok
  · exact cell6029_ok
  · exact cell6030_ok
  · exact cell6031_ok
  · exact cell6032_ok
  · exact cell6033_ok
  · exact cell6034_ok
  · exact cell6035_ok

def part23 : List QuadraticCell := [cell6036, cell6037, cell6038, cell6039, cell6040, cell6041, cell6042, cell6043, cell6044, cell6045, cell6046, cell6047]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6036_ok
  · exact cell6037_ok
  · exact cell6038_ok
  · exact cell6039_ok
  · exact cell6040_ok
  · exact cell6041_ok
  · exact cell6042_ok
  · exact cell6043_ok
  · exact cell6044_ok
  · exact cell6045_ok
  · exact cell6046_ok
  · exact cell6047_ok

def part24 : List QuadraticCell := [cell6048, cell6049, cell6050, cell6051, cell6052, cell6053, cell6054, cell6055, cell6056, cell6057, cell6058, cell6059]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6048_ok
  · exact cell6049_ok
  · exact cell6050_ok
  · exact cell6051_ok
  · exact cell6052_ok
  · exact cell6053_ok
  · exact cell6054_ok
  · exact cell6055_ok
  · exact cell6056_ok
  · exact cell6057_ok
  · exact cell6058_ok
  · exact cell6059_ok

def part25 : List QuadraticCell := [cell6060, cell6061, cell6062, cell6063, cell6064, cell6065, cell6066, cell6067, cell6068, cell6069, cell6070, cell6071]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6060_ok
  · exact cell6061_ok
  · exact cell6062_ok
  · exact cell6063_ok
  · exact cell6064_ok
  · exact cell6065_ok
  · exact cell6066_ok
  · exact cell6067_ok
  · exact cell6068_ok
  · exact cell6069_ok
  · exact cell6070_ok
  · exact cell6071_ok

def part26 : List QuadraticCell := [cell6072, cell6073, cell6074, cell6075, cell6076, cell6077, cell6078, cell6079, cell6080, cell6081, cell6082, cell6083]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6072_ok
  · exact cell6073_ok
  · exact cell6074_ok
  · exact cell6075_ok
  · exact cell6076_ok
  · exact cell6077_ok
  · exact cell6078_ok
  · exact cell6079_ok
  · exact cell6080_ok
  · exact cell6081_ok
  · exact cell6082_ok
  · exact cell6083_ok

def part27 : List QuadraticCell := [cell6084, cell6085, cell6086, cell6087, cell6088, cell6089, cell6090, cell6091, cell6092, cell6093, cell6094, cell6095]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6084_ok
  · exact cell6085_ok
  · exact cell6086_ok
  · exact cell6087_ok
  · exact cell6088_ok
  · exact cell6089_ok
  · exact cell6090_ok
  · exact cell6091_ok
  · exact cell6092_ok
  · exact cell6093_ok
  · exact cell6094_ok
  · exact cell6095_ok

def part28 : List QuadraticCell := [cell6096, cell6097, cell6098, cell6099, cell6100, cell6101, cell6102, cell6103, cell6104, cell6105, cell6106, cell6107]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6096_ok
  · exact cell6097_ok
  · exact cell6098_ok
  · exact cell6099_ok
  · exact cell6100_ok
  · exact cell6101_ok
  · exact cell6102_ok
  · exact cell6103_ok
  · exact cell6104_ok
  · exact cell6105_ok
  · exact cell6106_ok
  · exact cell6107_ok

def part29 : List QuadraticCell := [cell6108, cell6109, cell6110, cell6111, cell6112, cell6113, cell6114, cell6115, cell6116, cell6117, cell6118, cell6119]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6108_ok
  · exact cell6109_ok
  · exact cell6110_ok
  · exact cell6111_ok
  · exact cell6112_ok
  · exact cell6113_ok
  · exact cell6114_ok
  · exact cell6115_ok
  · exact cell6116_ok
  · exact cell6117_ok
  · exact cell6118_ok
  · exact cell6119_ok

def part30 : List QuadraticCell := [cell6120, cell6121, cell6122, cell6123, cell6124, cell6125, cell6126, cell6127, cell6128, cell6129, cell6130, cell6131]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6120_ok
  · exact cell6121_ok
  · exact cell6122_ok
  · exact cell6123_ok
  · exact cell6124_ok
  · exact cell6125_ok
  · exact cell6126_ok
  · exact cell6127_ok
  · exact cell6128_ok
  · exact cell6129_ok
  · exact cell6130_ok
  · exact cell6131_ok

def part31 : List QuadraticCell := [cell6132, cell6133, cell6134, cell6135, cell6136, cell6137, cell6138, cell6139, cell6140, cell6141, cell6142, cell6143]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6132_ok
  · exact cell6133_ok
  · exact cell6134_ok
  · exact cell6135_ok
  · exact cell6136_ok
  · exact cell6137_ok
  · exact cell6138_ok
  · exact cell6139_ok
  · exact cell6140_ok
  · exact cell6141_ok
  · exact cell6142_ok
  · exact cell6143_ok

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
end Profiles24_5760_6144
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_5760_6144.all_physical
