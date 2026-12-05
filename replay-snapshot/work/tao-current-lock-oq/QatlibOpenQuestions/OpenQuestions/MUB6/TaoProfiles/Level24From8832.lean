module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_8832_9216

def cell8832 : QuadraticCell :=
  ⟨24, ![4, 7, 9, 14, 14], ![108, 180, 228, 348, 348], 13089970/10^8, 185463765/10^8⟩
theorem cell8832_ok : cell8832.linearCheck = true ∨ cell8832.check = true :=
  Or.inr (by decide +kernel)

def cell8833 : QuadraticCell :=
  ⟨24, ![4, 7, 9, 14, 15], ![108, 180, 228, 348, 372], 13089970/10^8, 159402492/10^8⟩
theorem cell8833_ok : cell8833.linearCheck = true ∨ cell8833.check = true :=
  Or.inl (by decide +kernel)

def cell8834 : QuadraticCell :=
  ⟨24, ![4, 7, 9, 15, 15], ![108, 180, 228, 372, 372], 13089970/10^8, 133358418/10^8⟩
theorem cell8834_ok : cell8834.linearCheck = true ∨ cell8834.check = true :=
  Or.inl (by decide +kernel)

def cell8835 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 10, 17], ![108, 180, 252, 252, 420], 13089970/10^8, 189390906/10^8⟩
theorem cell8835_ok : cell8835.linearCheck = true ∨ cell8835.check = true :=
  Or.inr (by decide +kernel)

def cell8836 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 10, 18], ![108, 180, 252, 252, 444], 13089970/10^8, 177320965/10^8⟩
theorem cell8836_ok : cell8836.linearCheck = true ∨ cell8836.check = true :=
  Or.inl (by decide +kernel)

def cell8837 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 10, 19], ![108, 180, 252, 252, 468], 13089970/10^8, 175209838/10^8⟩
theorem cell8837_ok : cell8837.linearCheck = true ∨ cell8837.check = true :=
  Or.inl (by decide +kernel)

def cell8838 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 11, 16], ![108, 180, 252, 276, 396], 13089970/10^8, 193650447/10^8⟩
theorem cell8838_ok : cell8838.linearCheck = true ∨ cell8838.check = true :=
  Or.inr (by decide +kernel)

def cell8839 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 11, 17], ![108, 180, 252, 276, 420], 13089970/10^8, 172319440/10^8⟩
theorem cell8839_ok : cell8839.linearCheck = true ∨ cell8839.check = true :=
  Or.inl (by decide +kernel)

def cell8840 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 11, 18], ![108, 180, 252, 276, 444], 13089970/10^8, 157844979/10^8⟩
theorem cell8840_ok : cell8840.linearCheck = true ∨ cell8840.check = true :=
  Or.inl (by decide +kernel)

def cell8841 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 11, 19], ![108, 180, 252, 276, 468], 13089970/10^8, 153262247/10^8⟩
theorem cell8841_ok : cell8841.linearCheck = true ∨ cell8841.check = true :=
  Or.inl (by decide +kernel)

def cell8842 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 12, 16], ![108, 180, 252, 300, 396], 13089970/10^8, 175153841/10^8⟩
theorem cell8842_ok : cell8842.linearCheck = true ∨ cell8842.check = true :=
  Or.inl (by decide +kernel)

def cell8843 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 12, 17], ![108, 180, 252, 300, 420], 13089970/10^8, 152397913/10^8⟩
theorem cell8843_ok : cell8843.linearCheck = true ∨ cell8843.check = true :=
  Or.inl (by decide +kernel)

def cell8844 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 13, 15], ![108, 180, 252, 324, 372], 13089970/10^8, 179811662/10^8⟩
theorem cell8844_ok : cell8844.linearCheck = true ∨ cell8844.check = true :=
  Or.inr (by decide +kernel)

def cell8845 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 13, 16], ![108, 180, 252, 324, 396], 13089970/10^8, 153868194/10^8⟩
theorem cell8845_ok : cell8845.linearCheck = true ∨ cell8845.check = true :=
  Or.inl (by decide +kernel)

def cell8846 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 13, 17], ![108, 180, 252, 324, 420], 13089970/10^8, 130012155/10^8⟩
theorem cell8846_ok : cell8846.linearCheck = true ∨ cell8846.check = true :=
  Or.inl (by decide +kernel)

def cell8847 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 14, 14], ![108, 180, 252, 348, 348], 13089970/10^8, 181875696/10^8⟩
theorem cell8847_ok : cell8847.linearCheck = true ∨ cell8847.check = true :=
  Or.inr (by decide +kernel)

def cell8848 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 14, 15], ![108, 180, 252, 348, 372], 13089970/10^8, 156345378/10^8⟩
theorem cell8848_ok : cell8848.linearCheck = true ∨ cell8848.check = true :=
  Or.inl (by decide +kernel)

def cell8849 : QuadraticCell :=
  ⟨24, ![4, 7, 10, 15, 15], ![108, 180, 252, 372, 372], 13089970/10^8, 131041796/10^8⟩
theorem cell8849_ok : cell8849.linearCheck = true ∨ cell8849.check = true :=
  Or.inl (by decide +kernel)

def cell8850 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 11, 16], ![108, 180, 276, 276, 396], 13089970/10^8, 180799715/10^8⟩
theorem cell8850_ok : cell8850.linearCheck = true ∨ cell8850.check = true :=
  Or.inr (by decide +kernel)

def cell8851 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 11, 17], ![108, 180, 276, 276, 420], 13089970/10^8, 157740390/10^8⟩
theorem cell8851_ok : cell8851.linearCheck = true ∨ cell8851.check = true :=
  Or.inl (by decide +kernel)

def cell8852 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 11, 18], ![108, 180, 276, 276, 444], 13089970/10^8, 140535820/10^8⟩
theorem cell8852_ok : cell8852.linearCheck = true ∨ cell8852.check = true :=
  Or.inl (by decide +kernel)

def cell8853 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 11, 19], ![108, 180, 276, 276, 468], 13089970/10^8, 132827378/10^8⟩
theorem cell8853_ok : cell8853.linearCheck = true ∨ cell8853.check = true :=
  Or.inl (by decide +kernel)

def cell8854 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 12, 16], ![108, 180, 276, 300, 396], 13089970/10^8, 164873995/10^8⟩
theorem cell8854_ok : cell8854.linearCheck = true ∨ cell8854.check = true :=
  Or.inl (by decide +kernel)

def cell8855 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 12, 17], ![108, 180, 276, 300, 420], 13089970/10^8, 140462415/10^8⟩
theorem cell8855_ok : cell8855.linearCheck = true ∨ cell8855.check = true :=
  Or.inl (by decide +kernel)

def cell8856 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 13, 15], ![108, 180, 276, 324, 372], 13089970/10^8, 172233569/10^8⟩
theorem cell8856_ok : cell8856.linearCheck = true ∨ cell8856.check = true :=
  Or.inl (by decide +kernel)

def cell8857 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 13, 16], ![108, 180, 276, 324, 396], 13089970/10^8, 146151810/10^8⟩
theorem cell8857_ok : cell8857.linearCheck = true ∨ cell8857.check = true :=
  Or.inl (by decide +kernel)

def cell8858 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 13, 17], ![108, 180, 276, 324, 420], 13089970/10^8, 120781169/10^8⟩
theorem cell8858_ok : cell8858.linearCheck = true ∨ cell8858.check = true :=
  Or.inl (by decide +kernel)

def cell8859 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 14, 14], ![108, 180, 276, 348, 348], 13089970/10^8, 175194798/10^8⟩
theorem cell8859_ok : cell8859.linearCheck = true ∨ cell8859.check = true :=
  Or.inl (by decide +kernel)

def cell8860 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 14, 15], ![108, 180, 276, 348, 372], 13089970/10^8, 150797244/10^8⟩
theorem cell8860_ok : cell8860.linearCheck = true ∨ cell8860.check = true :=
  Or.inl (by decide +kernel)

def cell8861 : QuadraticCell :=
  ⟨24, ![4, 7, 11, 15, 15], ![108, 180, 276, 372, 372], 13089970/10^8, 127080161/10^8⟩
theorem cell8861_ok : cell8861.linearCheck = true ∨ cell8861.check = true :=
  Or.inl (by decide +kernel)

def cell8862 : QuadraticCell :=
  ⟨24, ![4, 7, 12, 14, 14], ![108, 180, 300, 348, 348], 13089970/10^8, 165537681/10^8⟩
theorem cell8862_ok : cell8862.linearCheck = true ∨ cell8862.check = true :=
  Or.inl (by decide +kernel)

def cell8863 : QuadraticCell :=
  ⟨24, ![4, 7, 12, 14, 15], ![108, 180, 300, 348, 372], 13089970/10^8, 142874346/10^8⟩
theorem cell8863_ok : cell8863.linearCheck = true ∨ cell8863.check = true :=
  Or.inl (by decide +kernel)

def cell8864 : QuadraticCell :=
  ⟨24, ![4, 7, 12, 15, 15], ![108, 180, 300, 372, 372], 13089970/10^8, 121599344/10^8⟩
theorem cell8864_ok : cell8864.linearCheck = true ∨ cell8864.check = true :=
  Or.inl (by decide +kernel)

def cell8865 : QuadraticCell :=
  ⟨24, ![4, 7, 13, 14, 14], ![108, 180, 324, 348, 348], 13089970/10^8, 153073613/10^8⟩
theorem cell8865_ok : cell8865.linearCheck = true ∨ cell8865.check = true :=
  Or.inl (by decide +kernel)

def cell8866 : QuadraticCell :=
  ⟨24, ![4, 7, 13, 14, 15], ![108, 180, 324, 348, 372], 13089970/10^8, 132748822/10^8⟩
theorem cell8866_ok : cell8866.linearCheck = true ∨ cell8866.check = true :=
  Or.inl (by decide +kernel)

def cell8867 : QuadraticCell :=
  ⟨24, ![4, 7, 13, 15, 15], ![108, 180, 324, 372, 372], 13089970/10^8, 114786477/10^8⟩
theorem cell8867_ok : cell8867.linearCheck = true ∨ cell8867.check = true :=
  Or.inl (by decide +kernel)

def cell8868 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 12, 18], ![108, 204, 204, 300, 444], 13089970/10^8, 155316819/10^8⟩
theorem cell8868_ok : cell8868.linearCheck = true ∨ cell8868.check = true :=
  Or.inl (by decide +kernel)

def cell8869 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 12, 19], ![108, 204, 204, 300, 468], 13089970/10^8, 152224944/10^8⟩
theorem cell8869_ok : cell8869.linearCheck = true ∨ cell8869.check = true :=
  Or.inl (by decide +kernel)

def cell8870 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 13, 15], ![108, 204, 204, 324, 372], 13089970/10^8, 191076551/10^8⟩
theorem cell8870_ok : cell8870.linearCheck = true ∨ cell8870.check = true :=
  Or.inr (by decide +kernel)

def cell8871 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 13, 18], ![108, 204, 204, 324, 444], 13089970/10^8, 129852330/10^8⟩
theorem cell8871_ok : cell8871.linearCheck = true ∨ cell8871.check = true :=
  Or.inl (by decide +kernel)

def cell8872 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 13, 19], ![108, 204, 204, 324, 468], 13089970/10^8, 126137810/10^8⟩
theorem cell8872_ok : cell8872.linearCheck = true ∨ cell8872.check = true :=
  Or.inl (by decide +kernel)

def cell8873 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 14, 14], ![108, 204, 204, 348, 348], 13089970/10^8, 192166755/10^8⟩
theorem cell8873_ok : cell8873.linearCheck = true ∨ cell8873.check = true :=
  Or.inr (by decide +kernel)

def cell8874 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 14, 15], ![108, 204, 204, 348, 372], 13089970/10^8, 166095293/10^8⟩
theorem cell8874_ok : cell8874.linearCheck = true ∨ cell8874.check = true :=
  Or.inl (by decide +kernel)

def cell8875 : QuadraticCell :=
  ⟨24, ![4, 8, 8, 15, 15], ![108, 204, 204, 372, 372], 13089970/10^8, 140036416/10^8⟩
theorem cell8875_ok : cell8875.linearCheck = true ∨ cell8875.check = true :=
  Or.inl (by decide +kernel)

def cell8876 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 12, 18], ![108, 204, 228, 300, 444], 13089970/10^8, 149153885/10^8⟩
theorem cell8876_ok : cell8876.linearCheck = true ∨ cell8876.check = true :=
  Or.inl (by decide +kernel)

def cell8877 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 12, 19], ![108, 204, 228, 300, 468], 13089970/10^8, 141829605/10^8⟩
theorem cell8877_ok : cell8877.linearCheck = true ∨ cell8877.check = true :=
  Or.inl (by decide +kernel)

def cell8878 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 13, 15], ![108, 204, 228, 324, 372], 13089970/10^8, 193166528/10^8⟩
theorem cell8878_ok : cell8878.linearCheck = true ∨ cell8878.check = true :=
  Or.inr (by decide +kernel)

def cell8879 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 13, 18], ![108, 204, 228, 324, 444], 13089970/10^8, 125166603/10^8⟩
theorem cell8879_ok : cell8879.linearCheck = true ∨ cell8879.check = true :=
  Or.inl (by decide +kernel)

def cell8880 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 13, 19], ![108, 204, 228, 324, 468], 13089970/10^8, 116341884/10^8⟩
theorem cell8880_ok : cell8880.linearCheck = true ∨ cell8880.check = true :=
  Or.inl (by decide +kernel)

def cell8881 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 14, 15], ![108, 204, 228, 348, 372], 13089970/10^8, 169538985/10^8⟩
theorem cell8881_ok : cell8881.linearCheck = true ∨ cell8881.check = true :=
  Or.inl (by decide +kernel)

def cell8882 : QuadraticCell :=
  ⟨24, ![4, 8, 9, 15, 15], ![108, 204, 228, 372, 372], 13089970/10^8, 144104195/10^8⟩
theorem cell8882_ok : cell8882.linearCheck = true ∨ cell8882.check = true :=
  Or.inl (by decide +kernel)

def cell8883 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 12, 16], ![108, 204, 252, 300, 396], 13089970/10^8, 184822347/10^8⟩
theorem cell8883_ok : cell8883.linearCheck = true ∨ cell8883.check = true :=
  Or.inr (by decide +kernel)

def cell8884 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 12, 17], ![108, 204, 252, 300, 420], 13089970/10^8, 160442489/10^8⟩
theorem cell8884_ok : cell8884.linearCheck = true ∨ cell8884.check = true :=
  Or.inl (by decide +kernel)

def cell8885 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 13, 15], ![108, 204, 252, 324, 372], 13089970/10^8, 191955492/10^8⟩
theorem cell8885_ok : cell8885.linearCheck = true ∨ cell8885.check = true :=
  Or.inr (by decide +kernel)

def cell8886 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 13, 16], ![108, 204, 252, 324, 396], 13089970/10^8, 165857212/10^8⟩
theorem cell8886_ok : cell8886.linearCheck = true ∨ cell8886.check = true :=
  Or.inl (by decide +kernel)

def cell8887 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 13, 17], ![108, 204, 252, 324, 420], 13089970/10^8, 140615045/10^8⟩
theorem cell8887_ok : cell8887.linearCheck = true ∨ cell8887.check = true :=
  Or.inl (by decide +kernel)

def cell8888 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 14, 15], ![108, 204, 252, 348, 372], 13089970/10^8, 170172131/10^8⟩
theorem cell8888_ok : cell8888.linearCheck = true ∨ cell8888.check = true :=
  Or.inl (by decide +kernel)

def cell8889 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 14, 16], ![108, 204, 252, 348, 396], 13089970/10^8, 144224208/10^8⟩
theorem cell8889_ok : cell8889.linearCheck = true ∨ cell8889.check = true :=
  Or.inl (by decide +kernel)

def cell8890 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 14, 17], ![108, 204, 252, 348, 420], 13089970/10^8, 118441384/10^8⟩
theorem cell8890_ok : cell8890.linearCheck = true ∨ cell8890.check = true :=
  Or.inl (by decide +kernel)

def cell8891 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 15, 15], ![108, 204, 252, 372, 372], 13089970/10^8, 146061177/10^8⟩
theorem cell8891_ok : cell8891.linearCheck = true ∨ cell8891.check = true :=
  Or.inl (by decide +kernel)

def cell8892 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 15, 16], ![108, 204, 252, 372, 396], 13089970/10^8, 120384635/10^8⟩
theorem cell8892_ok : cell8892.linearCheck = true ∨ cell8892.check = true :=
  Or.inl (by decide +kernel)

def cell8893 : QuadraticCell :=
  ⟨24, ![4, 8, 10, 15, 17], ![108, 204, 252, 372, 420], 13089970/10^8, 94342799/10^8⟩
theorem cell8893_ok : cell8893.linearCheck = true ∨ cell8893.check = true :=
  Or.inl (by decide +kernel)

def cell8894 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 12, 16], ![108, 204, 276, 300, 396], 13089970/10^8, 177841585/10^8⟩
theorem cell8894_ok : cell8894.linearCheck = true ∨ cell8894.check = true :=
  Or.inl (by decide +kernel)

def cell8895 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 12, 17], ![108, 204, 276, 300, 420], 13089970/10^8, 152348685/10^8⟩
theorem cell8895_ok : cell8895.linearCheck = true ∨ cell8895.check = true :=
  Or.inl (by decide +kernel)

def cell8896 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 13, 15], ![108, 204, 276, 324, 372], 13089970/10^8, 187464243/10^8⟩
theorem cell8896_ok : cell8896.linearCheck = true ∨ cell8896.check = true :=
  Or.inr (by decide +kernel)

def cell8897 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 13, 16], ![108, 204, 276, 324, 396], 13089970/10^8, 161732211/10^8⟩
theorem cell8897_ok : cell8897.linearCheck = true ∨ cell8897.check = true :=
  Or.inl (by decide +kernel)

def cell8898 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 13, 17], ![108, 204, 276, 324, 420], 13089970/10^8, 135725032/10^8⟩
theorem cell8898_ok : cell8898.linearCheck = true ∨ cell8898.check = true :=
  Or.inl (by decide +kernel)

def cell8899 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 14, 14], ![108, 204, 276, 348, 348], 13089970/10^8, 191113629/10^8⟩
theorem cell8899_ok : cell8899.linearCheck = true ∨ cell8899.check = true :=
  Or.inr (by decide +kernel)

def cell8900 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 14, 15], ![108, 204, 276, 348, 372], 13089970/10^8, 167982883/10^8⟩
theorem cell8900_ok : cell8900.linearCheck = true ∨ cell8900.check = true :=
  Or.inl (by decide +kernel)

def cell8901 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 14, 16], ![108, 204, 276, 348, 396], 13089970/10^8, 142874346/10^8⟩
theorem cell8901_ok : cell8901.linearCheck = true ∨ cell8901.check = true :=
  Or.inl (by decide +kernel)

def cell8902 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 14, 17], ![108, 204, 276, 348, 420], 13089970/10^8, 116793913/10^8⟩
theorem cell8902_ok : cell8902.linearCheck = true ∨ cell8902.check = true :=
  Or.inl (by decide +kernel)

def cell8903 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 15, 15], ![108, 204, 276, 372, 372], 13089970/10^8, 145859678/10^8⟩
theorem cell8903_ok : cell8903.linearCheck = true ∨ cell8903.check = true :=
  Or.inl (by decide +kernel)

def cell8904 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 15, 16], ![108, 204, 276, 372, 396], 13089970/10^8, 121599344/10^8⟩
theorem cell8904_ok : cell8904.linearCheck = true ∨ cell8904.check = true :=
  Or.inl (by decide +kernel)

def cell8905 : QuadraticCell :=
  ⟨24, ![4, 8, 11, 15, 17], ![108, 204, 276, 372, 420], 13089970/10^8, 95887975/10^8⟩
theorem cell8905_ok : cell8905.linearCheck = true ∨ cell8905.check = true :=
  Or.inl (by decide +kernel)

def cell8906 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 12, 16], ![108, 204, 300, 300, 396], 13089970/10^8, 167830203/10^8⟩
theorem cell8906_ok : cell8906.linearCheck = true ∨ cell8906.check = true :=
  Or.inl (by decide +kernel)

def cell8907 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 12, 17], ![108, 204, 300, 300, 420], 13089970/10^8, 141782339/10^8⟩
theorem cell8907_ok : cell8907.linearCheck = true ∨ cell8907.check = true :=
  Or.inl (by decide +kernel)

def cell8908 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 13, 16], ![108, 204, 300, 324, 396], 13089970/10^8, 154961870/10^8⟩
theorem cell8908_ok : cell8908.linearCheck = true ∨ cell8908.check = true :=
  Or.inl (by decide +kernel)

def cell8909 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 13, 17], ![108, 204, 300, 324, 420], 13089970/10^8, 128957043/10^8⟩
theorem cell8909_ok : cell8909.linearCheck = true ∨ cell8909.check = true :=
  Or.inl (by decide +kernel)

def cell8910 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 14, 16], ![108, 204, 300, 348, 396], 13089970/10^8, 139460803/10^8⟩
theorem cell8910_ok : cell8910.linearCheck = true ∨ cell8910.check = true :=
  Or.inl (by decide +kernel)

def cell8911 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 14, 17], ![108, 204, 300, 348, 420], 13089970/10^8, 114148222/10^8⟩
theorem cell8911_ok : cell8911.linearCheck = true ∨ cell8911.check = true :=
  Or.inl (by decide +kernel)

def cell8912 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 15, 16], ![108, 204, 300, 372, 396], 13089970/10^8, 121599344/10^8⟩
theorem cell8912_ok : cell8912.linearCheck = true ∨ cell8912.check = true :=
  Or.inl (by decide +kernel)

def cell8913 : QuadraticCell :=
  ⟨24, ![4, 8, 12, 15, 17], ![108, 204, 300, 372, 420], 13089970/10^8, 97710110/10^8⟩
theorem cell8913_ok : cell8913.linearCheck = true ∨ cell8913.check = true :=
  Or.inl (by decide +kernel)

def cell8914 : QuadraticCell :=
  ⟨24, ![4, 8, 13, 13, 16], ![108, 204, 324, 324, 396], 13089970/10^8, 145678934/10^8⟩
theorem cell8914_ok : cell8914.linearCheck = true ∨ cell8914.check = true :=
  Or.inl (by decide +kernel)

def cell8915 : QuadraticCell :=
  ⟨24, ![4, 8, 13, 13, 17], ![108, 204, 324, 324, 420], 13089970/10^8, 120501342/10^8⟩
theorem cell8915_ok : cell8915.linearCheck = true ∨ cell8915.check = true :=
  Or.inl (by decide +kernel)

def cell8916 : QuadraticCell :=
  ⟨24, ![4, 8, 13, 14, 16], ![108, 204, 324, 348, 396], 13089970/10^8, 134070920/10^8⟩
theorem cell8916_ok : cell8916.linearCheck = true ∨ cell8916.check = true :=
  Or.inl (by decide +kernel)

def cell8917 : QuadraticCell :=
  ⟨24, ![4, 8, 13, 14, 17], ![108, 204, 324, 348, 420], 13089970/10^8, 110620957/10^8⟩
theorem cell8917_ok : cell8917.linearCheck = true ∨ cell8917.check = true :=
  Or.inl (by decide +kernel)

def cell8918 : QuadraticCell :=
  ⟨24, ![4, 8, 13, 15, 16], ![108, 204, 324, 372, 396], 13089970/10^8, 120384635/10^8⟩
theorem cell8918_ok : cell8918.linearCheck = true ∨ cell8918.check = true :=
  Or.inl (by decide +kernel)

def cell8919 : QuadraticCell :=
  ⟨24, ![4, 8, 13, 15, 17], ![108, 204, 324, 372, 420], 13089970/10^8, 99673512/10^8⟩
theorem cell8919_ok : cell8919.linearCheck = true ∨ cell8919.check = true :=
  Or.inl (by decide +kernel)

def cell8920 : QuadraticCell :=
  ⟨24, ![4, 9, 9, 12, 18], ![108, 228, 228, 300, 444], 13089970/10^8, 147422575/10^8⟩
theorem cell8920_ok : cell8920.linearCheck = true ∨ cell8920.check = true :=
  Or.inl (by decide +kernel)

def cell8921 : QuadraticCell :=
  ⟨24, ![4, 9, 9, 12, 19], ![108, 228, 228, 300, 468], 13089970/10^8, 135726958/10^8⟩
theorem cell8921_ok : cell8921.linearCheck = true ∨ cell8921.check = true :=
  Or.inl (by decide +kernel)

def cell8922 : QuadraticCell :=
  ⟨24, ![4, 9, 9, 13, 18], ![108, 228, 228, 324, 444], 13089970/10^8, 125835989/10^8⟩
theorem cell8922_ok : cell8922.linearCheck = true ∨ cell8922.check = true :=
  Or.inl (by decide +kernel)

def cell8923 : QuadraticCell :=
  ⟨24, ![4, 9, 9, 13, 19], ![108, 228, 228, 324, 468], 13089970/10^8, 111906602/10^8⟩
theorem cell8923_ok : cell8923.linearCheck = true ∨ cell8923.check = true :=
  Or.inl (by decide +kernel)

def cell8924 : QuadraticCell :=
  ⟨24, ![4, 9, 9, 14, 15], ![108, 228, 228, 348, 372], 13089970/10^8, 176811355/10^8⟩
theorem cell8924_ok : cell8924.linearCheck = true ∨ cell8924.check = true :=
  Or.inl (by decide +kernel)

def cell8925 : QuadraticCell :=
  ⟨24, ![4, 9, 9, 15, 15], ![108, 228, 228, 372, 372], 13089970/10^8, 152593600/10^8⟩
theorem cell8925_ok : cell8925.linearCheck = true ∨ cell8925.check = true :=
  Or.inl (by decide +kernel)

def cell8926 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 12, 16], ![108, 228, 252, 300, 396], 13089970/10^8, 191331141/10^8⟩
theorem cell8926_ok : cell8926.linearCheck = true ∨ cell8926.check = true :=
  Or.inr (by decide +kernel)

def cell8927 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 12, 17], ![108, 228, 252, 300, 420], 13089970/10^8, 165857212/10^8⟩
theorem cell8927_ok : cell8927.linearCheck = true ∨ cell8927.check = true :=
  Or.inl (by decide +kernel)

def cell8928 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 13, 16], ![108, 228, 252, 324, 396], 13089970/10^8, 175038293/10^8⟩
theorem cell8928_ok : cell8928.linearCheck = true ∨ cell8928.check = true :=
  Or.inl (by decide +kernel)

def cell8929 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 13, 17], ![108, 228, 252, 324, 420], 13089970/10^8, 149066752/10^8⟩
theorem cell8929_ok : cell8929.linearCheck = true ∨ cell8929.check = true :=
  Or.inl (by decide +kernel)

def cell8930 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 14, 15], ![108, 228, 252, 348, 372], 13089970/10^8, 181090770/10^8⟩
theorem cell8930_ok : cell8930.linearCheck = true ∨ cell8930.check = true :=
  Or.inr (by decide +kernel)

def cell8931 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 14, 16], ![108, 228, 252, 348, 396], 13089970/10^8, 155830591/10^8⟩
theorem cell8931_ok : cell8931.linearCheck = true ∨ cell8931.check = true :=
  Or.inl (by decide +kernel)

def cell8932 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 14, 17], ![108, 228, 252, 348, 420], 13089970/10^8, 129728289/10^8⟩
theorem cell8932_ok : cell8932.linearCheck = true ∨ cell8932.check = true :=
  Or.inl (by decide +kernel)

def cell8933 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 15, 15], ![108, 228, 252, 372, 372], 13089970/10^8, 158647976/10^8⟩
theorem cell8933_ok : cell8933.linearCheck = true ∨ cell8933.check = true :=
  Or.inl (by decide +kernel)

def cell8934 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 15, 16], ![108, 228, 252, 372, 396], 13089970/10^8, 134070920/10^8⟩
theorem cell8934_ok : cell8934.linearCheck = true ∨ cell8934.check = true :=
  Or.inl (by decide +kernel)

def cell8935 : QuadraticCell :=
  ⟨24, ![4, 9, 10, 15, 17], ![108, 228, 252, 372, 420], 13089970/10^8, 108174079/10^8⟩
theorem cell8935_ok : cell8935.linearCheck = true ∨ cell8935.check = true :=
  Or.inl (by decide +kernel)

def cell8936 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 12, 16], ![108, 228, 276, 300, 396], 13089970/10^8, 187766608/10^8⟩
theorem cell8936_ok : cell8936.linearCheck = true ∨ cell8936.check = true :=
  Or.inr (by decide +kernel)

def cell8937 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 12, 17], ![108, 228, 276, 300, 420], 13089970/10^8, 161732211/10^8⟩
theorem cell8937_ok : cell8937.linearCheck = true ∨ cell8937.check = true :=
  Or.inl (by decide +kernel)

def cell8938 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 13, 16], ![108, 228, 276, 324, 396], 13089970/10^8, 174549310/10^8⟩
theorem cell8938_ok : cell8938.linearCheck = true ∨ cell8938.check = true :=
  Or.inl (by decide +kernel)

def cell8939 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 13, 17], ![108, 228, 276, 324, 420], 13089970/10^8, 148492270/10^8⟩
theorem cell8939_ok : cell8939.linearCheck = true ∨ cell8939.check = true :=
  Or.inl (by decide +kernel)

def cell8940 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 14, 15], ![108, 228, 276, 348, 372], 13089970/10^8, 182301744/10^8⟩
theorem cell8940_ok : cell8940.linearCheck = true ∨ cell8940.check = true :=
  Or.inr (by decide +kernel)

def cell8941 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 14, 16], ![108, 228, 276, 348, 396], 13089970/10^8, 158354014/10^8⟩
theorem cell8941_ok : cell8941.linearCheck = true ∨ cell8941.check = true :=
  Or.inl (by decide +kernel)

def cell8942 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 14, 17], ![108, 228, 276, 348, 420], 13089970/10^8, 132748822/10^8⟩
theorem cell8942_ok : cell8942.linearCheck = true ∨ cell8942.check = true :=
  Or.inl (by decide +kernel)

def cell8943 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 15, 15], ![108, 228, 276, 372, 372], 13089970/10^8, 162144142/10^8⟩
theorem cell8943_ok : cell8943.linearCheck = true ∨ cell8943.check = true :=
  Or.inl (by decide +kernel)

def cell8944 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 15, 16], ![108, 228, 276, 372, 396], 13089970/10^8, 139460803/10^8⟩
theorem cell8944_ok : cell8944.linearCheck = true ∨ cell8944.check = true :=
  Or.inl (by decide +kernel)

def cell8945 : QuadraticCell :=
  ⟨24, ![4, 9, 11, 15, 17], ![108, 228, 276, 372, 420], 13089970/10^8, 114786477/10^8⟩
theorem cell8945_ok : cell8945.linearCheck = true ∨ cell8945.check = true :=
  Or.inl (by decide +kernel)

def cell8946 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 12, 16], ![108, 228, 300, 300, 396], 13089970/10^8, 180995608/10^8⟩
theorem cell8946_ok : cell8946.linearCheck = true ∨ cell8946.check = true :=
  Or.inr (by decide +kernel)

def cell8947 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 12, 17], ![108, 228, 300, 300, 420], 13089970/10^8, 154961870/10^8⟩
theorem cell8947_ok : cell8947.linearCheck = true ∨ cell8947.check = true :=
  Or.inl (by decide +kernel)

def cell8948 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 13, 16], ![108, 228, 300, 324, 396], 13089970/10^8, 171134735/10^8⟩
theorem cell8948_ok : cell8948.linearCheck = true ∨ cell8948.check = true :=
  Or.inl (by decide +kernel)

def cell8949 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 13, 17], ![108, 228, 300, 324, 420], 13089970/10^8, 145678934/10^8⟩
theorem cell8949_ok : cell8949.linearCheck = true ∨ cell8949.check = true :=
  Or.inl (by decide +kernel)

def cell8950 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 14, 16], ![108, 228, 300, 348, 396], 13089970/10^8, 158354014/10^8⟩
theorem cell8950_ok : cell8950.linearCheck = true ∨ cell8950.check = true :=
  Or.inl (by decide +kernel)

def cell8951 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 14, 17], ![108, 228, 300, 348, 420], 13089970/10^8, 134070920/10^8⟩
theorem cell8951_ok : cell8951.linearCheck = true ∨ cell8951.check = true :=
  Or.inl (by decide +kernel)

def cell8952 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 15, 16], ![108, 228, 300, 372, 396], 13089970/10^8, 142874346/10^8⟩
theorem cell8952_ok : cell8952.linearCheck = true ∨ cell8952.check = true :=
  Or.inl (by decide +kernel)

def cell8953 : QuadraticCell :=
  ⟨24, ![4, 9, 12, 15, 17], ![108, 228, 300, 372, 420], 13089970/10^8, 120384635/10^8⟩
theorem cell8953_ok : cell8953.linearCheck = true ∨ cell8953.check = true :=
  Or.inl (by decide +kernel)

def cell8954 : QuadraticCell :=
  ⟨24, ![4, 9, 13, 13, 16], ![108, 228, 324, 324, 396], 13089970/10^8, 164856762/10^8⟩
theorem cell8954_ok : cell8954.linearCheck = true ∨ cell8954.check = true :=
  Or.inl (by decide +kernel)

def cell8955 : QuadraticCell :=
  ⟨24, ![4, 9, 13, 13, 17], ![108, 228, 324, 324, 420], 13089970/10^8, 140692892/10^8⟩
theorem cell8955_ok : cell8955.linearCheck = true ∨ cell8955.check = true :=
  Or.inl (by decide +kernel)

def cell8956 : QuadraticCell :=
  ⟨24, ![4, 9, 13, 14, 16], ![108, 228, 324, 348, 396], 13089970/10^8, 155830591/10^8⟩
theorem cell8956_ok : cell8956.linearCheck = true ∨ cell8956.check = true :=
  Or.inl (by decide +kernel)

def cell8957 : QuadraticCell :=
  ⟨24, ![4, 9, 13, 14, 17], ![108, 228, 324, 348, 420], 13089970/10^8, 133655057/10^8⟩
theorem cell8957_ok : cell8957.linearCheck = true ∨ cell8957.check = true :=
  Or.inl (by decide +kernel)

def cell8958 : QuadraticCell :=
  ⟨24, ![4, 9, 13, 15, 16], ![108, 228, 324, 372, 396], 13089970/10^8, 144224208/10^8⟩
theorem cell8958_ok : cell8958.linearCheck = true ∨ cell8958.check = true :=
  Or.inl (by decide +kernel)

def cell8959 : QuadraticCell :=
  ⟨24, ![4, 9, 13, 15, 17], ![108, 228, 324, 372, 420], 13089970/10^8, 124745690/10^8⟩
theorem cell8959_ok : cell8959.linearCheck = true ∨ cell8959.check = true :=
  Or.inl (by decide +kernel)

def cell8960 : QuadraticCell :=
  ⟨24, ![4, 10, 10, 14, 15], ![108, 252, 252, 348, 372], 13089970/10^8, 188913858/10^8⟩
theorem cell8960_ok : cell8960.linearCheck = true ∨ cell8960.check = true :=
  Or.inr (by decide +kernel)

def cell8961 : QuadraticCell :=
  ⟨24, ![4, 10, 10, 14, 16], ![108, 252, 252, 348, 396], 13089970/10^8, 164856762/10^8⟩
theorem cell8961_ok : cell8961.linearCheck = true ∨ cell8961.check = true :=
  Or.inl (by decide +kernel)

def cell8962 : QuadraticCell :=
  ⟨24, ![4, 10, 10, 14, 17], ![108, 252, 252, 348, 420], 13089970/10^8, 139180623/10^8⟩
theorem cell8962_ok : cell8962.linearCheck = true ∨ cell8962.check = true :=
  Or.inl (by decide +kernel)

def cell8963 : QuadraticCell :=
  ⟨24, ![4, 10, 10, 15, 15], ![108, 252, 252, 372, 372], 13089970/10^8, 168572005/10^8⟩
theorem cell8963_ok : cell8963.linearCheck = true ∨ cell8963.check = true :=
  Or.inl (by decide +kernel)

def cell8964 : QuadraticCell :=
  ⟨24, ![4, 10, 10, 15, 16], ![108, 252, 252, 372, 396], 13089970/10^8, 145678934/10^8⟩
theorem cell8964_ok : cell8964.linearCheck = true ∨ cell8964.check = true :=
  Or.inl (by decide +kernel)

def cell8965 : QuadraticCell :=
  ⟨24, ![4, 10, 10, 15, 17], ![108, 252, 252, 372, 420], 13089970/10^8, 120814776/10^8⟩
theorem cell8965_ok : cell8965.linearCheck = true ∨ cell8965.check = true :=
  Or.inl (by decide +kernel)

def cell8966 : QuadraticCell :=
  ⟨24, ![4, 10, 11, 14, 15], ![108, 252, 276, 348, 372], 13089970/10^8, 193507182/10^8⟩
theorem cell8966_ok : cell8966.linearCheck = true ∨ cell8966.check = true :=
  Or.inr (by decide +kernel)

def cell8967 : QuadraticCell :=
  ⟨24, ![4, 10, 11, 14, 16], ![108, 252, 276, 348, 396], 13089970/10^8, 171134735/10^8⟩
theorem cell8967_ok : cell8967.linearCheck = true ∨ cell8967.check = true :=
  Or.inl (by decide +kernel)

def cell8968 : QuadraticCell :=
  ⟨24, ![4, 10, 11, 14, 17], ![108, 252, 276, 348, 420], 13089970/10^8, 146562586/10^8⟩
theorem cell8968_ok : cell8968.linearCheck = true ∨ cell8968.check = true :=
  Or.inl (by decide +kernel)

def cell8969 : QuadraticCell :=
  ⟨24, ![4, 10, 11, 15, 15], ![108, 252, 276, 372, 372], 13089970/10^8, 175654741/10^8⟩
theorem cell8969_ok : cell8969.linearCheck = true ∨ cell8969.check = true :=
  Or.inl (by decide +kernel)

def cell8970 : QuadraticCell :=
  ⟨24, ![4, 10, 11, 15, 16], ![108, 252, 276, 372, 396], 13089970/10^8, 154961870/10^8⟩
theorem cell8970_ok : cell8970.linearCheck = true ∨ cell8970.check = true :=
  Or.inl (by decide +kernel)

def cell8971 : QuadraticCell :=
  ⟨24, ![4, 10, 11, 15, 17], ![108, 252, 276, 372, 420], 13089970/10^8, 131859922/10^8⟩
theorem cell8971_ok : cell8971.linearCheck = true ∨ cell8971.check = true :=
  Or.inl (by decide +kernel)

def cell8972 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 14, 16], ![108, 252, 300, 348, 396], 13089970/10^8, 174549310/10^8⟩
theorem cell8972_ok : cell8972.linearCheck = true ∨ cell8972.check = true :=
  Or.inl (by decide +kernel)

def cell8973 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 14, 17], ![108, 252, 300, 348, 420], 13089970/10^8, 151702727/10^8⟩
theorem cell8973_ok : cell8973.linearCheck = true ∨ cell8973.check = true :=
  Or.inl (by decide +kernel)

def cell8974 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 15, 16], ![108, 252, 300, 372, 396], 13089970/10^8, 161732211/10^8⟩
theorem cell8974_ok : cell8974.linearCheck = true ∨ cell8974.check = true :=
  Or.inl (by decide +kernel)

def cell8975 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 15, 17], ![108, 252, 300, 372, 420], 13089970/10^8, 141010383/10^8⟩
theorem cell8975_ok : cell8975.linearCheck = true ∨ cell8975.check = true :=
  Or.inl (by decide +kernel)

def cell8976 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 16, 16], ![108, 252, 300, 396, 396], 13089970/10^8, 146151810/10^8⟩
theorem cell8976_ok : cell8976.linearCheck = true ∨ cell8976.check = true :=
  Or.inl (by decide +kernel)

def cell8977 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 16, 17], ![108, 252, 300, 396, 420], 13089970/10^8, 128076135/10^8⟩
theorem cell8977_ok : cell8977.linearCheck = true ∨ cell8977.check = true :=
  Or.inl (by decide +kernel)

def cell8978 : QuadraticCell :=
  ⟨24, ![4, 10, 12, 17, 17], ![108, 252, 300, 420, 420], 13089970/10^8, 113179539/10^8⟩
theorem cell8978_ok : cell8978.linearCheck = true ∨ cell8978.check = true :=
  Or.inl (by decide +kernel)

def cell8979 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 14, 16], ![108, 252, 324, 348, 396], 13089970/10^8, 175038293/10^8⟩
theorem cell8979_ok : cell8979.linearCheck = true ∨ cell8979.check = true :=
  Or.inl (by decide +kernel)

def cell8980 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 14, 17], ![108, 252, 324, 348, 420], 13089970/10^8, 154486709/10^8⟩
theorem cell8980_ok : cell8980.linearCheck = true ∨ cell8980.check = true :=
  Or.inl (by decide +kernel)

def cell8981 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 15, 16], ![108, 252, 324, 372, 396], 13089970/10^8, 165857212/10^8⟩
theorem cell8981_ok : cell8981.linearCheck = true ∨ cell8981.check = true :=
  Or.inl (by decide +kernel)

def cell8982 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 15, 17], ![108, 252, 324, 372, 420], 13089970/10^8, 148042960/10^8⟩
theorem cell8982_ok : cell8982.linearCheck = true ∨ cell8982.check = true :=
  Or.inl (by decide +kernel)

def cell8983 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 16, 16], ![108, 252, 324, 396, 396], 13089970/10^8, 153868194/10^8⟩
theorem cell8983_ok : cell8983.linearCheck = true ∨ cell8983.check = true :=
  Or.inl (by decide +kernel)

def cell8984 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 16, 17], ![108, 252, 324, 396, 420], 13089970/10^8, 139284061/10^8⟩
theorem cell8984_ok : cell8984.linearCheck = true ∨ cell8984.check = true :=
  Or.inl (by decide +kernel)

def cell8985 : QuadraticCell :=
  ⟨24, ![4, 10, 13, 17, 17], ![108, 252, 324, 420, 420], 13089970/10^8, 128404224/10^8⟩
theorem cell8985_ok : cell8985.linearCheck = true ∨ cell8985.check = true :=
  Or.inl (by decide +kernel)

def cell8986 : QuadraticCell :=
  ⟨24, ![4, 10, 14, 14, 18], ![108, 252, 348, 348, 444], 13089970/10^8, 134502581/10^8⟩
theorem cell8986_ok : cell8986.linearCheck = true ∨ cell8986.check = true :=
  Or.inl (by decide +kernel)

def cell8987 : QuadraticCell :=
  ⟨24, ![4, 10, 14, 15, 18], ![108, 252, 348, 372, 444], 13089970/10^8, 135726958/10^8⟩
theorem cell8987_ok : cell8987.linearCheck = true ∨ cell8987.check = true :=
  Or.inl (by decide +kernel)

def cell8988 : QuadraticCell :=
  ⟨24, ![4, 10, 15, 15, 18], ![108, 252, 372, 372, 444], 13089970/10^8, 141829605/10^8⟩
theorem cell8988_ok : cell8988.linearCheck = true ∨ cell8988.check = true :=
  Or.inl (by decide +kernel)

def cell8989 : QuadraticCell :=
  ⟨24, ![4, 11, 11, 14, 16], ![108, 276, 276, 348, 396], 13089970/10^8, 180995608/10^8⟩
theorem cell8989_ok : cell8989.linearCheck = true ∨ cell8989.check = true :=
  Or.inr (by decide +kernel)

def cell8990 : QuadraticCell :=
  ⟨24, ![4, 11, 11, 14, 17], ![108, 276, 276, 348, 420], 13089970/10^8, 157964883/10^8⟩
theorem cell8990_ok : cell8990.linearCheck = true ∨ cell8990.check = true :=
  Or.inl (by decide +kernel)

def cell8991 : QuadraticCell :=
  ⟨24, ![4, 11, 11, 15, 15], ![108, 276, 276, 372, 372], 13089970/10^8, 186160206/10^8⟩
theorem cell8991_ok : cell8991.linearCheck = true ∨ cell8991.check = true :=
  Or.inr (by decide +kernel)

def cell8992 : QuadraticCell :=
  ⟨24, ![4, 11, 11, 15, 16], ![108, 276, 276, 372, 396], 13089970/10^8, 167830203/10^8⟩
theorem cell8992_ok : cell8992.linearCheck = true ∨ cell8992.check = true :=
  Or.inl (by decide +kernel)

def cell8993 : QuadraticCell :=
  ⟨24, ![4, 11, 11, 15, 17], ![108, 276, 276, 372, 420], 13089970/10^8, 146767964/10^8⟩
theorem cell8993_ok : cell8993.linearCheck = true ∨ cell8993.check = true :=
  Or.inl (by decide +kernel)

def cell8994 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 14, 16], ![108, 276, 300, 348, 396], 13089970/10^8, 187766608/10^8⟩
theorem cell8994_ok : cell8994.linearCheck = true ∨ cell8994.check = true :=
  Or.inr (by decide +kernel)

def cell8995 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 14, 17], ![108, 276, 300, 348, 420], 13089970/10^8, 166740981/10^8⟩
theorem cell8995_ok : cell8995.linearCheck = true ∨ cell8995.check = true :=
  Or.inl (by decide +kernel)

def cell8996 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 15, 16], ![108, 276, 300, 372, 396], 13089970/10^8, 177841585/10^8⟩
theorem cell8996_ok : cell8996.linearCheck = true ∨ cell8996.check = true :=
  Or.inl (by decide +kernel)

def cell8997 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 15, 17], ![108, 276, 300, 372, 420], 13089970/10^8, 159230176/10^8⟩
theorem cell8997_ok : cell8997.linearCheck = true ∨ cell8997.check = true :=
  Or.inl (by decide +kernel)

def cell8998 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 16, 16], ![108, 276, 300, 396, 396], 13089970/10^8, 164873995/10^8⟩
theorem cell8998_ok : cell8998.linearCheck = true ∨ cell8998.check = true :=
  Or.inl (by decide +kernel)

def cell8999 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 16, 17], ![108, 276, 300, 396, 420], 13089970/10^8, 149085811/10^8⟩
theorem cell8999_ok : cell8999.linearCheck = true ∨ cell8999.check = true :=
  Or.inl (by decide +kernel)

def cell9000 : QuadraticCell :=
  ⟨24, ![4, 11, 12, 17, 17], ![108, 276, 300, 420, 420], 13089970/10^8, 136501615/10^8⟩
theorem cell9000_ok : cell9000.linearCheck = true ∨ cell9000.check = true :=
  Or.inl (by decide +kernel)

def cell9001 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 14, 16], ![108, 276, 324, 348, 396], 13089970/10^8, 191331141/10^8⟩
theorem cell9001_ok : cell9001.linearCheck = true ∨ cell9001.check = true :=
  Or.inr (by decide +kernel)

def cell9002 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 14, 17], ![108, 276, 324, 348, 420], 13089970/10^8, 172729109/10^8⟩
theorem cell9002_ok : cell9002.linearCheck = true ∨ cell9002.check = true :=
  Or.inl (by decide +kernel)

def cell9003 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 15, 16], ![108, 276, 324, 372, 396], 13089970/10^8, 184822347/10^8⟩
theorem cell9003_ok : cell9003.linearCheck = true ∨ cell9003.check = true :=
  Or.inr (by decide +kernel)

def cell9004 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 15, 17], ![108, 276, 324, 372, 420], 13089970/10^8, 169018943/10^8⟩
theorem cell9004_ok : cell9004.linearCheck = true ∨ cell9004.check = true :=
  Or.inl (by decide +kernel)

def cell9005 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 16, 16], ![108, 276, 324, 396, 396], 13089970/10^8, 175153841/10^8⟩
theorem cell9005_ok : cell9005.linearCheck = true ∨ cell9005.check = true :=
  Or.inl (by decide +kernel)

def cell9006 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 16, 17], ![108, 276, 324, 396, 420], 13089970/10^8, 162491527/10^8⟩
theorem cell9006_ok : cell9006.linearCheck = true ∨ cell9006.check = true :=
  Or.inl (by decide +kernel)

def cell9007 : QuadraticCell :=
  ⟨24, ![4, 11, 13, 17, 17], ![108, 276, 324, 420, 420], 13089970/10^8, 153268039/10^8⟩
theorem cell9007_ok : cell9007.linearCheck = true ∨ cell9007.check = true :=
  Or.inl (by decide +kernel)

def cell9008 : QuadraticCell :=
  ⟨24, ![4, 11, 14, 14, 18], ![108, 276, 348, 348, 444], 13089970/10^8, 157070517/10^8⟩
theorem cell9008_ok : cell9008.linearCheck = true ∨ cell9008.check = true :=
  Or.inl (by decide +kernel)

def cell9009 : QuadraticCell :=
  ⟨24, ![4, 11, 14, 15, 18], ![108, 276, 348, 372, 444], 13089970/10^8, 160260705/10^8⟩
theorem cell9009_ok : cell9009.linearCheck = true ∨ cell9009.check = true :=
  Or.inl (by decide +kernel)

def cell9010 : QuadraticCell :=
  ⟨24, ![4, 11, 15, 15, 18], ![108, 276, 372, 372, 444], 13089970/10^8, 167507632/10^8⟩
theorem cell9010_ok : cell9010.linearCheck = true ∨ cell9010.check = true :=
  Or.inl (by decide +kernel)

def cell9011 : QuadraticCell :=
  ⟨24, ![4, 12, 12, 16, 16], ![108, 300, 300, 396, 396], 13089970/10^8, 180799715/10^8⟩
theorem cell9011_ok : cell9011.linearCheck = true ∨ cell9011.check = true :=
  Or.inr (by decide +kernel)

def cell9012 : QuadraticCell :=
  ⟨24, ![4, 12, 12, 16, 17], ![108, 300, 300, 396, 420], 13089970/10^8, 167584138/10^8⟩
theorem cell9012_ok : cell9012.linearCheck = true ∨ cell9012.check = true :=
  Or.inl (by decide +kernel)

def cell9013 : QuadraticCell :=
  ⟨24, ![4, 12, 12, 16, 18], ![108, 300, 300, 396, 444], 13089970/10^8, 151501582/10^8⟩
theorem cell9013_ok : cell9013.linearCheck = true ∨ cell9013.check = true :=
  Or.inl (by decide +kernel)

def cell9014 : QuadraticCell :=
  ⟨24, ![4, 12, 12, 17, 17], ![108, 300, 300, 420, 420], 13089970/10^8, 157617629/10^8⟩
theorem cell9014_ok : cell9014.linearCheck = true ∨ cell9014.check = true :=
  Or.inl (by decide +kernel)

def cell9015 : QuadraticCell :=
  ⟨24, ![4, 12, 12, 17, 18], ![108, 300, 300, 420, 444], 13089970/10^8, 145010786/10^8⟩
theorem cell9015_ok : cell9015.linearCheck = true ∨ cell9015.check = true :=
  Or.inl (by decide +kernel)

def cell9016 : QuadraticCell :=
  ⟨24, ![4, 12, 13, 16, 16], ![108, 300, 324, 396, 396], 13089970/10^8, 193650447/10^8⟩
theorem cell9016_ok : cell9016.linearCheck = true ∨ cell9016.check = true :=
  Or.inr (by decide +kernel)

def cell9017 : QuadraticCell :=
  ⟨24, ![4, 12, 13, 16, 17], ![108, 300, 324, 396, 420], 13089970/10^8, 183242696/10^8⟩
theorem cell9017_ok : cell9017.linearCheck = true ∨ cell9017.check = true :=
  Or.inr (by decide +kernel)

def cell9018 : QuadraticCell :=
  ⟨24, ![4, 12, 13, 16, 18], ![108, 300, 324, 396, 444], 13089970/10^8, 169702485/10^8⟩
theorem cell9018_ok : cell9018.linearCheck = true ∨ cell9018.check = true :=
  Or.inl (by decide +kernel)

def cell9019 : QuadraticCell :=
  ⟨24, ![4, 12, 13, 17, 17], ![108, 300, 324, 420, 420], 13089970/10^8, 176119967/10^8⟩
theorem cell9019_ok : cell9019.linearCheck = true ∨ cell9019.check = true :=
  Or.inl (by decide +kernel)

def cell9020 : QuadraticCell :=
  ⟨24, ![4, 12, 13, 17, 18], ![108, 300, 324, 420, 444], 13089970/10^8, 165999444/10^8⟩
theorem cell9020_ok : cell9020.linearCheck = true ∨ cell9020.check = true :=
  Or.inl (by decide +kernel)

def cell9021 : QuadraticCell :=
  ⟨24, ![4, 12, 14, 16, 18], ![108, 300, 348, 396, 444], 13089970/10^8, 185027209/10^8⟩
theorem cell9021_ok : cell9021.linearCheck = true ∨ cell9021.check = true :=
  Or.inr (by decide +kernel)

def cell9022 : QuadraticCell :=
  ⟨24, ![4, 12, 14, 17, 18], ![108, 300, 348, 420, 444], 13089970/10^8, 184270761/10^8⟩
theorem cell9022_ok : cell9022.linearCheck = true ∨ cell9022.check = true :=
  Or.inr (by decide +kernel)

def cell9023 : QuadraticCell :=
  ⟨24, ![4, 12, 15, 16, 18], ![108, 300, 372, 396, 444], 13089970/10^8, 197207174/10^8⟩
theorem cell9023_ok : cell9023.linearCheck = true ∨ cell9023.check = true :=
  Or.inr (by decide +kernel)

def cell9024 : QuadraticCell :=
  ⟨24, ![4, 12, 15, 17, 18], ![108, 300, 372, 420, 444], 13089970/10^8, 199478517/10^8⟩
theorem cell9024_ok : cell9024.linearCheck = true ∨ cell9024.check = true :=
  Or.inr (by decide +kernel)

def cell9025 : QuadraticCell :=
  ⟨24, ![4, 13, 13, 16, 16], ![108, 324, 324, 396, 396], 13089970/10^8, 208986653/10^8⟩
theorem cell9025_ok : cell9025.linearCheck = true ∨ cell9025.check = true :=
  Or.inr (by decide +kernel)

def cell9026 : QuadraticCell :=
  ⟨24, ![4, 13, 13, 16, 17], ![108, 324, 324, 396, 420], 13089970/10^8, 201082806/10^8⟩
theorem cell9026_ok : cell9026.linearCheck = true ∨ cell9026.check = true :=
  Or.inr (by decide +kernel)

def cell9027 : QuadraticCell :=
  ⟨24, ![4, 13, 13, 16, 18], ![108, 324, 324, 396, 444], 13089970/10^8, 189758015/10^8⟩
theorem cell9027_ok : cell9027.linearCheck = true ∨ cell9027.check = true :=
  Or.inr (by decide +kernel)

def cell9028 : QuadraticCell :=
  ⟨24, ![4, 13, 13, 17, 17], ![108, 324, 324, 420, 420], 13089970/10^8, 196357163/10^8⟩
theorem cell9028_ok : cell9028.linearCheck = true ∨ cell9028.check = true :=
  Or.inr (by decide +kernel)

def cell9029 : QuadraticCell :=
  ⟨24, ![4, 13, 13, 17, 18], ![108, 324, 324, 420, 444], 13089970/10^8, 188272329/10^8⟩
theorem cell9029_ok : cell9029.linearCheck = true ∨ cell9029.check = true :=
  Or.inr (by decide +kernel)

def cell9030 : QuadraticCell :=
  ⟨24, ![4, 13, 14, 16, 18], ![108, 324, 348, 396, 444], 13089970/10^8, 206786760/10^8⟩
theorem cell9030_ok : cell9030.linearCheck = true ∨ cell9030.check = true :=
  Or.inr (by decide +kernel)

def cell9031 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 10, 10], ![132, 132, 132, 252, 252], 13089970/10^8, 376742187/10^8⟩
theorem cell9031_ok : cell9031.linearCheck = true ∨ cell9031.check = true :=
  Or.inl (by decide +kernel)

def cell9032 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 10, 11], ![132, 132, 132, 252, 276], 13089970/10^8, 352665199/10^8⟩
theorem cell9032_ok : cell9032.linearCheck = true ∨ cell9032.check = true :=
  Or.inl (by decide +kernel)

def cell9033 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 10, 12], ![132, 132, 132, 252, 300], 13089970/10^8, 326872440/10^8⟩
theorem cell9033_ok : cell9033.linearCheck = true ∨ cell9033.check = true :=
  Or.inl (by decide +kernel)

def cell9034 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 10, 13], ![132, 132, 132, 252, 324], 13089970/10^8, 300911397/10^8⟩
theorem cell9034_ok : cell9034.linearCheck = true ∨ cell9034.check = true :=
  Or.inr (by decide +kernel)

def cell9035 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 11, 11], ![132, 132, 132, 276, 276], 13089970/10^8, 328897821/10^8⟩
theorem cell9035_ok : cell9035.linearCheck = true ∨ cell9035.check = true :=
  Or.inl (by decide +kernel)

def cell9036 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 11, 12], ![132, 132, 132, 276, 300], 13089970/10^8, 303254268/10^8⟩
theorem cell9036_ok : cell9036.linearCheck = true ∨ cell9036.check = true :=
  Or.inr (by decide +kernel)

def cell9037 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 13, 15], ![132, 132, 132, 324, 372], 13089970/10^8, 180382195/10^8⟩
theorem cell9037_ok : cell9037.linearCheck = true ∨ cell9037.check = true :=
  Or.inr (by decide +kernel)

def cell9038 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 16, 16], ![132, 132, 132, 396, 396], 13089970/10^8, 128891952/10^8⟩
theorem cell9038_ok : cell9038.linearCheck = true ∨ cell9038.check = true :=
  Or.inl (by decide +kernel)

def cell9039 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 16, 17], ![132, 132, 132, 396, 420], 13089970/10^8, 137587594/10^8⟩
theorem cell9039_ok : cell9039.linearCheck = true ∨ cell9039.check = true :=
  Or.inl (by decide +kernel)

def cell9040 : QuadraticCell :=
  ⟨24, ![5, 5, 5, 17, 17], ![132, 132, 132, 420, 420], 13089970/10^8, 150367962/10^8⟩
theorem cell9040_ok : cell9040.linearCheck = true ∨ cell9040.check = true :=
  Or.inl (by decide +kernel)

def cell9041 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 8, 12], ![132, 132, 156, 204, 300], 13089970/10^8, 366736212/10^8⟩
theorem cell9041_ok : cell9041.linearCheck = true ∨ cell9041.check = true :=
  Or.inl (by decide +kernel)

def cell9042 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 8, 13], ![132, 132, 156, 204, 324], 13089970/10^8, 340880503/10^8⟩
theorem cell9042_ok : cell9042.linearCheck = true ∨ cell9042.check = true :=
  Or.inl (by decide +kernel)

def cell9043 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 9, 12], ![132, 132, 156, 228, 300], 13089970/10^8, 351401626/10^8⟩
theorem cell9043_ok : cell9043.linearCheck = true ∨ cell9043.check = true :=
  Or.inl (by decide +kernel)

def cell9044 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 9, 13], ![132, 132, 156, 228, 324], 13089970/10^8, 325374637/10^8⟩
theorem cell9044_ok : cell9044.linearCheck = true ∨ cell9044.check = true :=
  Or.inl (by decide +kernel)

def cell9045 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 10, 10], ![132, 132, 156, 252, 252], 13089970/10^8, 380785896/10^8⟩
theorem cell9045_ok : cell9045.linearCheck = true ∨ cell9045.check = true :=
  Or.inl (by decide +kernel)

def cell9046 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 10, 11], ![132, 132, 156, 252, 276], 13089970/10^8, 357475493/10^8⟩
theorem cell9046_ok : cell9046.linearCheck = true ∨ cell9046.check = true :=
  Or.inl (by decide +kernel)

def cell9047 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 10, 12], ![132, 132, 156, 252, 300], 13089970/10^8, 332056587/10^8⟩
theorem cell9047_ok : cell9047.linearCheck = true ∨ cell9047.check = true :=
  Or.inl (by decide +kernel)

def cell9048 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 10, 13], ![132, 132, 156, 252, 324], 13089970/10^8, 305958971/10^8⟩
theorem cell9048_ok : cell9048.linearCheck = true ∨ cell9048.check = true :=
  Or.inr (by decide +kernel)

def cell9049 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 11, 11], ![132, 132, 156, 276, 276], 13089970/10^8, 334578128/10^8⟩
theorem cell9049_ok : cell9049.linearCheck = true ∨ cell9049.check = true :=
  Or.inl (by decide +kernel)

def cell9050 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 11, 12], ![132, 132, 156, 276, 300], 13089970/10^8, 309405718/10^8⟩
theorem cell9050_ok : cell9050.linearCheck = true ∨ cell9050.check = true :=
  Or.inr (by decide +kernel)

def cell9051 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 12, 16], ![132, 132, 156, 300, 396], 13089970/10^8, 193532138/10^8⟩
theorem cell9051_ok : cell9051.linearCheck = true ∨ cell9051.check = true :=
  Or.inr (by decide +kernel)

def cell9052 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 12, 17], ![132, 132, 156, 300, 420], 13089970/10^8, 185238329/10^8⟩
theorem cell9052_ok : cell9052.linearCheck = true ∨ cell9052.check = true :=
  Or.inr (by decide +kernel)

def cell9053 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 13, 15], ![132, 132, 156, 324, 372], 13089970/10^8, 184270761/10^8⟩
theorem cell9053_ok : cell9053.linearCheck = true ∨ cell9053.check = true :=
  Or.inr (by decide +kernel)

def cell9054 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 13, 16], ![132, 132, 156, 324, 396], 13089970/10^8, 167703642/10^8⟩
theorem cell9054_ok : cell9054.linearCheck = true ∨ cell9054.check = true :=
  Or.inl (by decide +kernel)

def cell9055 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 13, 17], ![132, 132, 156, 324, 420], 13089970/10^8, 160201577/10^8⟩
theorem cell9055_ok : cell9055.linearCheck = true ∨ cell9055.check = true :=
  Or.inl (by decide +kernel)

def cell9056 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 14, 14], ![132, 132, 156, 348, 348], 13089970/10^8, 181507247/10^8⟩
theorem cell9056_ok : cell9056.linearCheck = true ∨ cell9056.check = true :=
  Or.inr (by decide +kernel)

def cell9057 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 14, 15], ![132, 132, 156, 348, 372], 13089970/10^8, 159550478/10^8⟩
theorem cell9057_ok : cell9057.linearCheck = true ∨ cell9057.check = true :=
  Or.inl (by decide +kernel)

def cell9058 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 15, 15], ![132, 132, 156, 372, 372], 13089970/10^8, 139035234/10^8⟩
theorem cell9058_ok : cell9058.linearCheck = true ∨ cell9058.check = true :=
  Or.inl (by decide +kernel)

def cell9059 : QuadraticCell :=
  ⟨24, ![5, 5, 6, 18, 18], ![132, 132, 156, 444, 444], 13089970/10^8, 170864093/10^8⟩
theorem cell9059_ok : cell9059.linearCheck = true ∨ cell9059.check = true :=
  Or.inl (by decide +kernel)

def cell9060 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 8, 12], ![132, 132, 180, 204, 300], 13089970/10^8, 364184948/10^8⟩
theorem cell9060_ok : cell9060.linearCheck = true ∨ cell9060.check = true :=
  Or.inl (by decide +kernel)

def cell9061 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 8, 13], ![132, 132, 180, 204, 324], 13089970/10^8, 338134211/10^8⟩
theorem cell9061_ok : cell9061.linearCheck = true ∨ cell9061.check = true :=
  Or.inl (by decide +kernel)

def cell9062 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 9, 12], ![132, 132, 180, 228, 300], 13089970/10^8, 350426446/10^8⟩
theorem cell9062_ok : cell9062.linearCheck = true ∨ cell9062.check = true :=
  Or.inl (by decide +kernel)

def cell9063 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 9, 13], ![132, 132, 180, 228, 324], 13089970/10^8, 324321208/10^8⟩
theorem cell9063_ok : cell9063.linearCheck = true ∨ cell9063.check = true :=
  Or.inl (by decide +kernel)

def cell9064 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 10, 10], ![132, 132, 180, 252, 252], 13089970/10^8, 379793376/10^8⟩
theorem cell9064_ok : cell9064.linearCheck = true ∨ cell9064.check = true :=
  Or.inl (by decide +kernel)

def cell9065 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 10, 11], ![132, 132, 180, 252, 276], 13089970/10^8, 357372804/10^8⟩
theorem cell9065_ok : cell9065.linearCheck = true ∨ cell9065.check = true :=
  Or.inl (by decide +kernel)

def cell9066 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 10, 12], ![132, 132, 180, 252, 300], 13089970/10^8, 332476964/10^8⟩
theorem cell9066_ok : cell9066.linearCheck = true ∨ cell9066.check = true :=
  Or.inl (by decide +kernel)

def cell9067 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 10, 13], ![132, 132, 180, 252, 324], 13089970/10^8, 306415154/10^8⟩
theorem cell9067_ok : cell9067.linearCheck = true ∨ cell9067.check = true :=
  Or.inr (by decide +kernel)

def cell9068 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 11, 11], ![132, 132, 180, 276, 276], 13089970/10^8, 335485619/10^8⟩
theorem cell9068_ok : cell9068.linearCheck = true ∨ cell9068.check = true :=
  Or.inl (by decide +kernel)

def cell9069 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 11, 12], ![132, 132, 180, 276, 300], 13089970/10^8, 310954557/10^8⟩
theorem cell9069_ok : cell9069.linearCheck = true ∨ cell9069.check = true :=
  Or.inl (by decide +kernel)

def cell9070 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 12, 16], ![132, 132, 180, 300, 396], 13089970/10^8, 191755782/10^8⟩
theorem cell9070_ok : cell9070.linearCheck = true ∨ cell9070.check = true :=
  Or.inr (by decide +kernel)

def cell9071 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 12, 17], ![132, 132, 180, 300, 420], 13089970/10^8, 180134578/10^8⟩
theorem cell9071_ok : cell9071.linearCheck = true ∨ cell9071.check = true :=
  Or.inr (by decide +kernel)

def cell9072 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 13, 15], ![132, 132, 180, 324, 372], 13089970/10^8, 185027209/10^8⟩
theorem cell9072_ok : cell9072.linearCheck = true ∨ cell9072.check = true :=
  Or.inr (by decide +kernel)

def cell9073 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 13, 16], ![132, 132, 180, 324, 396], 13089970/10^8, 165650545/10^8⟩
theorem cell9073_ok : cell9073.linearCheck = true ∨ cell9073.check = true :=
  Or.inl (by decide +kernel)

def cell9074 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 13, 17], ![132, 132, 180, 324, 420], 13089970/10^8, 154271750/10^8⟩
theorem cell9074_ok : cell9074.linearCheck = true ∨ cell9074.check = true :=
  Or.inl (by decide +kernel)

def cell9075 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 14, 14], ![132, 132, 180, 348, 348], 13089970/10^8, 183174663/10^8⟩
theorem cell9075_ok : cell9075.linearCheck = true ∨ cell9075.check = true :=
  Or.inr (by decide +kernel)

def cell9076 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 14, 15], ![132, 132, 180, 348, 372], 13089970/10^8, 159320269/10^8⟩
theorem cell9076_ok : cell9076.linearCheck = true ∨ cell9076.check = true :=
  Or.inl (by decide +kernel)

def cell9077 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 15, 15], ![132, 132, 180, 372, 372], 13089970/10^8, 136293455/10^8⟩
theorem cell9077_ok : cell9077.linearCheck = true ∨ cell9077.check = true :=
  Or.inl (by decide +kernel)

def cell9078 : QuadraticCell :=
  ⟨24, ![5, 5, 7, 18, 18], ![132, 132, 180, 444, 444], 13089970/10^8, 146691321/10^8⟩
theorem cell9078_ok : cell9078.linearCheck = true ∨ cell9078.check = true :=
  Or.inl (by decide +kernel)

def cell9079 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 8, 10], ![132, 132, 204, 204, 252], 13089970/10^8, 404913967/10^8⟩
theorem cell9079_ok : cell9079.linearCheck = true ∨ cell9079.check = true :=
  Or.inl (by decide +kernel)

def cell9080 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 8, 11], ![132, 132, 204, 204, 276], 13089970/10^8, 381961395/10^8⟩
theorem cell9080_ok : cell9080.linearCheck = true ∨ cell9080.check = true :=
  Or.inl (by decide +kernel)

def cell9081 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 8, 12], ![132, 132, 204, 204, 300], 13089970/10^8, 356731656/10^8⟩
theorem cell9081_ok : cell9081.linearCheck = true ∨ cell9081.check = true :=
  Or.inl (by decide +kernel)

def cell9082 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 8, 13], ![132, 132, 204, 204, 324], 13089970/10^8, 330627138/10^8⟩
theorem cell9082_ok : cell9082.linearCheck = true ∨ cell9082.check = true :=
  Or.inl (by decide +kernel)

def cell9083 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 8, 14], ![132, 132, 204, 204, 348], 13089970/10^8, 305430508/10^8⟩
theorem cell9083_ok : cell9083.linearCheck = true ∨ cell9083.check = true :=
  Or.inr (by decide +kernel)

def cell9084 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 9, 10], ![132, 132, 204, 228, 252], 13089970/10^8, 391529994/10^8⟩
theorem cell9084_ok : cell9084.linearCheck = true ∨ cell9084.check = true :=
  Or.inl (by decide +kernel)

def cell9085 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 9, 11], ![132, 132, 204, 228, 276], 13089970/10^8, 369344401/10^8⟩
theorem cell9085_ok : cell9085.linearCheck = true ∨ cell9085.check = true :=
  Or.inl (by decide +kernel)

def cell9086 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 9, 12], ![132, 132, 204, 228, 300], 13089970/10^8, 344589636/10^8⟩
theorem cell9086_ok : cell9086.linearCheck = true ∨ cell9086.check = true :=
  Or.inl (by decide +kernel)

def cell9087 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 9, 13], ![132, 132, 204, 228, 324], 13089970/10^8, 318559776/10^8⟩
theorem cell9087_ok : cell9087.linearCheck = true ∨ cell9087.check = true :=
  Or.inl (by decide +kernel)

def cell9088 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 10, 10], ![132, 132, 204, 252, 252], 13089970/10^8, 373793323/10^8⟩
theorem cell9088_ok : cell9088.linearCheck = true ∨ cell9088.check = true :=
  Or.inl (by decide +kernel)

def cell9089 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 10, 11], ![132, 132, 204, 252, 276], 13089970/10^8, 352359936/10^8⟩
theorem cell9089_ok : cell9089.linearCheck = true ∨ cell9089.check = true :=
  Or.inl (by decide +kernel)

def cell9090 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 10, 12], ![132, 132, 204, 252, 300], 13089970/10^8, 328122872/10^8⟩
theorem cell9090_ok : cell9090.linearCheck = true ∨ cell9090.check = true :=
  Or.inl (by decide +kernel)

def cell9091 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 10, 13], ![132, 132, 204, 252, 324], 13089970/10^8, 302269244/10^8⟩
theorem cell9091_ok : cell9091.linearCheck = true ∨ cell9091.check = true :=
  Or.inr (by decide +kernel)

def cell9092 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 11, 11], ![132, 132, 204, 276, 276], 13089970/10^8, 331596995/10^8⟩
theorem cell9092_ok : cell9092.linearCheck = true ∨ cell9092.check = true :=
  Or.inl (by decide +kernel)

def cell9093 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 11, 12], ![132, 132, 204, 276, 300], 13089970/10^8, 307863909/10^8⟩
theorem cell9093_ok : cell9093.linearCheck = true ∨ cell9093.check = true :=
  Or.inr (by decide +kernel)

def cell9094 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 11, 17], ![132, 132, 204, 276, 420], 13089970/10^8, 197207174/10^8⟩
theorem cell9094_ok : cell9094.linearCheck = true ∨ cell9094.check = true :=
  Or.inr (by decide +kernel)

def cell9095 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 12, 16], ![132, 132, 204, 300, 396], 13089970/10^8, 186702249/10^8⟩
theorem cell9095_ok : cell9095.linearCheck = true ∨ cell9095.check = true :=
  Or.inr (by decide +kernel)

def cell9096 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 12, 17], ![132, 132, 204, 300, 420], 13089970/10^8, 171965557/10^8⟩
theorem cell9096_ok : cell9096.linearCheck = true ∨ cell9096.check = true :=
  Or.inl (by decide +kernel)

def cell9097 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 13, 15], ![132, 132, 204, 324, 372], 13089970/10^8, 182638340/10^8⟩
theorem cell9097_ok : cell9097.linearCheck = true ∨ cell9097.check = true :=
  Or.inr (by decide +kernel)

def cell9098 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 13, 16], ![132, 132, 204, 324, 396], 13089970/10^8, 160873599/10^8⟩
theorem cell9098_ok : cell9098.linearCheck = true ∨ cell9098.check = true :=
  Or.inl (by decide +kernel)

def cell9099 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 13, 17], ![132, 132, 204, 324, 420], 13089970/10^8, 145863708/10^8⟩
theorem cell9099_ok : cell9099.linearCheck = true ∨ cell9099.check = true :=
  Or.inl (by decide +kernel)

def cell9100 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 14, 14], ![132, 132, 204, 348, 348], 13089970/10^8, 181734461/10^8⟩
theorem cell9100_ok : cell9100.linearCheck = true ∨ cell9100.check = true :=
  Or.inr (by decide +kernel)

def cell9101 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 14, 15], ![132, 132, 204, 348, 372], 13089970/10^8, 156539590/10^8⟩
theorem cell9101_ok : cell9101.linearCheck = true ∨ cell9101.check = true :=
  Or.inl (by decide +kernel)

def cell9102 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 15, 15], ![132, 132, 204, 372, 372], 13089970/10^8, 131699807/10^8⟩
theorem cell9102_ok : cell9102.linearCheck = true ∨ cell9102.check = true :=
  Or.inl (by decide +kernel)

def cell9103 : QuadraticCell :=
  ⟨24, ![5, 5, 8, 18, 18], ![132, 132, 204, 444, 444], 13089970/10^8, 120979567/10^8⟩
theorem cell9103_ok : cell9103.linearCheck = true ∨ cell9103.check = true :=
  Or.inl (by decide +kernel)

def cell9104 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 9, 10], ![132, 132, 228, 228, 252], 13089970/10^8, 379472158/10^8⟩
theorem cell9104_ok : cell9104.linearCheck = true ∨ cell9104.check = true :=
  Or.inl (by decide +kernel)

def cell9105 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 9, 11], ![132, 132, 228, 228, 276], 13089970/10^8, 358188544/10^8⟩
theorem cell9105_ok : cell9105.linearCheck = true ∨ cell9105.check = true :=
  Or.inl (by decide +kernel)

def cell9106 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 9, 12], ![132, 132, 228, 228, 300], 13089970/10^8, 334050186/10^8⟩
theorem cell9106_ok : cell9106.linearCheck = true ∨ cell9106.check = true :=
  Or.inl (by decide +kernel)

def cell9107 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 9, 13], ![132, 132, 228, 228, 324], 13089970/10^8, 308235825/10^8⟩
theorem cell9107_ok : cell9107.linearCheck = true ∨ cell9107.check = true :=
  Or.inr (by decide +kernel)

def cell9108 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 10, 10], ![132, 132, 228, 252, 252], 13089970/10^8, 362961921/10^8⟩
theorem cell9108_ok : cell9108.linearCheck = true ∨ cell9108.check = true :=
  Or.inl (by decide +kernel)

def cell9109 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 10, 11], ![132, 132, 228, 252, 276], 13089970/10^8, 342575241/10^8⟩
theorem cell9109_ok : cell9109.linearCheck = true ∨ cell9109.check = true :=
  Or.inl (by decide +kernel)

def cell9110 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 10, 12], ![132, 132, 228, 252, 300], 13089970/10^8, 319106022/10^8⟩
theorem cell9110_ok : cell9110.linearCheck = true ∨ cell9110.check = true :=
  Or.inl (by decide +kernel)

def cell9111 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 11, 11], ![132, 132, 228, 276, 276], 13089970/10^8, 323012697/10^8⟩
theorem cell9111_ok : cell9111.linearCheck = true ∨ cell9111.check = true :=
  Or.inl (by decide +kernel)

def cell9112 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 11, 17], ![132, 132, 228, 276, 420], 13089970/10^8, 185027209/10^8⟩
theorem cell9112_ok : cell9112.linearCheck = true ∨ cell9112.check = true :=
  Or.inr (by decide +kernel)

def cell9113 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 12, 16], ![132, 132, 228, 300, 396], 13089970/10^8, 178458329/10^8⟩
theorem cell9113_ok : cell9113.linearCheck = true ∨ cell9113.check = true :=
  Or.inl (by decide +kernel)

def cell9114 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 12, 17], ![132, 132, 228, 300, 420], 13089970/10^8, 160873599/10^8⟩
theorem cell9114_ok : cell9114.linearCheck = true ∨ cell9114.check = true :=
  Or.inl (by decide +kernel)

def cell9115 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 13, 15], ![132, 132, 228, 324, 372], 13089970/10^8, 177145855/10^8⟩
theorem cell9115_ok : cell9115.linearCheck = true ∨ cell9115.check = true :=
  Or.inl (by decide +kernel)

def cell9116 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 13, 16], ![132, 132, 228, 324, 396], 13089970/10^8, 153464796/10^8⟩
theorem cell9116_ok : cell9116.linearCheck = true ∨ cell9116.check = true :=
  Or.inl (by decide +kernel)

def cell9117 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 13, 17], ![132, 132, 228, 324, 420], 13089970/10^8, 135151273/10^8⟩
theorem cell9117_ok : cell9117.linearCheck = true ∨ cell9117.check = true :=
  Or.inl (by decide +kernel)

def cell9118 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 14, 14], ![132, 132, 228, 348, 348], 13089970/10^8, 177211926/10^8⟩
theorem cell9118_ok : cell9118.linearCheck = true ∨ cell9118.check = true :=
  Or.inl (by decide +kernel)

def cell9119 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 14, 15], ![132, 132, 228, 348, 372], 13089970/10^8, 151265646/10^8⟩
theorem cell9119_ok : cell9119.linearCheck = true ∨ cell9119.check = true :=
  Or.inl (by decide +kernel)

def cell9120 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 15, 15], ![132, 132, 228, 372, 372], 13089970/10^8, 125385372/10^8⟩
theorem cell9120_ok : cell9120.linearCheck = true ∨ cell9120.check = true :=
  Or.inl (by decide +kernel)

def cell9121 : QuadraticCell :=
  ⟨24, ![5, 5, 9, 18, 18], ![132, 132, 228, 444, 444], 13089970/10^8, 94956259/10^8⟩
theorem cell9121_ok : cell9121.linearCheck = true ∨ cell9121.check = true :=
  Or.inl (by decide +kernel)

def cell9122 : QuadraticCell :=
  ⟨24, ![5, 5, 10, 13, 15], ![132, 132, 252, 324, 372], 13089970/10^8, 168645807/10^8⟩
theorem cell9122_ok : cell9122.linearCheck = true ∨ cell9122.check = true :=
  Or.inl (by decide +kernel)

def cell9123 : QuadraticCell :=
  ⟨24, ![5, 5, 10, 14, 14], ![132, 132, 252, 348, 348], 13089970/10^8, 169686602/10^8⟩
theorem cell9123_ok : cell9123.linearCheck = true ∨ cell9123.check = true :=
  Or.inl (by decide +kernel)

def cell9124 : QuadraticCell :=
  ⟨24, ![5, 5, 10, 14, 15], ![132, 132, 252, 348, 372], 13089970/10^8, 143608961/10^8⟩
theorem cell9124_ok : cell9124.linearCheck = true ∨ cell9124.check = true :=
  Or.inl (by decide +kernel)

def cell9125 : QuadraticCell :=
  ⟨24, ![5, 5, 10, 15, 15], ![132, 132, 252, 372, 372], 13089970/10^8, 117543572/10^8⟩
theorem cell9125_ok : cell9125.linearCheck = true ∨ cell9125.check = true :=
  Or.inl (by decide +kernel)

def cell9126 : QuadraticCell :=
  ⟨24, ![5, 5, 11, 12, 15], ![132, 132, 276, 300, 372], 13089970/10^8, 178479408/10^8⟩
theorem cell9126_ok : cell9126.linearCheck = true ∨ cell9126.check = true :=
  Or.inl (by decide +kernel)

def cell9127 : QuadraticCell :=
  ⟨24, ![5, 5, 11, 13, 14], ![132, 132, 276, 324, 348], 13089970/10^8, 183151255/10^8⟩
theorem cell9127_ok : cell9127.linearCheck = true ∨ cell9127.check = true :=
  Or.inr (by decide +kernel)

def cell9128 : QuadraticCell :=
  ⟨24, ![5, 5, 11, 13, 15], ![132, 132, 276, 324, 372], 13089970/10^8, 157287416/10^8⟩
theorem cell9128_ok : cell9128.linearCheck = true ∨ cell9128.check = true :=
  Or.inl (by decide +kernel)

def cell9129 : QuadraticCell :=
  ⟨24, ![5, 5, 11, 14, 14], ![132, 132, 276, 348, 348], 13089970/10^8, 159291386/10^8⟩
theorem cell9129_ok : cell9129.linearCheck = true ∨ cell9129.check = true :=
  Or.inl (by decide +kernel)

def cell9130 : QuadraticCell :=
  ⟨24, ![5, 5, 11, 14, 15], ![132, 132, 276, 348, 372], 13089970/10^8, 133735635/10^8⟩
theorem cell9130_ok : cell9130.linearCheck = true ∨ cell9130.check = true :=
  Or.inl (by decide +kernel)

def cell9131 : QuadraticCell :=
  ⟨24, ![5, 5, 11, 15, 15], ![132, 132, 276, 372, 372], 13089970/10^8, 108441971/10^8⟩
theorem cell9131_ok : cell9131.linearCheck = true ∨ cell9131.check = true :=
  Or.inl (by decide +kernel)

def cell9132 : QuadraticCell :=
  ⟨24, ![5, 5, 16, 16, 18], ![132, 132, 396, 396, 444], 13089970/10^8, 106085585/10^8⟩
theorem cell9132_ok : cell9132.linearCheck = true ∨ cell9132.check = true :=
  Or.inl (by decide +kernel)

def cell9133 : QuadraticCell :=
  ⟨24, ![5, 5, 16, 17, 18], ![132, 132, 396, 420, 444], 13089970/10^8, 127478838/10^8⟩
theorem cell9133_ok : cell9133.linearCheck = true ∨ cell9133.check = true :=
  Or.inl (by decide +kernel)

def cell9134 : QuadraticCell :=
  ⟨24, ![5, 5, 17, 17, 18], ![132, 132, 420, 420, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell9134_ok : cell9134.linearCheck = true ∨ cell9134.check = true :=
  Or.inl (by decide +kernel)

def cell9135 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 10, 10], ![132, 156, 156, 252, 252], 13089970/10^8, 386554122/10^8⟩
theorem cell9135_ok : cell9135.linearCheck = true ∨ cell9135.check = true :=
  Or.inl (by decide +kernel)

def cell9136 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 10, 11], ![132, 156, 156, 252, 276], 13089970/10^8, 364098448/10^8⟩
theorem cell9136_ok : cell9136.linearCheck = true ∨ cell9136.check = true :=
  Or.inl (by decide +kernel)

def cell9137 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 10, 12], ![132, 156, 156, 252, 300], 13089970/10^8, 339176251/10^8⟩
theorem cell9137_ok : cell9137.linearCheck = true ∨ cell9137.check = true :=
  Or.inl (by decide +kernel)

def cell9138 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 10, 13], ![132, 156, 156, 252, 324], 13089970/10^8, 313108739/10^8⟩
theorem cell9138_ok : cell9138.linearCheck = true ∨ cell9138.check = true :=
  Or.inl (by decide +kernel)

def cell9139 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 11, 11], ![132, 156, 156, 276, 276], 13089970/10^8, 342161129/10^8⟩
theorem cell9139_ok : cell9139.linearCheck = true ∨ cell9139.check = true :=
  Or.inl (by decide +kernel)

def cell9140 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 11, 12], ![132, 156, 156, 276, 300], 13089970/10^8, 317590321/10^8⟩
theorem cell9140_ok : cell9140.linearCheck = true ∨ cell9140.check = true :=
  Or.inl (by decide +kernel)

def cell9141 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 13, 15], ![132, 156, 156, 324, 372], 13089970/10^8, 191668091/10^8⟩
theorem cell9141_ok : cell9141.linearCheck = true ∨ cell9141.check = true :=
  Or.inr (by decide +kernel)

def cell9142 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 14, 14], ![132, 156, 156, 348, 348], 13089970/10^8, 189758015/10^8⟩
theorem cell9142_ok : cell9142.linearCheck = true ∨ cell9142.check = true :=
  Or.inr (by decide +kernel)

def cell9143 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 14, 15], ![132, 156, 156, 348, 372], 13089970/10^8, 165999444/10^8⟩
theorem cell9143_ok : cell9143.linearCheck = true ∨ cell9143.check = true :=
  Or.inl (by decide +kernel)

def cell9144 : QuadraticCell :=
  ⟨24, ![5, 6, 6, 15, 15], ![132, 156, 156, 372, 372], 13089970/10^8, 143061153/10^8⟩
theorem cell9144_ok : cell9144.linearCheck = true ∨ cell9144.check = true :=
  Or.inl (by decide +kernel)

def cell9145 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 10, 10], ![132, 156, 180, 252, 252], 13089970/10^8, 387279904/10^8⟩
theorem cell9145_ok : cell9145.linearCheck = true ∨ cell9145.check = true :=
  Or.inl (by decide +kernel)

def cell9146 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 10, 11], ![132, 156, 180, 252, 276], 13089970/10^8, 365801583/10^8⟩
theorem cell9146_ok : cell9146.linearCheck = true ∨ cell9146.check = true :=
  Or.inl (by decide +kernel)

def cell9147 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 10, 12], ![132, 156, 180, 252, 300], 13089970/10^8, 341520730/10^8⟩
theorem cell9147_ok : cell9147.linearCheck = true ∨ cell9147.check = true :=
  Or.inl (by decide +kernel)

def cell9148 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 10, 13], ![132, 156, 180, 252, 324], 13089970/10^8, 315646895/10^8⟩
theorem cell9148_ok : cell9148.linearCheck = true ∨ cell9148.check = true :=
  Or.inl (by decide +kernel)

def cell9149 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 11, 11], ![132, 156, 180, 276, 276], 13089970/10^8, 344962084/10^8⟩
theorem cell9149_ok : cell9149.linearCheck = true ∨ cell9149.check = true :=
  Or.inl (by decide +kernel)

def cell9150 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 11, 12], ![132, 156, 180, 276, 300], 13089970/10^8, 321155687/10^8⟩
theorem cell9150_ok : cell9150.linearCheck = true ∨ cell9150.check = true :=
  Or.inl (by decide +kernel)

def cell9151 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 13, 15], ![132, 156, 180, 324, 372], 13089970/10^8, 195786968/10^8⟩
theorem cell9151_ok : cell9151.linearCheck = true ∨ cell9151.check = true :=
  Or.inr (by decide +kernel)

def cell9152 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 14, 14], ![132, 156, 180, 348, 348], 13089970/10^8, 194763204/10^8⟩
theorem cell9152_ok : cell9152.linearCheck = true ∨ cell9152.check = true :=
  Or.inr (by decide +kernel)

def cell9153 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 14, 15], ![132, 156, 180, 348, 372], 13089970/10^8, 169702485/10^8⟩
theorem cell9153_ok : cell9153.linearCheck = true ∨ cell9153.check = true :=
  Or.inl (by decide +kernel)

def cell9154 : QuadraticCell :=
  ⟨24, ![5, 6, 7, 15, 15], ![132, 156, 180, 372, 372], 13089970/10^8, 145010786/10^8⟩
theorem cell9154_ok : cell9154.linearCheck = true ∨ cell9154.check = true :=
  Or.inl (by decide +kernel)

def cell9155 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 10, 12], ![132, 156, 204, 252, 300], 13089970/10^8, 339028701/10^8⟩
theorem cell9155_ok : cell9155.linearCheck = true ∨ cell9155.check = true :=
  Or.inl (by decide +kernel)

def cell9156 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 10, 13], ![132, 156, 204, 252, 324], 13089970/10^8, 313512001/10^8⟩
theorem cell9156_ok : cell9156.linearCheck = true ∨ cell9156.check = true :=
  Or.inl (by decide +kernel)

def cell9157 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 11, 12], ![132, 156, 204, 276, 300], 13089970/10^8, 320013733/10^8⟩
theorem cell9157_ok : cell9157.linearCheck = true ∨ cell9157.check = true :=
  Or.inl (by decide +kernel)

def cell9158 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 11, 18], ![132, 156, 204, 276, 444], 13089970/10^8, 197207174/10^8⟩
theorem cell9158_ok : cell9158.linearCheck = true ∨ cell9158.check = true :=
  Or.inr (by decide +kernel)

def cell9159 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 12, 17], ![132, 156, 204, 300, 420], 13089970/10^8, 180847611/10^8⟩
theorem cell9159_ok : cell9159.linearCheck = true ∨ cell9159.check = true :=
  Or.inr (by decide +kernel)

def cell9160 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 13, 16], ![132, 156, 204, 324, 396], 13089970/10^8, 173140935/10^8⟩
theorem cell9160_ok : cell9160.linearCheck = true ∨ cell9160.check = true :=
  Or.inl (by decide +kernel)

def cell9161 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 13, 17], ![132, 156, 204, 324, 420], 13089970/10^8, 155103724/10^8⟩
theorem cell9161_ok : cell9161.linearCheck = true ∨ cell9161.check = true :=
  Or.inl (by decide +kernel)

def cell9162 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 14, 15], ![132, 156, 204, 348, 372], 13089970/10^8, 170590131/10^8⟩
theorem cell9162_ok : cell9162.linearCheck = true ∨ cell9162.check = true :=
  Or.inl (by decide +kernel)

def cell9163 : QuadraticCell :=
  ⟨24, ![5, 6, 8, 15, 15], ![132, 156, 204, 372, 372], 13089970/10^8, 144835857/10^8⟩
theorem cell9163_ok : cell9163.linearCheck = true ∨ cell9163.check = true :=
  Or.inl (by decide +kernel)

def cell9164 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 10, 12], ![132, 156, 228, 252, 300], 13089970/10^8, 331765366/10^8⟩
theorem cell9164_ok : cell9164.linearCheck = true ∨ cell9164.check = true :=
  Or.inl (by decide +kernel)

def cell9165 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 10, 13], ![132, 156, 228, 252, 324], 13089970/10^8, 306755695/10^8⟩
theorem cell9165_ok : cell9165.linearCheck = true ∨ cell9165.check = true :=
  Or.inr (by decide +kernel)

def cell9166 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 11, 12], ![132, 156, 228, 276, 300], 13089970/10^8, 314192538/10^8⟩
theorem cell9166_ok : cell9166.linearCheck = true ∨ cell9166.check = true :=
  Or.inl (by decide +kernel)

def cell9167 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 11, 17], ![132, 156, 228, 276, 420], 13089970/10^8, 195786968/10^8⟩
theorem cell9167_ok : cell9167.linearCheck = true ∨ cell9167.check = true :=
  Or.inr (by decide +kernel)

def cell9168 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 11, 18], ![132, 156, 228, 276, 444], 13089970/10^8, 185027209/10^8⟩
theorem cell9168_ok : cell9168.linearCheck = true ∨ cell9168.check = true :=
  Or.inr (by decide +kernel)

def cell9169 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 12, 16], ![132, 156, 228, 300, 396], 13089970/10^8, 193032041/10^8⟩
theorem cell9169_ok : cell9169.linearCheck = true ∨ cell9169.check = true :=
  Or.inr (by decide +kernel)

def cell9170 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 12, 17], ![132, 156, 228, 300, 420], 13089970/10^8, 173140935/10^8⟩
theorem cell9170_ok : cell9170.linearCheck = true ∨ cell9170.check = true :=
  Or.inl (by decide +kernel)

def cell9171 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 13, 16], ![132, 156, 228, 324, 396], 13089970/10^8, 169152817/10^8⟩
theorem cell9171_ok : cell9171.linearCheck = true ∨ cell9171.check = true :=
  Or.inl (by decide +kernel)

def cell9172 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 13, 17], ![132, 156, 228, 324, 420], 13089970/10^8, 148359609/10^8⟩
theorem cell9172_ok : cell9172.linearCheck = true ∨ cell9172.check = true :=
  Or.inl (by decide +kernel)

def cell9173 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 14, 15], ![132, 156, 228, 348, 372], 13089970/10^8, 168645807/10^8⟩
theorem cell9173_ok : cell9173.linearCheck = true ∨ cell9173.check = true :=
  Or.inl (by decide +kernel)

def cell9174 : QuadraticCell :=
  ⟨24, ![5, 6, 9, 15, 15], ![132, 156, 228, 372, 372], 13089970/10^8, 142540664/10^8⟩
theorem cell9174_ok : cell9174.linearCheck = true ∨ cell9174.check = true :=
  Or.inl (by decide +kernel)

def cell9175 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 10, 18], ![132, 156, 252, 252, 444], 13089970/10^8, 189758015/10^8⟩
theorem cell9175_ok : cell9175.linearCheck = true ∨ cell9175.check = true :=
  Or.inr (by decide +kernel)

def cell9176 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 11, 17], ![132, 156, 252, 276, 420], 13089970/10^8, 183242696/10^8⟩
theorem cell9176_ok : cell9176.linearCheck = true ∨ cell9176.check = true :=
  Or.inr (by decide +kernel)

def cell9177 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 11, 18], ![132, 156, 252, 276, 444], 13089970/10^8, 169702485/10^8⟩
theorem cell9177_ok : cell9177.linearCheck = true ∨ cell9177.check = true :=
  Or.inl (by decide +kernel)

def cell9178 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 12, 16], ![132, 156, 252, 300, 396], 13089970/10^8, 184498898/10^8⟩
theorem cell9178_ok : cell9178.linearCheck = true ∨ cell9178.check = true :=
  Or.inr (by decide +kernel)

def cell9179 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 12, 17], ![132, 156, 252, 300, 420], 13089970/10^8, 162491527/10^8⟩
theorem cell9179_ok : cell9179.linearCheck = true ∨ cell9179.check = true :=
  Or.inl (by decide +kernel)

def cell9180 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 13, 15], ![132, 156, 252, 324, 372], 13089970/10^8, 188054480/10^8⟩
theorem cell9180_ok : cell9180.linearCheck = true ∨ cell9180.check = true :=
  Or.inr (by decide +kernel)

def cell9181 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 13, 16], ![132, 156, 252, 324, 396], 13089970/10^8, 162341964/10^8⟩
theorem cell9181_ok : cell9181.linearCheck = true ∨ cell9181.check = true :=
  Or.inl (by decide +kernel)

def cell9182 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 13, 17], ![132, 156, 252, 324, 420], 13089970/10^8, 139284061/10^8⟩
theorem cell9182_ok : cell9182.linearCheck = true ∨ cell9182.check = true :=
  Or.inl (by decide +kernel)

def cell9183 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 14, 15], ![132, 156, 252, 348, 372], 13089970/10^8, 163905856/10^8⟩
theorem cell9183_ok : cell9183.linearCheck = true ∨ cell9183.check = true :=
  Or.inl (by decide +kernel)

def cell9184 : QuadraticCell :=
  ⟨24, ![5, 6, 10, 15, 15], ![132, 156, 252, 372, 372], 13089970/10^8, 138182213/10^8⟩
theorem cell9184_ok : cell9184.linearCheck = true ∨ cell9184.check = true :=
  Or.inl (by decide +kernel)

def cell9185 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 11, 16], ![132, 156, 276, 276, 396], 13089970/10^8, 189930388/10^8⟩
theorem cell9185_ok : cell9185.linearCheck = true ∨ cell9185.check = true :=
  Or.inr (by decide +kernel)

def cell9186 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 11, 17], ![132, 156, 276, 276, 420], 13089970/10^8, 167584138/10^8⟩
theorem cell9186_ok : cell9186.linearCheck = true ∨ cell9186.check = true :=
  Or.inl (by decide +kernel)

def cell9187 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 11, 18], ![132, 156, 276, 276, 444], 13089970/10^8, 151501582/10^8⟩
theorem cell9187_ok : cell9187.linearCheck = true ∨ cell9187.check = true :=
  Or.inl (by decide +kernel)

def cell9188 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 12, 16], ![132, 156, 276, 300, 396], 13089970/10^8, 172808930/10^8⟩
theorem cell9188_ok : cell9188.linearCheck = true ∨ cell9188.check = true :=
  Or.inl (by decide +kernel)

def cell9189 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 12, 17], ![132, 156, 276, 300, 420], 13089970/10^8, 149085811/10^8⟩
theorem cell9189_ok : cell9189.linearCheck = true ∨ cell9189.check = true :=
  Or.inl (by decide +kernel)

def cell9190 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 13, 15], ![132, 156, 276, 324, 372], 13089970/10^8, 178927842/10^8⟩
theorem cell9190_ok : cell9190.linearCheck = true ∨ cell9190.check = true :=
  Or.inl (by decide +kernel)

def cell9191 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 13, 16], ![132, 156, 276, 324, 396], 13089970/10^8, 152834420/10^8⟩
theorem cell9191_ok : cell9191.linearCheck = true ∨ cell9191.check = true :=
  Or.inl (by decide +kernel)

def cell9192 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 13, 17], ![132, 156, 276, 324, 420], 13089970/10^8, 128076135/10^8⟩
theorem cell9192_ok : cell9192.linearCheck = true ∨ cell9192.check = true :=
  Or.inl (by decide +kernel)

def cell9193 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 14, 14], ![132, 156, 276, 348, 348], 13089970/10^8, 181471393/10^8⟩
theorem cell9193_ok : cell9193.linearCheck = true ∨ cell9193.check = true :=
  Or.inr (by decide +kernel)

def cell9194 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 14, 15], ![132, 156, 276, 348, 372], 13089970/10^8, 156459508/10^8⟩
theorem cell9194_ok : cell9194.linearCheck = true ∨ cell9194.check = true :=
  Or.inl (by decide +kernel)

def cell9195 : QuadraticCell :=
  ⟨24, ![5, 6, 11, 15, 15], ![132, 156, 276, 372, 372], 13089970/10^8, 131872119/10^8⟩
theorem cell9195_ok : cell9195.linearCheck = true ∨ cell9195.check = true :=
  Or.inl (by decide +kernel)

def cell9196 : QuadraticCell :=
  ⟨24, ![5, 6, 12, 14, 14], ![132, 156, 300, 348, 348], 13089970/10^8, 170105408/10^8⟩
theorem cell9196_ok : cell9196.linearCheck = true ∨ cell9196.check = true :=
  Or.inl (by decide +kernel)

def cell9197 : QuadraticCell :=
  ⟨24, ![5, 6, 12, 14, 15], ![132, 156, 300, 348, 372], 13089970/10^8, 146449049/10^8⟩
theorem cell9197_ok : cell9197.linearCheck = true ∨ cell9197.check = true :=
  Or.inl (by decide +kernel)

def cell9198 : QuadraticCell :=
  ⟨24, ![5, 6, 12, 15, 15], ![132, 156, 300, 372, 372], 13089970/10^8, 123781118/10^8⟩
theorem cell9198_ok : cell9198.linearCheck = true ∨ cell9198.check = true :=
  Or.inl (by decide +kernel)

def cell9199 : QuadraticCell :=
  ⟨24, ![5, 6, 13, 14, 14], ![132, 156, 324, 348, 348], 13089970/10^8, 155830591/10^8⟩
theorem cell9199_ok : cell9199.linearCheck = true ∨ cell9199.check = true :=
  Or.inl (by decide +kernel)

def cell9200 : QuadraticCell :=
  ⟨24, ![5, 6, 13, 14, 15], ![132, 156, 324, 348, 372], 13089970/10^8, 134070920/10^8⟩
theorem cell9200_ok : cell9200.linearCheck = true ∨ cell9200.check = true :=
  Or.inl (by decide +kernel)

def cell9201 : QuadraticCell :=
  ⟨24, ![5, 6, 13, 15, 15], ![132, 156, 324, 372, 372], 13089970/10^8, 114148222/10^8⟩
theorem cell9201_ok : cell9201.linearCheck = true ∨ cell9201.check = true :=
  Or.inl (by decide +kernel)

def cell9202 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 10, 10], ![132, 180, 180, 252, 252], 13089970/10^8, 389756751/10^8⟩
theorem cell9202_ok : cell9202.linearCheck = true ∨ cell9202.check = true :=
  Or.inl (by decide +kernel)

def cell9203 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 10, 11], ![132, 180, 180, 252, 276], 13089970/10^8, 369346562/10^8⟩
theorem cell9203_ok : cell9203.linearCheck = true ∨ cell9203.check = true :=
  Or.inl (by decide +kernel)

def cell9204 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 10, 12], ![132, 180, 180, 252, 300], 13089970/10^8, 345825470/10^8⟩
theorem cell9204_ok : cell9204.linearCheck = true ∨ cell9204.check = true :=
  Or.inl (by decide +kernel)

def cell9205 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 10, 13], ![132, 180, 180, 252, 324], 13089970/10^8, 320299561/10^8⟩
theorem cell9205_ok : cell9205.linearCheck = true ∨ cell9205.check = true :=
  Or.inl (by decide +kernel)

def cell9206 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 10, 14], ![132, 180, 180, 252, 348], 13089970/10^8, 294219815/10^8⟩
theorem cell9206_ok : cell9206.linearCheck = true ∨ cell9206.check = true :=
  Or.inr (by decide +kernel)

def cell9207 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 11, 11], ![132, 180, 180, 276, 276], 13089970/10^8, 349694735/10^8⟩
theorem cell9207_ok : cell9207.linearCheck = true ∨ cell9207.check = true :=
  Or.inl (by decide +kernel)

def cell9208 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 11, 12], ![132, 180, 180, 276, 300], 13089970/10^8, 326774089/10^8⟩
theorem cell9208_ok : cell9208.linearCheck = true ∨ cell9208.check = true :=
  Or.inl (by decide +kernel)

def cell9209 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 11, 13], ![132, 180, 180, 276, 324], 13089970/10^8, 301592809/10^8⟩
theorem cell9209_ok : cell9209.linearCheck = true ∨ cell9209.check = true :=
  Or.inr (by decide +kernel)

def cell9210 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 12, 12], ![132, 180, 180, 300, 300], 13089970/10^8, 304366835/10^8⟩
theorem cell9210_ok : cell9210.linearCheck = true ∨ cell9210.check = true :=
  Or.inr (by decide +kernel)

def cell9211 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 14, 15], ![132, 180, 180, 348, 372], 13089970/10^8, 177214611/10^8⟩
theorem cell9211_ok : cell9211.linearCheck = true ∨ cell9211.check = true :=
  Or.inl (by decide +kernel)

def cell9212 : QuadraticCell :=
  ⟨24, ![5, 7, 7, 15, 15], ![132, 180, 180, 372, 372], 13089970/10^8, 151501582/10^8⟩
theorem cell9212_ok : cell9212.linearCheck = true ∨ cell9212.check = true :=
  Or.inl (by decide +kernel)

def cell9213 : QuadraticCell :=
  ⟨24, ![5, 7, 8, 10, 12], ![132, 180, 204, 252, 300], 13089970/10^8, 345276457/10^8⟩
theorem cell9213_ok : cell9213.linearCheck = true ∨ cell9213.check = true :=
  Or.inl (by decide +kernel)

def cell9214 : QuadraticCell :=
  ⟨24, ![5, 7, 8, 10, 13], ![132, 180, 204, 252, 324], 13089970/10^8, 320257938/10^8⟩
theorem cell9214_ok : cell9214.linearCheck = true ∨ cell9214.check = true :=
  Or.inl (by decide +kernel)

def cell9215 : QuadraticCell :=
  ⟨24, ![5, 7, 8, 10, 14], ![132, 180, 204, 252, 348], 13089970/10^8, 294174501/10^8⟩
theorem cell9215_ok : cell9215.linearCheck = true ∨ cell9215.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell8832, cell8833, cell8834, cell8835, cell8836, cell8837, cell8838, cell8839, cell8840, cell8841, cell8842, cell8843]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8832_ok
  · exact cell8833_ok
  · exact cell8834_ok
  · exact cell8835_ok
  · exact cell8836_ok
  · exact cell8837_ok
  · exact cell8838_ok
  · exact cell8839_ok
  · exact cell8840_ok
  · exact cell8841_ok
  · exact cell8842_ok
  · exact cell8843_ok

def part1 : List QuadraticCell := [cell8844, cell8845, cell8846, cell8847, cell8848, cell8849, cell8850, cell8851, cell8852, cell8853, cell8854, cell8855]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8844_ok
  · exact cell8845_ok
  · exact cell8846_ok
  · exact cell8847_ok
  · exact cell8848_ok
  · exact cell8849_ok
  · exact cell8850_ok
  · exact cell8851_ok
  · exact cell8852_ok
  · exact cell8853_ok
  · exact cell8854_ok
  · exact cell8855_ok

def part2 : List QuadraticCell := [cell8856, cell8857, cell8858, cell8859, cell8860, cell8861, cell8862, cell8863, cell8864, cell8865, cell8866, cell8867]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8856_ok
  · exact cell8857_ok
  · exact cell8858_ok
  · exact cell8859_ok
  · exact cell8860_ok
  · exact cell8861_ok
  · exact cell8862_ok
  · exact cell8863_ok
  · exact cell8864_ok
  · exact cell8865_ok
  · exact cell8866_ok
  · exact cell8867_ok

def part3 : List QuadraticCell := [cell8868, cell8869, cell8870, cell8871, cell8872, cell8873, cell8874, cell8875, cell8876, cell8877, cell8878, cell8879]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8868_ok
  · exact cell8869_ok
  · exact cell8870_ok
  · exact cell8871_ok
  · exact cell8872_ok
  · exact cell8873_ok
  · exact cell8874_ok
  · exact cell8875_ok
  · exact cell8876_ok
  · exact cell8877_ok
  · exact cell8878_ok
  · exact cell8879_ok

def part4 : List QuadraticCell := [cell8880, cell8881, cell8882, cell8883, cell8884, cell8885, cell8886, cell8887, cell8888, cell8889, cell8890, cell8891]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8880_ok
  · exact cell8881_ok
  · exact cell8882_ok
  · exact cell8883_ok
  · exact cell8884_ok
  · exact cell8885_ok
  · exact cell8886_ok
  · exact cell8887_ok
  · exact cell8888_ok
  · exact cell8889_ok
  · exact cell8890_ok
  · exact cell8891_ok

def part5 : List QuadraticCell := [cell8892, cell8893, cell8894, cell8895, cell8896, cell8897, cell8898, cell8899, cell8900, cell8901, cell8902, cell8903]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8892_ok
  · exact cell8893_ok
  · exact cell8894_ok
  · exact cell8895_ok
  · exact cell8896_ok
  · exact cell8897_ok
  · exact cell8898_ok
  · exact cell8899_ok
  · exact cell8900_ok
  · exact cell8901_ok
  · exact cell8902_ok
  · exact cell8903_ok

def part6 : List QuadraticCell := [cell8904, cell8905, cell8906, cell8907, cell8908, cell8909, cell8910, cell8911, cell8912, cell8913, cell8914, cell8915]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8904_ok
  · exact cell8905_ok
  · exact cell8906_ok
  · exact cell8907_ok
  · exact cell8908_ok
  · exact cell8909_ok
  · exact cell8910_ok
  · exact cell8911_ok
  · exact cell8912_ok
  · exact cell8913_ok
  · exact cell8914_ok
  · exact cell8915_ok

def part7 : List QuadraticCell := [cell8916, cell8917, cell8918, cell8919, cell8920, cell8921, cell8922, cell8923, cell8924, cell8925, cell8926, cell8927]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8916_ok
  · exact cell8917_ok
  · exact cell8918_ok
  · exact cell8919_ok
  · exact cell8920_ok
  · exact cell8921_ok
  · exact cell8922_ok
  · exact cell8923_ok
  · exact cell8924_ok
  · exact cell8925_ok
  · exact cell8926_ok
  · exact cell8927_ok

def part8 : List QuadraticCell := [cell8928, cell8929, cell8930, cell8931, cell8932, cell8933, cell8934, cell8935, cell8936, cell8937, cell8938, cell8939]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8928_ok
  · exact cell8929_ok
  · exact cell8930_ok
  · exact cell8931_ok
  · exact cell8932_ok
  · exact cell8933_ok
  · exact cell8934_ok
  · exact cell8935_ok
  · exact cell8936_ok
  · exact cell8937_ok
  · exact cell8938_ok
  · exact cell8939_ok

def part9 : List QuadraticCell := [cell8940, cell8941, cell8942, cell8943, cell8944, cell8945, cell8946, cell8947, cell8948, cell8949, cell8950, cell8951]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8940_ok
  · exact cell8941_ok
  · exact cell8942_ok
  · exact cell8943_ok
  · exact cell8944_ok
  · exact cell8945_ok
  · exact cell8946_ok
  · exact cell8947_ok
  · exact cell8948_ok
  · exact cell8949_ok
  · exact cell8950_ok
  · exact cell8951_ok

def part10 : List QuadraticCell := [cell8952, cell8953, cell8954, cell8955, cell8956, cell8957, cell8958, cell8959, cell8960, cell8961, cell8962, cell8963]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8952_ok
  · exact cell8953_ok
  · exact cell8954_ok
  · exact cell8955_ok
  · exact cell8956_ok
  · exact cell8957_ok
  · exact cell8958_ok
  · exact cell8959_ok
  · exact cell8960_ok
  · exact cell8961_ok
  · exact cell8962_ok
  · exact cell8963_ok

def part11 : List QuadraticCell := [cell8964, cell8965, cell8966, cell8967, cell8968, cell8969, cell8970, cell8971, cell8972, cell8973, cell8974, cell8975]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8964_ok
  · exact cell8965_ok
  · exact cell8966_ok
  · exact cell8967_ok
  · exact cell8968_ok
  · exact cell8969_ok
  · exact cell8970_ok
  · exact cell8971_ok
  · exact cell8972_ok
  · exact cell8973_ok
  · exact cell8974_ok
  · exact cell8975_ok

def part12 : List QuadraticCell := [cell8976, cell8977, cell8978, cell8979, cell8980, cell8981, cell8982, cell8983, cell8984, cell8985, cell8986, cell8987]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8976_ok
  · exact cell8977_ok
  · exact cell8978_ok
  · exact cell8979_ok
  · exact cell8980_ok
  · exact cell8981_ok
  · exact cell8982_ok
  · exact cell8983_ok
  · exact cell8984_ok
  · exact cell8985_ok
  · exact cell8986_ok
  · exact cell8987_ok

def part13 : List QuadraticCell := [cell8988, cell8989, cell8990, cell8991, cell8992, cell8993, cell8994, cell8995, cell8996, cell8997, cell8998, cell8999]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8988_ok
  · exact cell8989_ok
  · exact cell8990_ok
  · exact cell8991_ok
  · exact cell8992_ok
  · exact cell8993_ok
  · exact cell8994_ok
  · exact cell8995_ok
  · exact cell8996_ok
  · exact cell8997_ok
  · exact cell8998_ok
  · exact cell8999_ok

def part14 : List QuadraticCell := [cell9000, cell9001, cell9002, cell9003, cell9004, cell9005, cell9006, cell9007, cell9008, cell9009, cell9010, cell9011]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9000_ok
  · exact cell9001_ok
  · exact cell9002_ok
  · exact cell9003_ok
  · exact cell9004_ok
  · exact cell9005_ok
  · exact cell9006_ok
  · exact cell9007_ok
  · exact cell9008_ok
  · exact cell9009_ok
  · exact cell9010_ok
  · exact cell9011_ok

def part15 : List QuadraticCell := [cell9012, cell9013, cell9014, cell9015, cell9016, cell9017, cell9018, cell9019, cell9020, cell9021, cell9022, cell9023]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9012_ok
  · exact cell9013_ok
  · exact cell9014_ok
  · exact cell9015_ok
  · exact cell9016_ok
  · exact cell9017_ok
  · exact cell9018_ok
  · exact cell9019_ok
  · exact cell9020_ok
  · exact cell9021_ok
  · exact cell9022_ok
  · exact cell9023_ok

def part16 : List QuadraticCell := [cell9024, cell9025, cell9026, cell9027, cell9028, cell9029, cell9030, cell9031, cell9032, cell9033, cell9034, cell9035]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9024_ok
  · exact cell9025_ok
  · exact cell9026_ok
  · exact cell9027_ok
  · exact cell9028_ok
  · exact cell9029_ok
  · exact cell9030_ok
  · exact cell9031_ok
  · exact cell9032_ok
  · exact cell9033_ok
  · exact cell9034_ok
  · exact cell9035_ok

def part17 : List QuadraticCell := [cell9036, cell9037, cell9038, cell9039, cell9040, cell9041, cell9042, cell9043, cell9044, cell9045, cell9046, cell9047]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9036_ok
  · exact cell9037_ok
  · exact cell9038_ok
  · exact cell9039_ok
  · exact cell9040_ok
  · exact cell9041_ok
  · exact cell9042_ok
  · exact cell9043_ok
  · exact cell9044_ok
  · exact cell9045_ok
  · exact cell9046_ok
  · exact cell9047_ok

def part18 : List QuadraticCell := [cell9048, cell9049, cell9050, cell9051, cell9052, cell9053, cell9054, cell9055, cell9056, cell9057, cell9058, cell9059]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9048_ok
  · exact cell9049_ok
  · exact cell9050_ok
  · exact cell9051_ok
  · exact cell9052_ok
  · exact cell9053_ok
  · exact cell9054_ok
  · exact cell9055_ok
  · exact cell9056_ok
  · exact cell9057_ok
  · exact cell9058_ok
  · exact cell9059_ok

def part19 : List QuadraticCell := [cell9060, cell9061, cell9062, cell9063, cell9064, cell9065, cell9066, cell9067, cell9068, cell9069, cell9070, cell9071]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9060_ok
  · exact cell9061_ok
  · exact cell9062_ok
  · exact cell9063_ok
  · exact cell9064_ok
  · exact cell9065_ok
  · exact cell9066_ok
  · exact cell9067_ok
  · exact cell9068_ok
  · exact cell9069_ok
  · exact cell9070_ok
  · exact cell9071_ok

def part20 : List QuadraticCell := [cell9072, cell9073, cell9074, cell9075, cell9076, cell9077, cell9078, cell9079, cell9080, cell9081, cell9082, cell9083]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9072_ok
  · exact cell9073_ok
  · exact cell9074_ok
  · exact cell9075_ok
  · exact cell9076_ok
  · exact cell9077_ok
  · exact cell9078_ok
  · exact cell9079_ok
  · exact cell9080_ok
  · exact cell9081_ok
  · exact cell9082_ok
  · exact cell9083_ok

def part21 : List QuadraticCell := [cell9084, cell9085, cell9086, cell9087, cell9088, cell9089, cell9090, cell9091, cell9092, cell9093, cell9094, cell9095]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9084_ok
  · exact cell9085_ok
  · exact cell9086_ok
  · exact cell9087_ok
  · exact cell9088_ok
  · exact cell9089_ok
  · exact cell9090_ok
  · exact cell9091_ok
  · exact cell9092_ok
  · exact cell9093_ok
  · exact cell9094_ok
  · exact cell9095_ok

def part22 : List QuadraticCell := [cell9096, cell9097, cell9098, cell9099, cell9100, cell9101, cell9102, cell9103, cell9104, cell9105, cell9106, cell9107]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9096_ok
  · exact cell9097_ok
  · exact cell9098_ok
  · exact cell9099_ok
  · exact cell9100_ok
  · exact cell9101_ok
  · exact cell9102_ok
  · exact cell9103_ok
  · exact cell9104_ok
  · exact cell9105_ok
  · exact cell9106_ok
  · exact cell9107_ok

def part23 : List QuadraticCell := [cell9108, cell9109, cell9110, cell9111, cell9112, cell9113, cell9114, cell9115, cell9116, cell9117, cell9118, cell9119]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9108_ok
  · exact cell9109_ok
  · exact cell9110_ok
  · exact cell9111_ok
  · exact cell9112_ok
  · exact cell9113_ok
  · exact cell9114_ok
  · exact cell9115_ok
  · exact cell9116_ok
  · exact cell9117_ok
  · exact cell9118_ok
  · exact cell9119_ok

def part24 : List QuadraticCell := [cell9120, cell9121, cell9122, cell9123, cell9124, cell9125, cell9126, cell9127, cell9128, cell9129, cell9130, cell9131]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9120_ok
  · exact cell9121_ok
  · exact cell9122_ok
  · exact cell9123_ok
  · exact cell9124_ok
  · exact cell9125_ok
  · exact cell9126_ok
  · exact cell9127_ok
  · exact cell9128_ok
  · exact cell9129_ok
  · exact cell9130_ok
  · exact cell9131_ok

def part25 : List QuadraticCell := [cell9132, cell9133, cell9134, cell9135, cell9136, cell9137, cell9138, cell9139, cell9140, cell9141, cell9142, cell9143]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9132_ok
  · exact cell9133_ok
  · exact cell9134_ok
  · exact cell9135_ok
  · exact cell9136_ok
  · exact cell9137_ok
  · exact cell9138_ok
  · exact cell9139_ok
  · exact cell9140_ok
  · exact cell9141_ok
  · exact cell9142_ok
  · exact cell9143_ok

def part26 : List QuadraticCell := [cell9144, cell9145, cell9146, cell9147, cell9148, cell9149, cell9150, cell9151, cell9152, cell9153, cell9154, cell9155]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9144_ok
  · exact cell9145_ok
  · exact cell9146_ok
  · exact cell9147_ok
  · exact cell9148_ok
  · exact cell9149_ok
  · exact cell9150_ok
  · exact cell9151_ok
  · exact cell9152_ok
  · exact cell9153_ok
  · exact cell9154_ok
  · exact cell9155_ok

def part27 : List QuadraticCell := [cell9156, cell9157, cell9158, cell9159, cell9160, cell9161, cell9162, cell9163, cell9164, cell9165, cell9166, cell9167]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9156_ok
  · exact cell9157_ok
  · exact cell9158_ok
  · exact cell9159_ok
  · exact cell9160_ok
  · exact cell9161_ok
  · exact cell9162_ok
  · exact cell9163_ok
  · exact cell9164_ok
  · exact cell9165_ok
  · exact cell9166_ok
  · exact cell9167_ok

def part28 : List QuadraticCell := [cell9168, cell9169, cell9170, cell9171, cell9172, cell9173, cell9174, cell9175, cell9176, cell9177, cell9178, cell9179]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9168_ok
  · exact cell9169_ok
  · exact cell9170_ok
  · exact cell9171_ok
  · exact cell9172_ok
  · exact cell9173_ok
  · exact cell9174_ok
  · exact cell9175_ok
  · exact cell9176_ok
  · exact cell9177_ok
  · exact cell9178_ok
  · exact cell9179_ok

def part29 : List QuadraticCell := [cell9180, cell9181, cell9182, cell9183, cell9184, cell9185, cell9186, cell9187, cell9188, cell9189, cell9190, cell9191]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9180_ok
  · exact cell9181_ok
  · exact cell9182_ok
  · exact cell9183_ok
  · exact cell9184_ok
  · exact cell9185_ok
  · exact cell9186_ok
  · exact cell9187_ok
  · exact cell9188_ok
  · exact cell9189_ok
  · exact cell9190_ok
  · exact cell9191_ok

def part30 : List QuadraticCell := [cell9192, cell9193, cell9194, cell9195, cell9196, cell9197, cell9198, cell9199, cell9200, cell9201, cell9202, cell9203]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9192_ok
  · exact cell9193_ok
  · exact cell9194_ok
  · exact cell9195_ok
  · exact cell9196_ok
  · exact cell9197_ok
  · exact cell9198_ok
  · exact cell9199_ok
  · exact cell9200_ok
  · exact cell9201_ok
  · exact cell9202_ok
  · exact cell9203_ok

def part31 : List QuadraticCell := [cell9204, cell9205, cell9206, cell9207, cell9208, cell9209, cell9210, cell9211, cell9212, cell9213, cell9214, cell9215]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9204_ok
  · exact cell9205_ok
  · exact cell9206_ok
  · exact cell9207_ok
  · exact cell9208_ok
  · exact cell9209_ok
  · exact cell9210_ok
  · exact cell9211_ok
  · exact cell9212_ok
  · exact cell9213_ok
  · exact cell9214_ok
  · exact cell9215_ok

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
end Profiles24_8832_9216
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_8832_9216.all_physical
