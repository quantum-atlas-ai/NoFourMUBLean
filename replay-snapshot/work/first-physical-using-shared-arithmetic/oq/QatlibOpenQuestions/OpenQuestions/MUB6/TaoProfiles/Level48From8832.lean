module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_8832_9216

def cell8832 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 34, 34], ![54, 66, 150, 414, 414], 6544985/10^8, 214250324/10^8⟩
theorem cell8832_ok : cell8832.linearCheck = true ∨ cell8832.check = true :=
  Or.inr (by decide +kernel)

def cell8833 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 36, 37], ![54, 66, 150, 438, 450], 6544985/10^8, 278824718/10^8⟩
theorem cell8833_ok : cell8833.linearCheck = true ∨ cell8833.check = true :=
  Or.inl (by decide +kernel)

def cell8834 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 36, 38], ![54, 66, 150, 438, 462], 6544985/10^8, 291708461/10^8⟩
theorem cell8834_ok : cell8834.linearCheck = true ∨ cell8834.check = true :=
  Or.inl (by decide +kernel)

def cell8835 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 36, 39], ![54, 66, 150, 438, 474], 6544985/10^8, 304226815/10^8⟩
theorem cell8835_ok : cell8835.linearCheck = true ∨ cell8835.check = true :=
  Or.inl (by decide +kernel)

def cell8836 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 37, 37], ![54, 66, 150, 450, 450], 6544985/10^8, 291891646/10^8⟩
theorem cell8836_ok : cell8836.linearCheck = true ∨ cell8836.check = true :=
  Or.inl (by decide +kernel)

def cell8837 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 37, 38], ![54, 66, 150, 450, 462], 6544985/10^8, 304779614/10^8⟩
theorem cell8837_ok : cell8837.linearCheck = true ∨ cell8837.check = true :=
  Or.inl (by decide +kernel)

def cell8838 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 37, 39], ![54, 66, 150, 450, 474], 6544985/10^8, 317303147/10^8⟩
theorem cell8838_ok : cell8838.linearCheck = true ∨ cell8838.check = true :=
  Or.inl (by decide +kernel)

def cell8839 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 32, 34], ![54, 66, 162, 390, 414], 6544985/10^8, 177949223/10^8⟩
theorem cell8839_ok : cell8839.linearCheck = true ∨ cell8839.check = true :=
  Or.inl (by decide +kernel)

def cell8840 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 32, 35], ![54, 66, 162, 390, 426], 6544985/10^8, 190445940/10^8⟩
theorem cell8840_ok : cell8840.linearCheck = true ∨ cell8840.check = true :=
  Or.inl (by decide +kernel)

def cell8841 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 33, 34], ![54, 66, 162, 402, 414], 6544985/10^8, 189077692/10^8⟩
theorem cell8841_ok : cell8841.linearCheck = true ∨ cell8841.check = true :=
  Or.inl (by decide +kernel)

def cell8842 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 33, 35], ![54, 66, 162, 402, 426], 6544985/10^8, 201704360/10^8⟩
theorem cell8842_ok : cell8842.linearCheck = true ∨ cell8842.check = true :=
  Or.inl (by decide +kernel)

def cell8843 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 34, 34], ![54, 66, 162, 414, 414], 6544985/10^8, 201170945/10^8⟩
theorem cell8843_ok : cell8843.linearCheck = true ∨ cell8843.check = true :=
  Or.inl (by decide +kernel)

def cell8844 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 34, 35], ![54, 66, 162, 414, 426], 6544985/10^8, 213876840/10^8⟩
theorem cell8844_ok : cell8844.linearCheck = true ∨ cell8844.check = true :=
  Or.inr (by decide +kernel)

def cell8845 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 36, 38], ![54, 66, 162, 438, 462], 6544985/10^8, 278638196/10^8⟩
theorem cell8845_ok : cell8845.linearCheck = true ∨ cell8845.check = true :=
  Or.inl (by decide +kernel)

def cell8846 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 36, 39], ![54, 66, 162, 438, 474], 6544985/10^8, 291150869/10^8⟩
theorem cell8846_ok : cell8846.linearCheck = true ∨ cell8846.check = true :=
  Or.inl (by decide +kernel)

def cell8847 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 37, 37], ![54, 66, 162, 450, 450], 6544985/10^8, 278824718/10^8⟩
theorem cell8847_ok : cell8847.linearCheck = true ∨ cell8847.check = true :=
  Or.inl (by decide +kernel)

def cell8848 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 37, 38], ![54, 66, 162, 450, 462], 6544985/10^8, 291708461/10^8⟩
theorem cell8848_ok : cell8848.linearCheck = true ∨ cell8848.check = true :=
  Or.inl (by decide +kernel)

def cell8849 : QuadraticCell :=
  ⟨48, ![4, 5, 13, 37, 39], ![54, 66, 162, 450, 474], 6544985/10^8, 304226815/10^8⟩
theorem cell8849_ok : cell8849.linearCheck = true ∨ cell8849.check = true :=
  Or.inl (by decide +kernel)

def cell8850 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 34, 34], ![54, 66, 174, 414, 414], 6544985/10^8, 188237382/10^8⟩
theorem cell8850_ok : cell8850.linearCheck = true ∨ cell8850.check = true :=
  Or.inl (by decide +kernel)

def cell8851 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 34, 35], ![54, 66, 174, 414, 426], 6544985/10^8, 200974398/10^8⟩
theorem cell8851_ok : cell8851.linearCheck = true ∨ cell8851.check = true :=
  Or.inl (by decide +kernel)

def cell8852 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 34, 36], ![54, 66, 174, 414, 438], 6544985/10^8, 214003886/10^8⟩
theorem cell8852_ok : cell8852.linearCheck = true ∨ cell8852.check = true :=
  Or.inr (by decide +kernel)

def cell8853 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 35, 35], ![54, 66, 174, 426, 426], 6544985/10^8, 213752920/10^8⟩
theorem cell8853_ok : cell8853.linearCheck = true ∨ cell8853.check = true :=
  Or.inr (by decide +kernel)

def cell8854 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 36, 39], ![54, 66, 174, 438, 474], 6544985/10^8, 278241309/10^8⟩
theorem cell8854_ok : cell8854.linearCheck = true ∨ cell8854.check = true :=
  Or.inl (by decide +kernel)

def cell8855 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 36, 40], ![54, 66, 174, 438, 486], 6544985/10^8, 290195685/10^8⟩
theorem cell8855_ok : cell8855.linearCheck = true ∨ cell8855.check = true :=
  Or.inl (by decide +kernel)

def cell8856 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 36, 41], ![54, 66, 174, 438, 498], 6544985/10^8, 301492255/10^8⟩
theorem cell8856_ok : cell8856.linearCheck = true ∨ cell8856.check = true :=
  Or.inl (by decide +kernel)

def cell8857 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 37, 38], ![54, 66, 174, 450, 462], 6544985/10^8, 278824718/10^8⟩
theorem cell8857_ok : cell8857.linearCheck = true ∨ cell8857.check = true :=
  Or.inl (by decide +kernel)

def cell8858 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 37, 39], ![54, 66, 174, 450, 474], 6544985/10^8, 291314392/10^8⟩
theorem cell8858_ok : cell8858.linearCheck = true ∨ cell8858.check = true :=
  Or.inl (by decide +kernel)

def cell8859 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 37, 40], ![54, 66, 174, 450, 486], 6544985/10^8, 303274696/10^8⟩
theorem cell8859_ok : cell8859.linearCheck = true ∨ cell8859.check = true :=
  Or.inl (by decide +kernel)

def cell8860 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 37, 41], ![54, 66, 174, 450, 498], 6544985/10^8, 314572637/10^8⟩
theorem cell8860_ok : cell8860.linearCheck = true ∨ cell8860.check = true :=
  Or.inl (by decide +kernel)

def cell8861 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 38, 38], ![54, 66, 174, 462, 462], 6544985/10^8, 291708461/10^8⟩
theorem cell8861_ok : cell8861.linearCheck = true ∨ cell8861.check = true :=
  Or.inl (by decide +kernel)

def cell8862 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 38, 39], ![54, 66, 174, 462, 474], 6544985/10^8, 304226815/10^8⟩
theorem cell8862_ok : cell8862.linearCheck = true ∨ cell8862.check = true :=
  Or.inl (by decide +kernel)

def cell8863 : QuadraticCell :=
  ⟨48, ![4, 5, 14, 39, 39], ![54, 66, 174, 474, 474], 6544985/10^8, 316790608/10^8⟩
theorem cell8863_ok : cell8863.linearCheck = true ∨ cell8863.check = true :=
  Or.inl (by decide +kernel)

def cell8864 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 34, 34], ![54, 66, 186, 414, 414], 6544985/10^8, 175727248/10^8⟩
theorem cell8864_ok : cell8864.linearCheck = true ∨ cell8864.check = true :=
  Or.inl (by decide +kernel)

def cell8865 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 34, 35], ![54, 66, 186, 414, 426], 6544985/10^8, 188523483/10^8⟩
theorem cell8865_ok : cell8865.linearCheck = true ∨ cell8865.check = true :=
  Or.inl (by decide +kernel)

def cell8866 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 34, 36], ![54, 66, 186, 414, 438], 6544985/10^8, 201573563/10^8⟩
theorem cell8866_ok : cell8866.linearCheck = true ∨ cell8866.check = true :=
  Or.inl (by decide +kernel)

def cell8867 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 34, 37], ![54, 66, 186, 414, 450], 6544985/10^8, 214628407/10^8⟩
theorem cell8867_ok : cell8867.linearCheck = true ∨ cell8867.check = true :=
  Or.inr (by decide +kernel)

def cell8868 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 35, 35], ![54, 66, 186, 426, 426], 6544985/10^8, 201356269/10^8⟩
theorem cell8868_ok : cell8868.linearCheck = true ∨ cell8868.check = true :=
  Or.inl (by decide +kernel)

def cell8869 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 35, 36], ![54, 66, 186, 426, 438], 6544985/10^8, 214416470/10^8⟩
theorem cell8869_ok : cell8869.linearCheck = true ∨ cell8869.check = true :=
  Or.inr (by decide +kernel)

def cell8870 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 36, 40], ![54, 66, 186, 438, 486], 6544985/10^8, 277639968/10^8⟩
theorem cell8870_ok : cell8870.linearCheck = true ∨ cell8870.check = true :=
  Or.inr (by decide +kernel)

def cell8871 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 36, 41], ![54, 66, 186, 438, 498], 6544985/10^8, 288855415/10^8⟩
theorem cell8871_ok : cell8871.linearCheck = true ∨ cell8871.check = true :=
  Or.inl (by decide +kernel)

def cell8872 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 37, 39], ![54, 66, 186, 450, 474], 6544985/10^8, 278824718/10^8⟩
theorem cell8872_ok : cell8872.linearCheck = true ∨ cell8872.check = true :=
  Or.inl (by decide +kernel)

def cell8873 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 37, 40], ![54, 66, 186, 450, 486], 6544985/10^8, 290715346/10^8⟩
theorem cell8873_ok : cell8873.linearCheck = true ∨ cell8873.check = true :=
  Or.inl (by decide +kernel)

def cell8874 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 37, 41], ![54, 66, 186, 450, 498], 6544985/10^8, 301935871/10^8⟩
theorem cell8874_ok : cell8874.linearCheck = true ∨ cell8874.check = true :=
  Or.inl (by decide +kernel)

def cell8875 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 38, 38], ![54, 66, 186, 462, 462], 6544985/10^8, 279241656/10^8⟩
theorem cell8875_ok : cell8875.linearCheck = true ∨ cell8875.check = true :=
  Or.inl (by decide +kernel)

def cell8876 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 38, 39], ![54, 66, 186, 462, 474], 6544985/10^8, 291708461/10^8⟩
theorem cell8876_ok : cell8876.linearCheck = true ∨ cell8876.check = true :=
  Or.inl (by decide +kernel)

def cell8877 : QuadraticCell :=
  ⟨48, ![4, 5, 15, 39, 39], ![54, 66, 186, 474, 474], 6544985/10^8, 304226815/10^8⟩
theorem cell8877_ok : cell8877.linearCheck = true ∨ cell8877.check = true :=
  Or.inl (by decide +kernel)

def cell8878 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 34, 36], ![54, 66, 198, 414, 438], 6544985/10^8, 189926047/10^8⟩
theorem cell8878_ok : cell8878.linearCheck = true ∨ cell8878.check = true :=
  Or.inl (by decide +kernel)

def cell8879 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 34, 37], ![54, 66, 198, 414, 450], 6544985/10^8, 202951222/10^8⟩
theorem cell8879_ok : cell8879.linearCheck = true ∨ cell8879.check = true :=
  Or.inl (by decide +kernel)

def cell8880 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 35, 36], ![54, 66, 198, 426, 438], 6544985/10^8, 202837212/10^8⟩
theorem cell8880_ok : cell8880.linearCheck = true ∨ cell8880.check = true :=
  Or.inl (by decide +kernel)

def cell8881 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 35, 37], ![54, 66, 198, 426, 450], 6544985/10^8, 215848964/10^8⟩
theorem cell8881_ok : cell8881.linearCheck = true ∨ cell8881.check = true :=
  Or.inr (by decide +kernel)

def cell8882 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 36, 36], ![54, 66, 198, 438, 438], 6544985/10^8, 215914004/10^8⟩
theorem cell8882_ok : cell8882.linearCheck = true ∨ cell8882.check = true :=
  Or.inr (by decide +kernel)

def cell8883 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 36, 41], ![54, 66, 198, 438, 498], 6544985/10^8, 276843171/10^8⟩
theorem cell8883_ok : cell8883.linearCheck = true ∨ cell8883.check = true :=
  Or.inr (by decide +kernel)

def cell8884 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 37, 40], ![54, 66, 198, 450, 486], 6544985/10^8, 278824718/10^8⟩
theorem cell8884_ok : cell8884.linearCheck = true ∨ cell8884.check = true :=
  Or.inl (by decide +kernel)

def cell8885 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 37, 41], ![54, 66, 198, 450, 498], 6544985/10^8, 289920340/10^8⟩
theorem cell8885_ok : cell8885.linearCheck = true ∨ cell8885.check = true :=
  Or.inl (by decide +kernel)

def cell8886 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 38, 39], ![54, 66, 198, 462, 474], 6544985/10^8, 279880864/10^8⟩
theorem cell8886_ok : cell8886.linearCheck = true ∨ cell8886.check = true :=
  Or.inl (by decide +kernel)

def cell8887 : QuadraticCell :=
  ⟨48, ![4, 5, 16, 39, 39], ![54, 66, 198, 474, 474], 6544985/10^8, 292325416/10^8⟩
theorem cell8887_ok : cell8887.linearCheck = true ∨ cell8887.check = true :=
  Or.inl (by decide +kernel)

def cell8888 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 34, 36], ![54, 66, 210, 414, 438], 6544985/10^8, 179431580/10^8⟩
theorem cell8888_ok : cell8888.linearCheck = true ∨ cell8888.check = true :=
  Or.inl (by decide +kernel)

def cell8889 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 34, 37], ![54, 66, 210, 414, 450], 6544985/10^8, 192397059/10^8⟩
theorem cell8889_ok : cell8889.linearCheck = true ∨ cell8889.check = true :=
  Or.inl (by decide +kernel)

def cell8890 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 35, 36], ![54, 66, 210, 426, 438], 6544985/10^8, 192418158/10^8⟩
theorem cell8890_ok : cell8890.linearCheck = true ∨ cell8890.check = true :=
  Or.inl (by decide +kernel)

def cell8891 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 35, 37], ![54, 66, 210, 426, 450], 6544985/10^8, 205368520/10^8⟩
theorem cell8891_ok : cell8891.linearCheck = true ∨ cell8891.check = true :=
  Or.inl (by decide +kernel)

def cell8892 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 36, 36], ![54, 66, 210, 438, 438], 6544985/10^8, 205497396/10^8⟩
theorem cell8892_ok : cell8892.linearCheck = true ∨ cell8892.check = true :=
  Or.inl (by decide +kernel)

def cell8893 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 37, 41], ![54, 66, 210, 450, 498], 6544985/10^8, 278824718/10^8⟩
theorem cell8893_ok : cell8893.linearCheck = true ∨ cell8893.check = true :=
  Or.inl (by decide +kernel)

def cell8894 : QuadraticCell :=
  ⟨48, ![4, 5, 17, 39, 39], ![54, 66, 210, 474, 474], 6544985/10^8, 281386479/10^8⟩
theorem cell8894_ok : cell8894.linearCheck = true ∨ cell8894.check = true :=
  Or.inl (by decide +kernel)

def cell8895 : QuadraticCell :=
  ⟨48, ![4, 5, 18, 18, 43], ![54, 66, 222, 222, 522], 6544985/10^8, 275044236/10^8⟩
theorem cell8895_ok : cell8895.linearCheck = true ∨ cell8895.check = true :=
  Or.inr (by decide +kernel)

def cell8896 : QuadraticCell :=
  ⟨48, ![4, 5, 18, 36, 36], ![54, 66, 222, 438, 438], 6544985/10^8, 196603107/10^8⟩
theorem cell8896_ok : cell8896.linearCheck = true ∨ cell8896.check = true :=
  Or.inl (by decide +kernel)

def cell8897 : QuadraticCell :=
  ⟨48, ![4, 5, 18, 36, 37], ![54, 66, 222, 438, 450], 6544985/10^8, 209456562/10^8⟩
theorem cell8897_ok : cell8897.linearCheck = true ∨ cell8897.check = true :=
  Or.inl (by decide +kernel)

def cell8898 : QuadraticCell :=
  ⟨48, ![4, 5, 19, 36, 36], ![54, 66, 234, 438, 438], 6544985/10^8, 189607107/10^8⟩
theorem cell8898_ok : cell8898.linearCheck = true ∨ cell8898.check = true :=
  Or.inl (by decide +kernel)

def cell8899 : QuadraticCell :=
  ⟨48, ![4, 5, 19, 36, 37], ![54, 66, 234, 438, 450], 6544985/10^8, 202307066/10^8⟩
theorem cell8899_ok : cell8899.linearCheck = true ∨ cell8899.check = true :=
  Or.inl (by decide +kernel)

def cell8900 : QuadraticCell :=
  ⟨48, ![4, 5, 19, 36, 38], ![54, 66, 234, 438, 462], 6544985/10^8, 214577350/10^8⟩
theorem cell8900_ok : cell8900.linearCheck = true ∨ cell8900.check = true :=
  Or.inr (by decide +kernel)

def cell8901 : QuadraticCell :=
  ⟨48, ![4, 5, 19, 37, 37], ![54, 66, 234, 450, 450], 6544985/10^8, 215052664/10^8⟩
theorem cell8901_ok : cell8901.linearCheck = true ∨ cell8901.check = true :=
  Or.inr (by decide +kernel)

def cell8902 : QuadraticCell :=
  ⟨48, ![4, 5, 20, 20, 42], ![54, 66, 246, 246, 510], 6544985/10^8, 210949062/10^8⟩
theorem cell8902_ok : cell8902.linearCheck = true ∨ cell8902.check = true :=
  Or.inl (by decide +kernel)

def cell8903 : QuadraticCell :=
  ⟨48, ![4, 5, 20, 21, 42], ![54, 66, 246, 258, 510], 6544985/10^8, 199114596/10^8⟩
theorem cell8903_ok : cell8903.linearCheck = true ∨ cell8903.check = true :=
  Or.inl (by decide +kernel)

def cell8904 : QuadraticCell :=
  ⟨48, ![4, 5, 20, 21, 43], ![54, 66, 246, 258, 522], 6544985/10^8, 211969471/10^8⟩
theorem cell8904_ok : cell8904.linearCheck = true ∨ cell8904.check = true :=
  Or.inl (by decide +kernel)

def cell8905 : QuadraticCell :=
  ⟨48, ![4, 5, 20, 36, 36], ![54, 66, 246, 438, 438], 6544985/10^8, 184850292/10^8⟩
theorem cell8905_ok : cell8905.linearCheck = true ∨ cell8905.check = true :=
  Or.inl (by decide +kernel)

def cell8906 : QuadraticCell :=
  ⟨48, ![4, 5, 20, 36, 37], ![54, 66, 246, 438, 450], 6544985/10^8, 197328667/10^8⟩
theorem cell8906_ok : cell8906.linearCheck = true ∨ cell8906.check = true :=
  Or.inl (by decide +kernel)

def cell8907 : QuadraticCell :=
  ⟨48, ![4, 5, 20, 37, 37], ![54, 66, 246, 450, 450], 6544985/10^8, 209880396/10^8⟩
theorem cell8907_ok : cell8907.linearCheck = true ∨ cell8907.check = true :=
  Or.inl (by decide +kernel)

def cell8908 : QuadraticCell :=
  ⟨48, ![4, 5, 21, 21, 42], ![54, 66, 258, 258, 510], 6544985/10^8, 187445841/10^8⟩
theorem cell8908_ok : cell8908.linearCheck = true ∨ cell8908.check = true :=
  Or.inl (by decide +kernel)

def cell8909 : QuadraticCell :=
  ⟨48, ![4, 5, 21, 21, 43], ![54, 66, 258, 258, 522], 6544985/10^8, 200224455/10^8⟩
theorem cell8909_ok : cell8909.linearCheck = true ∨ cell8909.check = true :=
  Or.inl (by decide +kernel)

def cell8910 : QuadraticCell :=
  ⟨48, ![4, 5, 21, 36, 36], ![54, 66, 258, 438, 438], 6544985/10^8, 182591307/10^8⟩
theorem cell8910_ok : cell8910.linearCheck = true ∨ cell8910.check = true :=
  Or.inl (by decide +kernel)

def cell8911 : QuadraticCell :=
  ⟨48, ![4, 5, 21, 36, 37], ![54, 66, 258, 438, 450], 6544985/10^8, 194775396/10^8⟩
theorem cell8911_ok : cell8911.linearCheck = true ∨ cell8911.check = true :=
  Or.inl (by decide +kernel)

def cell8912 : QuadraticCell :=
  ⟨48, ![4, 5, 21, 37, 37], ![54, 66, 258, 450, 450], 6544985/10^8, 207068902/10^8⟩
theorem cell8912_ok : cell8912.linearCheck = true ∨ cell8912.check = true :=
  Or.inl (by decide +kernel)

def cell8913 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 20, 22], ![54, 78, 78, 246, 270], 6544985/10^8, 298179002/10^8⟩
theorem cell8913_ok : cell8913.linearCheck = true ∨ cell8913.check = true :=
  Or.inl (by decide +kernel)

def cell8914 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 20, 23], ![54, 78, 78, 246, 282], 6544985/10^8, 285749769/10^8⟩
theorem cell8914_ok : cell8914.linearCheck = true ∨ cell8914.check = true :=
  Or.inl (by decide +kernel)

def cell8915 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 21, 22], ![54, 78, 78, 258, 270], 6544985/10^8, 285114269/10^8⟩
theorem cell8915_ok : cell8915.linearCheck = true ∨ cell8915.check = true :=
  Or.inl (by decide +kernel)

def cell8916 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 21, 23], ![54, 78, 78, 258, 282], 6544985/10^8, 272695626/10^8⟩
theorem cell8916_ok : cell8916.linearCheck = true ∨ cell8916.check = true :=
  Or.inr (by decide +kernel)

def cell8917 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 22, 22], ![54, 78, 78, 270, 270], 6544985/10^8, 272258289/10^8⟩
theorem cell8917_ok : cell8917.linearCheck = true ∨ cell8917.check = true :=
  Or.inr (by decide +kernel)

def cell8918 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 24, 24], ![54, 78, 78, 294, 294], 6544985/10^8, 224758410/10^8⟩
theorem cell8918_ok : cell8918.linearCheck = true ∨ cell8918.check = true :=
  Or.inr (by decide +kernel)

def cell8919 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 24, 25], ![54, 78, 78, 294, 306], 6544985/10^8, 214661986/10^8⟩
theorem cell8919_ok : cell8919.linearCheck = true ∨ cell8919.check = true :=
  Or.inr (by decide +kernel)

def cell8920 : QuadraticCell :=
  ⟨48, ![4, 6, 6, 25, 25], ![54, 78, 78, 306, 306], 6544985/10^8, 204903389/10^8⟩
theorem cell8920_ok : cell8920.linearCheck = true ∨ cell8920.check = true :=
  Or.inl (by decide +kernel)

def cell8921 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 20, 22], ![54, 78, 90, 246, 270], 6544985/10^8, 301223115/10^8⟩
theorem cell8921_ok : cell8921.linearCheck = true ∨ cell8921.check = true :=
  Or.inl (by decide +kernel)

def cell8922 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 20, 23], ![54, 78, 90, 246, 282], 6544985/10^8, 288628611/10^8⟩
theorem cell8922_ok : cell8922.linearCheck = true ∨ cell8922.check = true :=
  Or.inl (by decide +kernel)

def cell8923 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 21, 22], ![54, 78, 90, 258, 270], 6544985/10^8, 288142716/10^8⟩
theorem cell8923_ok : cell8923.linearCheck = true ∨ cell8923.check = true :=
  Or.inl (by decide +kernel)

def cell8924 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 21, 23], ![54, 78, 90, 258, 282], 6544985/10^8, 275550141/10^8⟩
theorem cell8924_ok : cell8924.linearCheck = true ∨ cell8924.check = true :=
  Or.inr (by decide +kernel)

def cell8925 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 22, 22], ![54, 78, 90, 270, 270], 6544985/10^8, 275190294/10^8⟩
theorem cell8925_ok : cell8925.linearCheck = true ∨ cell8925.check = true :=
  Or.inr (by decide +kernel)

def cell8926 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 24, 25], ![54, 78, 90, 294, 306], 6544985/10^8, 216064957/10^8⟩
theorem cell8926_ok : cell8926.linearCheck = true ∨ cell8926.check = true :=
  Or.inr (by decide +kernel)

def cell8927 : QuadraticCell :=
  ⟨48, ![4, 6, 7, 25, 25], ![54, 78, 90, 306, 306], 6544985/10^8, 205785618/10^8⟩
theorem cell8927_ok : cell8927.linearCheck = true ∨ cell8927.check = true :=
  Or.inl (by decide +kernel)

def cell8928 : QuadraticCell :=
  ⟨48, ![4, 6, 8, 20, 22], ![54, 78, 102, 246, 270], 6544985/10^8, 303133770/10^8⟩
theorem cell8928_ok : cell8928.linearCheck = true ∨ cell8928.check = true :=
  Or.inl (by decide +kernel)

def cell8929 : QuadraticCell :=
  ⟨48, ![4, 6, 8, 20, 23], ![54, 78, 102, 246, 282], 6544985/10^8, 290396688/10^8⟩
theorem cell8929_ok : cell8929.linearCheck = true ∨ cell8929.check = true :=
  Or.inl (by decide +kernel)

def cell8930 : QuadraticCell :=
  ⟨48, ![4, 6, 8, 21, 22], ![54, 78, 102, 258, 270], 6544985/10^8, 290062537/10^8⟩
theorem cell8930_ok : cell8930.linearCheck = true ∨ cell8930.check = true :=
  Or.inl (by decide +kernel)

def cell8931 : QuadraticCell :=
  ⟨48, ![4, 6, 8, 21, 23], ![54, 78, 102, 258, 282], 6544985/10^8, 277321067/10^8⟩
theorem cell8931_ok : cell8931.linearCheck = true ∨ cell8931.check = true :=
  Or.inr (by decide +kernel)

def cell8932 : QuadraticCell :=
  ⟨48, ![4, 6, 8, 24, 25], ![54, 78, 102, 294, 306], 6544985/10^8, 216548164/10^8⟩
theorem cell8932_ok : cell8932.linearCheck = true ∨ cell8932.check = true :=
  Or.inr (by decide +kernel)

def cell8933 : QuadraticCell :=
  ⟨48, ![4, 6, 8, 25, 25], ![54, 78, 102, 306, 306], 6544985/10^8, 205787367/10^8⟩
theorem cell8933_ok : cell8933.linearCheck = true ∨ cell8933.check = true :=
  Or.inl (by decide +kernel)

def cell8934 : QuadraticCell :=
  ⟨48, ![4, 6, 9, 20, 22], ![54, 78, 114, 246, 270], 6544985/10^8, 303899838/10^8⟩
theorem cell8934_ok : cell8934.linearCheck = true ∨ cell8934.check = true :=
  Or.inl (by decide +kernel)

def cell8935 : QuadraticCell :=
  ⟨48, ![4, 6, 9, 20, 23], ![54, 78, 114, 246, 282], 6544985/10^8, 291044149/10^8⟩
theorem cell8935_ok : cell8935.linearCheck = true ∨ cell8935.check = true :=
  Or.inl (by decide +kernel)

def cell8936 : QuadraticCell :=
  ⟨48, ![4, 6, 9, 21, 22], ![54, 78, 114, 258, 270], 6544985/10^8, 290863034/10^8⟩
theorem cell8936_ok : cell8936.linearCheck = true ∨ cell8936.check = true :=
  Or.inl (by decide +kernel)

def cell8937 : QuadraticCell :=
  ⟨48, ![4, 6, 9, 21, 23], ![54, 78, 114, 258, 282], 6544985/10^8, 277998983/10^8⟩
theorem cell8937_ok : cell8937.linearCheck = true ∨ cell8937.check = true :=
  Or.inl (by decide +kernel)

def cell8938 : QuadraticCell :=
  ⟨48, ![4, 6, 9, 24, 25], ![54, 78, 114, 294, 306], 6544985/10^8, 216109499/10^8⟩
theorem cell8938_ok : cell8938.linearCheck = true ∨ cell8938.check = true :=
  Or.inr (by decide +kernel)

def cell8939 : QuadraticCell :=
  ⟨48, ![4, 6, 9, 25, 25], ![54, 78, 114, 306, 306], 6544985/10^8, 204908629/10^8⟩
theorem cell8939_ok : cell8939.linearCheck = true ∨ cell8939.check = true :=
  Or.inl (by decide +kernel)

def cell8940 : QuadraticCell :=
  ⟨48, ![4, 6, 12, 36, 38], ![54, 78, 150, 438, 462], 6544985/10^8, 283526426/10^8⟩
theorem cell8940_ok : cell8940.linearCheck = true ∨ cell8940.check = true :=
  Or.inl (by decide +kernel)

def cell8941 : QuadraticCell :=
  ⟨48, ![4, 6, 12, 36, 39], ![54, 78, 150, 438, 474], 6544985/10^8, 296169558/10^8⟩
theorem cell8941_ok : cell8941.linearCheck = true ∨ cell8941.check = true :=
  Or.inl (by decide +kernel)

def cell8942 : QuadraticCell :=
  ⟨48, ![4, 6, 12, 37, 37], ![54, 78, 150, 450, 450], 6544985/10^8, 283649294/10^8⟩
theorem cell8942_ok : cell8942.linearCheck = true ∨ cell8942.check = true :=
  Or.inl (by decide +kernel)

def cell8943 : QuadraticCell :=
  ⟨48, ![4, 6, 12, 37, 38], ![54, 78, 150, 450, 462], 6544985/10^8, 296606979/10^8⟩
theorem cell8943_ok : cell8943.linearCheck = true ∨ cell8943.check = true :=
  Or.inl (by decide +kernel)

def cell8944 : QuadraticCell :=
  ⟨48, ![4, 6, 12, 37, 39], ![54, 78, 150, 450, 474], 6544985/10^8, 309249766/10^8⟩
theorem cell8944_ok : cell8944.linearCheck = true ∨ cell8944.check = true :=
  Or.inl (by decide +kernel)

def cell8945 : QuadraticCell :=
  ⟨48, ![4, 6, 13, 36, 39], ![54, 78, 162, 438, 474], 6544985/10^8, 283089388/10^8⟩
theorem cell8945_ok : cell8945.linearCheck = true ∨ cell8945.check = true :=
  Or.inl (by decide +kernel)

def cell8946 : QuadraticCell :=
  ⟨48, ![4, 6, 13, 37, 38], ![54, 78, 162, 450, 462], 6544985/10^8, 283526426/10^8⟩
theorem cell8946_ok : cell8946.linearCheck = true ∨ cell8946.check = true :=
  Or.inl (by decide +kernel)

def cell8947 : QuadraticCell :=
  ⟨48, ![4, 6, 13, 37, 39], ![54, 78, 162, 450, 474], 6544985/10^8, 296169558/10^8⟩
theorem cell8947_ok : cell8947.linearCheck = true ∨ cell8947.check = true :=
  Or.inl (by decide +kernel)

def cell8948 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 34, 36], ![54, 78, 174, 414, 438], 6544985/10^8, 205823676/10^8⟩
theorem cell8948_ok : cell8948.linearCheck = true ∨ cell8948.check = true :=
  Or.inl (by decide +kernel)

def cell8949 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 37, 39], ![54, 78, 174, 450, 474], 6544985/10^8, 283191860/10^8⟩
theorem cell8949_ok : cell8949.linearCheck = true ∨ cell8949.check = true :=
  Or.inl (by decide +kernel)

def cell8950 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 38, 38], ![54, 78, 174, 462, 462], 6544985/10^8, 283526426/10^8⟩
theorem cell8950_ok : cell8950.linearCheck = true ∨ cell8950.check = true :=
  Or.inl (by decide +kernel)

def cell8951 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 38, 39], ![54, 78, 174, 462, 474], 6544985/10^8, 296169558/10^8⟩
theorem cell8951_ok : cell8951.linearCheck = true ∨ cell8951.check = true :=
  Or.inl (by decide +kernel)

def cell8952 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 38, 40], ![54, 78, 174, 462, 486], 6544985/10^8, 308333990/10^8⟩
theorem cell8952_ok : cell8952.linearCheck = true ∨ cell8952.check = true :=
  Or.inl (by decide +kernel)

def cell8953 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 38, 41], ![54, 78, 174, 462, 498], 6544985/10^8, 319877699/10^8⟩
theorem cell8953_ok : cell8953.linearCheck = true ∨ cell8953.check = true :=
  Or.inl (by decide +kernel)

def cell8954 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 39, 39], ![54, 78, 174, 474, 474], 6544985/10^8, 308849130/10^8⟩
theorem cell8954_ok : cell8954.linearCheck = true ∨ cell8954.check = true :=
  Or.inl (by decide +kernel)

def cell8955 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 39, 40], ![54, 78, 174, 474, 486], 6544985/10^8, 321061529/10^8⟩
theorem cell8955_ok : cell8955.linearCheck = true ∨ cell8955.check = true :=
  Or.inl (by decide +kernel)

def cell8956 : QuadraticCell :=
  ⟨48, ![4, 6, 14, 39, 41], ![54, 78, 174, 474, 498], 6544985/10^8, 332660403/10^8⟩
theorem cell8956_ok : cell8956.linearCheck = true ∨ cell8956.check = true :=
  Or.inl (by decide +kernel)

def cell8957 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 34, 36], ![54, 78, 186, 414, 438], 6544985/10^8, 193206056/10^8⟩
theorem cell8957_ok : cell8957.linearCheck = true ∨ cell8957.check = true :=
  Or.inl (by decide +kernel)

def cell8958 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 34, 37], ![54, 78, 186, 414, 450], 6544985/10^8, 206285507/10^8⟩
theorem cell8958_ok : cell8958.linearCheck = true ∨ cell8958.check = true :=
  Or.inl (by decide +kernel)

def cell8959 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 35, 36], ![54, 78, 186, 426, 438], 6544985/10^8, 205911660/10^8⟩
theorem cell8959_ok : cell8959.linearCheck = true ∨ cell8959.check = true :=
  Or.inl (by decide +kernel)

def cell8960 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 38, 39], ![54, 78, 186, 462, 474], 6544985/10^8, 283526426/10^8⟩
theorem cell8960_ok : cell8960.linearCheck = true ∨ cell8960.check = true :=
  Or.inl (by decide +kernel)

def cell8961 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 38, 40], ![54, 78, 186, 462, 486], 6544985/10^8, 295637275/10^8⟩
theorem cell8961_ok : cell8961.linearCheck = true ∨ cell8961.check = true :=
  Or.inl (by decide +kernel)

def cell8962 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 38, 41], ![54, 78, 186, 462, 498], 6544985/10^8, 307120085/10^8⟩
theorem cell8962_ok : cell8962.linearCheck = true ∨ cell8962.check = true :=
  Or.inl (by decide +kernel)

def cell8963 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 39, 39], ![54, 78, 186, 474, 474], 6544985/10^8, 296169558/10^8⟩
theorem cell8963_ok : cell8963.linearCheck = true ∨ cell8963.check = true :=
  Or.inl (by decide +kernel)

def cell8964 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 39, 40], ![54, 78, 186, 474, 486], 6544985/10^8, 308333990/10^8⟩
theorem cell8964_ok : cell8964.linearCheck = true ∨ cell8964.check = true :=
  Or.inl (by decide +kernel)

def cell8965 : QuadraticCell :=
  ⟨48, ![4, 6, 15, 39, 41], ![54, 78, 186, 474, 498], 6544985/10^8, 319877699/10^8⟩
theorem cell8965_ok : cell8965.linearCheck = true ∨ cell8965.check = true :=
  Or.inl (by decide +kernel)

def cell8966 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 36, 36], ![54, 78, 198, 438, 438], 6544985/10^8, 207100554/10^8⟩
theorem cell8966_ok : cell8966.linearCheck = true ∨ cell8966.check = true :=
  Or.inl (by decide +kernel)

def cell8967 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 37, 41], ![54, 78, 198, 450, 498], 6544985/10^8, 281910709/10^8⟩
theorem cell8967_ok : cell8967.linearCheck = true ∨ cell8967.check = true :=
  Or.inl (by decide +kernel)

def cell8968 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 38, 40], ![54, 78, 198, 462, 486], 6544985/10^8, 283526426/10^8⟩
theorem cell8968_ok : cell8968.linearCheck = true ∨ cell8968.check = true :=
  Or.inl (by decide +kernel)

def cell8969 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 38, 41], ![54, 78, 198, 462, 498], 6544985/10^8, 294905585/10^8⟩
theorem cell8969_ok : cell8969.linearCheck = true ∨ cell8969.check = true :=
  Or.inl (by decide +kernel)

def cell8970 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 39, 39], ![54, 78, 198, 474, 474], 6544985/10^8, 284086554/10^8⟩
theorem cell8970_ok : cell8970.linearCheck = true ∨ cell8970.check = true :=
  Or.inl (by decide +kernel)

def cell8971 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 39, 40], ![54, 78, 198, 474, 486], 6544985/10^8, 296169558/10^8⟩
theorem cell8971_ok : cell8971.linearCheck = true ∨ cell8971.check = true :=
  Or.inl (by decide +kernel)

def cell8972 : QuadraticCell :=
  ⟨48, ![4, 6, 16, 39, 41], ![54, 78, 198, 474, 498], 6544985/10^8, 307618306/10^8⟩
theorem cell8972_ok : cell8972.linearCheck = true ∨ cell8972.check = true :=
  Or.inl (by decide +kernel)

def cell8973 : QuadraticCell :=
  ⟨48, ![4, 6, 17, 36, 36], ![54, 78, 210, 438, 438], 6544985/10^8, 196330408/10^8⟩
theorem cell8973_ok : cell8973.linearCheck = true ∨ cell8973.check = true :=
  Or.inl (by decide +kernel)

def cell8974 : QuadraticCell :=
  ⟨48, ![4, 6, 17, 36, 37], ![54, 78, 210, 438, 450], 6544985/10^8, 209351540/10^8⟩
theorem cell8974_ok : cell8974.linearCheck = true ∨ cell8974.check = true :=
  Or.inl (by decide +kernel)

def cell8975 : QuadraticCell :=
  ⟨48, ![4, 6, 17, 38, 41], ![54, 78, 210, 462, 498], 6544985/10^8, 283526426/10^8⟩
theorem cell8975_ok : cell8975.linearCheck = true ∨ cell8975.check = true :=
  Or.inl (by decide +kernel)

def cell8976 : QuadraticCell :=
  ⟨48, ![4, 6, 17, 39, 40], ![54, 78, 210, 474, 486], 6544985/10^8, 284861365/10^8⟩
theorem cell8976_ok : cell8976.linearCheck = true ∨ cell8976.check = true :=
  Or.inl (by decide +kernel)

def cell8977 : QuadraticCell :=
  ⟨48, ![4, 6, 17, 39, 41], ![54, 78, 210, 474, 498], 6544985/10^8, 296169558/10^8⟩
theorem cell8977_ok : cell8977.linearCheck = true ∨ cell8977.check = true :=
  Or.inl (by decide +kernel)

def cell8978 : QuadraticCell :=
  ⟨48, ![4, 6, 18, 36, 36], ![54, 78, 222, 438, 438], 6544985/10^8, 187000617/10^8⟩
theorem cell8978_ok : cell8978.linearCheck = true ∨ cell8978.check = true :=
  Or.inl (by decide +kernel)

def cell8979 : QuadraticCell :=
  ⟨48, ![4, 6, 18, 36, 37], ![54, 78, 222, 438, 450], 6544985/10^8, 199950442/10^8⟩
theorem cell8979_ok : cell8979.linearCheck = true ∨ cell8979.check = true :=
  Or.inl (by decide +kernel)

def cell8980 : QuadraticCell :=
  ⟨48, ![4, 6, 18, 36, 38], ![54, 78, 222, 438, 462], 6544985/10^8, 212593172/10^8⟩
theorem cell8980_ok : cell8980.linearCheck = true ∨ cell8980.check = true :=
  Or.inr (by decide +kernel)

def cell8981 : QuadraticCell :=
  ⟨48, ![4, 6, 18, 37, 37], ![54, 78, 222, 450, 450], 6544985/10^8, 212916258/10^8⟩
theorem cell8981_ok : cell8981.linearCheck = true ∨ cell8981.check = true :=
  Or.inr (by decide +kernel)

def cell8982 : QuadraticCell :=
  ⟨48, ![4, 6, 19, 36, 36], ![54, 78, 234, 438, 438], 6544985/10^8, 179506650/10^8⟩
theorem cell8982_ok : cell8982.linearCheck = true ∨ cell8982.check = true :=
  Or.inl (by decide +kernel)

def cell8983 : QuadraticCell :=
  ⟨48, ![4, 6, 19, 36, 37], ![54, 78, 234, 438, 450], 6544985/10^8, 192332030/10^8⟩
theorem cell8983_ok : cell8983.linearCheck = true ∨ cell8983.check = true :=
  Or.inl (by decide +kernel)

def cell8984 : QuadraticCell :=
  ⟨48, ![4, 6, 19, 36, 38], ![54, 78, 234, 438, 462], 6544985/10^8, 204782317/10^8⟩
theorem cell8984_ok : cell8984.linearCheck = true ∨ cell8984.check = true :=
  Or.inl (by decide +kernel)

def cell8985 : QuadraticCell :=
  ⟨48, ![4, 6, 19, 36, 39], ![54, 78, 234, 438, 474], 6544985/10^8, 216727024/10^8⟩
theorem cell8985_ok : cell8985.linearCheck = true ∨ cell8985.check = true :=
  Or.inr (by decide +kernel)

def cell8986 : QuadraticCell :=
  ⟨48, ![4, 6, 19, 37, 37], ![54, 78, 234, 450, 450], 6544985/10^8, 205189639/10^8⟩
theorem cell8986_ok : cell8986.linearCheck = true ∨ cell8986.check = true :=
  Or.inl (by decide +kernel)

def cell8987 : QuadraticCell :=
  ⟨48, ![4, 6, 19, 37, 38], ![54, 78, 234, 450, 462], 6544985/10^8, 217683838/10^8⟩
theorem cell8987_ok : cell8987.linearCheck = true ∨ cell8987.check = true :=
  Or.inr (by decide +kernel)

def cell8988 : QuadraticCell :=
  ⟨48, ![4, 6, 20, 36, 38], ![54, 78, 246, 438, 462], 6544985/10^8, 199036947/10^8⟩
theorem cell8988_ok : cell8988.linearCheck = true ∨ cell8988.check = true :=
  Or.inl (by decide +kernel)

def cell8989 : QuadraticCell :=
  ⟨48, ![4, 6, 20, 36, 39], ![54, 78, 246, 438, 474], 6544985/10^8, 210663290/10^8⟩
theorem cell8989_ok : cell8989.linearCheck = true ∨ cell8989.check = true :=
  Or.inl (by decide +kernel)

def cell8990 : QuadraticCell :=
  ⟨48, ![4, 6, 20, 37, 38], ![54, 78, 246, 450, 462], 6544985/10^8, 211796696/10^8⟩
theorem cell8990_ok : cell8990.linearCheck = true ∨ cell8990.check = true :=
  Or.inl (by decide +kernel)

def cell8991 : QuadraticCell :=
  ⟨48, ![4, 6, 21, 36, 38], ![54, 78, 258, 438, 462], 6544985/10^8, 195640692/10^8⟩
theorem cell8991_ok : cell8991.linearCheck = true ∨ cell8991.check = true :=
  Or.inl (by decide +kernel)

def cell8992 : QuadraticCell :=
  ⟨48, ![4, 6, 21, 36, 39], ![54, 78, 258, 438, 474], 6544985/10^8, 206873440/10^8⟩
theorem cell8992_ok : cell8992.linearCheck = true ∨ cell8992.check = true :=
  Or.inl (by decide +kernel)

def cell8993 : QuadraticCell :=
  ⟨48, ![4, 6, 21, 37, 38], ![54, 78, 258, 450, 462], 6544985/10^8, 208197771/10^8⟩
theorem cell8993_ok : cell8993.linearCheck = true ∨ cell8993.check = true :=
  Or.inl (by decide +kernel)

def cell8994 : QuadraticCell :=
  ⟨48, ![4, 6, 21, 37, 39], ![54, 78, 258, 450, 474], 6544985/10^8, 219540877/10^8⟩
theorem cell8994_ok : cell8994.linearCheck = true ∨ cell8994.check = true :=
  Or.inr (by decide +kernel)

def cell8995 : QuadraticCell :=
  ⟨48, ![4, 6, 22, 36, 38], ![54, 78, 270, 438, 462], 6544985/10^8, 194775397/10^8⟩
theorem cell8995_ok : cell8995.linearCheck = true ∨ cell8995.check = true :=
  Or.inl (by decide +kernel)

def cell8996 : QuadraticCell :=
  ⟨48, ![4, 6, 22, 36, 39], ![54, 78, 270, 438, 474], 6544985/10^8, 205549200/10^8⟩
theorem cell8996_ok : cell8996.linearCheck = true ∨ cell8996.check = true :=
  Or.inl (by decide +kernel)

def cell8997 : QuadraticCell :=
  ⟨48, ![4, 6, 22, 37, 38], ![54, 78, 270, 450, 462], 6544985/10^8, 207068903/10^8⟩
theorem cell8997_ok : cell8997.linearCheck = true ∨ cell8997.check = true :=
  Or.inl (by decide +kernel)

def cell8998 : QuadraticCell :=
  ⟨48, ![4, 6, 22, 37, 39], ![54, 78, 270, 450, 474], 6544985/10^8, 217993335/10^8⟩
theorem cell8998_ok : cell8998.linearCheck = true ∨ cell8998.check = true :=
  Or.inr (by decide +kernel)

def cell8999 : QuadraticCell :=
  ⟨48, ![4, 6, 23, 36, 38], ![54, 78, 282, 438, 462], 6544985/10^8, 196489214/10^8⟩
theorem cell8999_ok : cell8999.linearCheck = true ∨ cell8999.check = true :=
  Or.inl (by decide +kernel)

def cell9000 : QuadraticCell :=
  ⟨48, ![4, 6, 23, 36, 39], ![54, 78, 282, 438, 474], 6544985/10^8, 206760554/10^8⟩
theorem cell9000_ok : cell9000.linearCheck = true ∨ cell9000.check = true :=
  Or.inl (by decide +kernel)

def cell9001 : QuadraticCell :=
  ⟨48, ![4, 6, 23, 37, 38], ![54, 78, 282, 450, 462], 6544985/10^8, 208469463/10^8⟩
theorem cell9001_ok : cell9001.linearCheck = true ∨ cell9001.check = true :=
  Or.inl (by decide +kernel)

def cell9002 : QuadraticCell :=
  ⟨48, ![4, 6, 23, 37, 39], ![54, 78, 282, 450, 474], 6544985/10^8, 218933729/10^8⟩
theorem cell9002_ok : cell9002.linearCheck = true ∨ cell9002.check = true :=
  Or.inr (by decide +kernel)

def cell9003 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 20, 22], ![54, 90, 90, 246, 270], 6544985/10^8, 304798651/10^8⟩
theorem cell9003_ok : cell9003.linearCheck = true ∨ cell9003.check = true :=
  Or.inl (by decide +kernel)

def cell9004 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 20, 23], ![54, 90, 90, 246, 282], 6544985/10^8, 292065447/10^8⟩
theorem cell9004_ok : cell9004.linearCheck = true ∨ cell9004.check = true :=
  Or.inl (by decide +kernel)

def cell9005 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 21, 22], ![54, 90, 90, 258, 270], 6544985/10^8, 291726770/10^8⟩
theorem cell9005_ok : cell9005.linearCheck = true ∨ cell9005.check = true :=
  Or.inl (by decide +kernel)

def cell9006 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 21, 23], ![54, 90, 90, 258, 282], 6544985/10^8, 278989357/10^8⟩
theorem cell9006_ok : cell9006.linearCheck = true ∨ cell9006.check = true :=
  Or.inl (by decide +kernel)

def cell9007 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 22, 22], ![54, 90, 90, 270, 270], 6544985/10^8, 278705984/10^8⟩
theorem cell9007_ok : cell9007.linearCheck = true ∨ cell9007.check = true :=
  Or.inl (by decide +kernel)

def cell9008 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 24, 25], ![54, 90, 90, 294, 306], 6544985/10^8, 218244287/10^8⟩
theorem cell9008_ok : cell9008.linearCheck = true ∨ cell9008.check = true :=
  Or.inr (by decide +kernel)

def cell9009 : QuadraticCell :=
  ⟨48, ![4, 7, 7, 25, 25], ![54, 90, 90, 306, 306], 6544985/10^8, 207490356/10^8⟩
theorem cell9009_ok : cell9009.linearCheck = true ∨ cell9009.check = true :=
  Or.inl (by decide +kernel)

def cell9010 : QuadraticCell :=
  ⟨48, ![4, 7, 8, 20, 22], ![54, 90, 102, 246, 270], 6544985/10^8, 307239668/10^8⟩
theorem cell9010_ok : cell9010.linearCheck = true ∨ cell9010.check = true :=
  Or.inl (by decide +kernel)

def cell9011 : QuadraticCell :=
  ⟨48, ![4, 7, 8, 20, 23], ![54, 90, 102, 246, 282], 6544985/10^8, 294389648/10^8⟩
theorem cell9011_ok : cell9011.linearCheck = true ∨ cell9011.check = true :=
  Or.inl (by decide +kernel)

def cell9012 : QuadraticCell :=
  ⟨48, ![4, 7, 8, 21, 22], ![54, 90, 102, 258, 270], 6544985/10^8, 294200335/10^8⟩
theorem cell9012_ok : cell9012.linearCheck = true ∨ cell9012.check = true :=
  Or.inl (by decide +kernel)

def cell9013 : QuadraticCell :=
  ⟨48, ![4, 7, 8, 21, 23], ![54, 90, 102, 258, 282], 6544985/10^8, 281342200/10^8⟩
theorem cell9013_ok : cell9013.linearCheck = true ∨ cell9013.check = true :=
  Or.inl (by decide +kernel)

def cell9014 : QuadraticCell :=
  ⟨48, ![4, 7, 8, 24, 25], ![54, 90, 102, 294, 306], 6544985/10^8, 219496898/10^8⟩
theorem cell9014_ok : cell9014.linearCheck = true ∨ cell9014.check = true :=
  Or.inr (by decide +kernel)

def cell9015 : QuadraticCell :=
  ⟨48, ![4, 7, 8, 25, 25], ![54, 90, 102, 306, 306], 6544985/10^8, 208308055/10^8⟩
theorem cell9015_ok : cell9015.linearCheck = true ∨ cell9015.check = true :=
  Or.inl (by decide +kernel)

def cell9016 : QuadraticCell :=
  ⟨48, ![4, 7, 9, 20, 22], ![54, 90, 114, 246, 270], 6544985/10^8, 308531665/10^8⟩
theorem cell9016_ok : cell9016.linearCheck = true ∨ cell9016.check = true :=
  Or.inl (by decide +kernel)

def cell9017 : QuadraticCell :=
  ⟨48, ![4, 7, 9, 20, 23], ![54, 90, 114, 246, 282], 6544985/10^8, 295588007/10^8⟩
theorem cell9017_ok : cell9017.linearCheck = true ∨ cell9017.check = true :=
  Or.inl (by decide +kernel)

def cell9018 : QuadraticCell :=
  ⟨48, ![4, 7, 9, 21, 22], ![54, 90, 114, 258, 270], 6544985/10^8, 295549339/10^8⟩
theorem cell9018_ok : cell9018.linearCheck = true ∨ cell9018.check = true :=
  Or.inl (by decide +kernel)

def cell9019 : QuadraticCell :=
  ⟨48, ![4, 7, 9, 21, 23], ![54, 90, 114, 258, 282], 6544985/10^8, 282595893/10^8⟩
theorem cell9019_ok : cell9019.linearCheck = true ∨ cell9019.check = true :=
  Or.inl (by decide +kernel)

def cell9020 : QuadraticCell :=
  ⟨48, ![4, 7, 9, 24, 25], ![54, 90, 114, 294, 306], 6544985/10^8, 219817292/10^8⟩
theorem cell9020_ok : cell9020.linearCheck = true ∨ cell9020.check = true :=
  Or.inr (by decide +kernel)

def cell9021 : QuadraticCell :=
  ⟨48, ![4, 7, 9, 25, 25], ![54, 90, 114, 306, 306], 6544985/10^8, 208235195/10^8⟩
theorem cell9021_ok : cell9021.linearCheck = true ∨ cell9021.check = true :=
  Or.inl (by decide +kernel)

def cell9022 : QuadraticCell :=
  ⟨48, ![4, 7, 12, 36, 39], ![54, 90, 150, 438, 474], 6544985/10^8, 287147414/10^8⟩
theorem cell9022_ok : cell9022.linearCheck = true ∨ cell9022.check = true :=
  Or.inl (by decide +kernel)

def cell9023 : QuadraticCell :=
  ⟨48, ![4, 7, 12, 37, 38], ![54, 90, 150, 450, 462], 6544985/10^8, 287475316/10^8⟩
theorem cell9023_ok : cell9023.linearCheck = true ∨ cell9023.check = true :=
  Or.inl (by decide +kernel)

def cell9024 : QuadraticCell :=
  ⟨48, ![4, 7, 12, 37, 39], ![54, 90, 150, 450, 474], 6544985/10^8, 300217708/10^8⟩
theorem cell9024_ok : cell9024.linearCheck = true ∨ cell9024.check = true :=
  Or.inl (by decide +kernel)

def cell9025 : QuadraticCell :=
  ⟨48, ![4, 7, 13, 34, 36], ![54, 90, 162, 414, 438], 6544985/10^8, 209866332/10^8⟩
theorem cell9025_ok : cell9025.linearCheck = true ∨ cell9025.check = true :=
  Or.inl (by decide +kernel)

def cell9026 : QuadraticCell :=
  ⟨48, ![4, 7, 13, 37, 39], ![54, 90, 162, 450, 474], 6544985/10^8, 287147414/10^8⟩
theorem cell9026_ok : cell9026.linearCheck = true ∨ cell9026.check = true :=
  Or.inl (by decide +kernel)

def cell9027 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 34, 36], ![54, 90, 174, 414, 438], 6544985/10^8, 196825208/10^8⟩
theorem cell9027_ok : cell9027.linearCheck = true ∨ cell9027.check = true :=
  Or.inl (by decide +kernel)

def cell9028 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 34, 37], ![54, 90, 174, 414, 450], 6544985/10^8, 209890120/10^8⟩
theorem cell9028_ok : cell9028.linearCheck = true ∨ cell9028.check = true :=
  Or.inl (by decide +kernel)

def cell9029 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 35, 36], ![54, 90, 174, 426, 438], 6544985/10^8, 209311237/10^8⟩
theorem cell9029_ok : cell9029.linearCheck = true ∨ cell9029.check = true :=
  Or.inl (by decide +kernel)

def cell9030 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 38, 39], ![54, 90, 174, 462, 474], 6544985/10^8, 287147414/10^8⟩
theorem cell9030_ok : cell9030.linearCheck = true ∨ cell9030.check = true :=
  Or.inl (by decide +kernel)

def cell9031 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 38, 40], ![54, 90, 174, 462, 486], 6544985/10^8, 299459719/10^8⟩
theorem cell9031_ok : cell9031.linearCheck = true ∨ cell9031.check = true :=
  Or.inl (by decide +kernel)

def cell9032 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 38, 41], ![54, 90, 174, 462, 498], 6544985/10^8, 311190371/10^8⟩
theorem cell9032_ok : cell9032.linearCheck = true ∨ cell9032.check = true :=
  Or.inl (by decide +kernel)

def cell9033 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 39, 39], ![54, 90, 174, 474, 474], 6544985/10^8, 299923178/10^8⟩
theorem cell9033_ok : cell9033.linearCheck = true ∨ cell9033.check = true :=
  Or.inl (by decide +kernel)

def cell9034 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 39, 40], ![54, 90, 174, 474, 486], 6544985/10^8, 312275002/10^8⟩
theorem cell9034_ok : cell9034.linearCheck = true ∨ cell9034.check = true :=
  Or.inl (by decide +kernel)

def cell9035 : QuadraticCell :=
  ⟨48, ![4, 7, 14, 39, 41], ![54, 90, 174, 474, 498], 6544985/10^8, 324051764/10^8⟩
theorem cell9035_ok : cell9035.linearCheck = true ∨ cell9035.check = true :=
  Or.inl (by decide +kernel)

def cell9036 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 34, 36], ![54, 90, 186, 414, 438], 6544985/10^8, 184055589/10^8⟩
theorem cell9036_ok : cell9036.linearCheck = true ∨ cell9036.check = true :=
  Or.inl (by decide +kernel)

def cell9037 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 34, 37], ![54, 90, 186, 414, 450], 6544985/10^8, 197128421/10^8⟩
theorem cell9037_ok : cell9037.linearCheck = true ∨ cell9037.check = true :=
  Or.inl (by decide +kernel)

def cell9038 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 34, 38], ![54, 90, 186, 414, 462], 6544985/10^8, 210150729/10^8⟩
theorem cell9038_ok : cell9038.linearCheck = true ∨ cell9038.check = true :=
  Or.inl (by decide +kernel)

def cell9039 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 35, 36], ![54, 90, 186, 426, 438], 6544985/10^8, 196598913/10^8⟩
theorem cell9039_ok : cell9039.linearCheck = true ∨ cell9039.check = true :=
  Or.inl (by decide +kernel)

def cell9040 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 35, 37], ![54, 90, 186, 426, 450], 6544985/10^8, 209677925/10^8⟩
theorem cell9040_ok : cell9040.linearCheck = true ∨ cell9040.check = true :=
  Or.inl (by decide +kernel)

def cell9041 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 36, 36], ![54, 90, 186, 438, 438], 6544985/10^8, 209547006/10^8⟩
theorem cell9041_ok : cell9041.linearCheck = true ∨ cell9041.check = true :=
  Or.inl (by decide +kernel)

def cell9042 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 38, 40], ![54, 90, 186, 462, 486], 6544985/10^8, 286668407/10^8⟩
theorem cell9042_ok : cell9042.linearCheck = true ∨ cell9042.check = true :=
  Or.inl (by decide +kernel)

def cell9043 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 38, 41], ![54, 90, 186, 462, 498], 6544985/10^8, 298348042/10^8⟩
theorem cell9043_ok : cell9043.linearCheck = true ∨ cell9043.check = true :=
  Or.inl (by decide +kernel)

def cell9044 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 39, 39], ![54, 90, 186, 474, 474], 6544985/10^8, 287147414/10^8⟩
theorem cell9044_ok : cell9044.linearCheck = true ∨ cell9044.check = true :=
  Or.inl (by decide +kernel)

def cell9045 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 39, 40], ![54, 90, 186, 474, 486], 6544985/10^8, 299459719/10^8⟩
theorem cell9045_ok : cell9045.linearCheck = true ∨ cell9045.check = true :=
  Or.inl (by decide +kernel)

def cell9046 : QuadraticCell :=
  ⟨48, ![4, 7, 15, 39, 41], ![54, 90, 186, 474, 498], 6544985/10^8, 311190371/10^8⟩
theorem cell9046_ok : cell9046.linearCheck = true ∨ cell9046.check = true :=
  Or.inl (by decide +kernel)

def cell9047 : QuadraticCell :=
  ⟨48, ![4, 7, 16, 36, 36], ![54, 90, 198, 438, 438], 6544985/10^8, 197488296/10^8⟩
theorem cell9047_ok : cell9047.linearCheck = true ∨ cell9047.check = true :=
  Or.inl (by decide +kernel)

def cell9048 : QuadraticCell :=
  ⟨48, ![4, 7, 16, 36, 37], ![54, 90, 198, 438, 450], 6544985/10^8, 210566968/10^8⟩
theorem cell9048_ok : cell9048.linearCheck = true ∨ cell9048.check = true :=
  Or.inl (by decide +kernel)

def cell9049 : QuadraticCell :=
  ⟨48, ![4, 7, 16, 38, 41], ![54, 90, 198, 462, 498], 6544985/10^8, 285987881/10^8⟩
theorem cell9049_ok : cell9049.linearCheck = true ∨ cell9049.check = true :=
  Or.inl (by decide +kernel)

def cell9050 : QuadraticCell :=
  ⟨48, ![4, 7, 16, 39, 40], ![54, 90, 198, 474, 486], 6544985/10^8, 287147414/10^8⟩
theorem cell9050_ok : cell9050.linearCheck = true ∨ cell9050.check = true :=
  Or.inl (by decide +kernel)

def cell9051 : QuadraticCell :=
  ⟨48, ![4, 7, 16, 39, 41], ![54, 90, 198, 474, 498], 6544985/10^8, 298793713/10^8⟩
theorem cell9051_ok : cell9051.linearCheck = true ∨ cell9051.check = true :=
  Or.inl (by decide +kernel)

def cell9052 : QuadraticCell :=
  ⟨48, ![4, 7, 17, 36, 36], ![54, 90, 210, 438, 438], 6544985/10^8, 186400607/10^8⟩
theorem cell9052_ok : cell9052.linearCheck = true ∨ cell9052.check = true :=
  Or.inl (by decide +kernel)

def cell9053 : QuadraticCell :=
  ⟨48, ![4, 7, 17, 36, 37], ![54, 90, 210, 438, 450], 6544985/10^8, 199463401/10^8⟩
theorem cell9053_ok : cell9053.linearCheck = true ∨ cell9053.check = true :=
  Or.inl (by decide +kernel)

def cell9054 : QuadraticCell :=
  ⟨48, ![4, 7, 17, 36, 38], ![54, 90, 210, 438, 462], 6544985/10^8, 212342560/10^8⟩
theorem cell9054_ok : cell9054.linearCheck = true ∨ cell9054.check = true :=
  Or.inr (by decide +kernel)

def cell9055 : QuadraticCell :=
  ⟨48, ![4, 7, 17, 37, 37], ![54, 90, 210, 450, 450], 6544985/10^8, 212528389/10^8⟩
theorem cell9055_ok : cell9055.linearCheck = true ∨ cell9055.check = true :=
  Or.inr (by decide +kernel)

def cell9056 : QuadraticCell :=
  ⟨48, ![4, 7, 17, 39, 40], ![54, 90, 210, 474, 486], 6544985/10^8, 275629819/10^8⟩
theorem cell9056_ok : cell9056.linearCheck = true ∨ cell9056.check = true :=
  Or.inr (by decide +kernel)

def cell9057 : QuadraticCell :=
  ⟨48, ![4, 7, 17, 39, 41], ![54, 90, 210, 474, 498], 6544985/10^8, 287147414/10^8⟩
theorem cell9057_ok : cell9057.linearCheck = true ∨ cell9057.check = true :=
  Or.inl (by decide +kernel)

def cell9058 : QuadraticCell :=
  ⟨48, ![4, 7, 18, 36, 36], ![54, 90, 222, 438, 438], 6544985/10^8, 176673299/10^8⟩
theorem cell9058_ok : cell9058.linearCheck = true ∨ cell9058.check = true :=
  Or.inl (by decide +kernel)

def cell9059 : QuadraticCell :=
  ⟨48, ![4, 7, 18, 36, 37], ![54, 90, 222, 438, 450], 6544985/10^8, 189690345/10^8⟩
theorem cell9059_ok : cell9059.linearCheck = true ∨ cell9059.check = true :=
  Or.inl (by decide +kernel)

def cell9060 : QuadraticCell :=
  ⟨48, ![4, 7, 18, 36, 38], ![54, 90, 222, 438, 462], 6544985/10^8, 202459336/10^8⟩
theorem cell9060_ok : cell9060.linearCheck = true ∨ cell9060.check = true :=
  Or.inl (by decide +kernel)

def cell9061 : QuadraticCell :=
  ⟨48, ![4, 7, 18, 36, 39], ![54, 90, 222, 438, 474], 6544985/10^8, 214825148/10^8⟩
theorem cell9061_ok : cell9061.linearCheck = true ∨ cell9061.check = true :=
  Or.inr (by decide +kernel)

def cell9062 : QuadraticCell :=
  ⟨48, ![4, 7, 18, 37, 37], ![54, 90, 222, 450, 450], 6544985/10^8, 202715576/10^8⟩
theorem cell9062_ok : cell9062.linearCheck = true ∨ cell9062.check = true :=
  Or.inl (by decide +kernel)

def cell9063 : QuadraticCell :=
  ⟨48, ![4, 7, 18, 37, 38], ![54, 90, 222, 450, 462], 6544985/10^8, 215499974/10^8⟩
theorem cell9063_ok : cell9063.linearCheck = true ∨ cell9063.check = true :=
  Or.inr (by decide +kernel)

def cell9064 : QuadraticCell :=
  ⟨48, ![4, 7, 19, 36, 36], ![54, 90, 234, 438, 438], 6544985/10^8, 168721253/10^8⟩
theorem cell9064_ok : cell9064.linearCheck = true ∨ cell9064.check = true :=
  Or.inl (by decide +kernel)

def cell9065 : QuadraticCell :=
  ⟨48, ![4, 7, 19, 36, 37], ![54, 90, 234, 438, 450], 6544985/10^8, 181642114/10^8⟩
theorem cell9065_ok : cell9065.linearCheck = true ∨ cell9065.check = true :=
  Or.inl (by decide +kernel)

def cell9066 : QuadraticCell :=
  ⟨48, ![4, 7, 19, 36, 38], ![54, 90, 234, 438, 462], 6544985/10^8, 194241406/10^8⟩
theorem cell9066_ok : cell9066.linearCheck = true ∨ cell9066.check = true :=
  Or.inl (by decide +kernel)

def cell9067 : QuadraticCell :=
  ⟨48, ![4, 7, 19, 36, 39], ![54, 90, 234, 438, 474], 6544985/10^8, 206381749/10^8⟩
theorem cell9067_ok : cell9067.linearCheck = true ∨ cell9067.check = true :=
  Or.inl (by decide +kernel)

def cell9068 : QuadraticCell :=
  ⟨48, ![4, 7, 19, 37, 37], ![54, 90, 234, 450, 450], 6544985/10^8, 194584325/10^8⟩
theorem cell9068_ok : cell9068.linearCheck = true ∨ cell9068.check = true :=
  Or.inl (by decide +kernel)

def cell9069 : QuadraticCell :=
  ⟨48, ![4, 7, 19, 37, 38], ![54, 90, 234, 450, 462], 6544985/10^8, 207215356/10^8⟩
theorem cell9069_ok : cell9069.linearCheck = true ∨ cell9069.check = true :=
  Or.inl (by decide +kernel)

def cell9070 : QuadraticCell :=
  ⟨48, ![4, 7, 20, 36, 38], ![54, 90, 246, 438, 462], 6544985/10^8, 188055751/10^8⟩
theorem cell9070_ok : cell9070.linearCheck = true ∨ cell9070.check = true :=
  Or.inl (by decide +kernel)

def cell9071 : QuadraticCell :=
  ⟨48, ![4, 7, 20, 36, 39], ![54, 90, 246, 438, 474], 6544985/10^8, 199892918/10^8⟩
theorem cell9071_ok : cell9071.linearCheck = true ∨ cell9071.check = true :=
  Or.inl (by decide +kernel)

def cell9072 : QuadraticCell :=
  ⟨48, ![4, 7, 20, 37, 38], ![54, 90, 246, 450, 462], 6544985/10^8, 200910737/10^8⟩
theorem cell9072_ok : cell9072.linearCheck = true ∨ cell9072.check = true :=
  Or.inl (by decide +kernel)

def cell9073 : QuadraticCell :=
  ⟨48, ![4, 7, 20, 37, 39], ![54, 90, 246, 450, 474], 6544985/10^8, 212809497/10^8⟩
theorem cell9073_ok : cell9073.linearCheck = true ∨ cell9073.check = true :=
  Or.inr (by decide +kernel)

def cell9074 : QuadraticCell :=
  ⟨48, ![4, 7, 21, 36, 38], ![54, 90, 258, 438, 462], 6544985/10^8, 184217183/10^8⟩
theorem cell9074_ok : cell9074.linearCheck = true ∨ cell9074.check = true :=
  Or.inl (by decide +kernel)

def cell9075 : QuadraticCell :=
  ⟨48, ![4, 7, 21, 36, 39], ![54, 90, 258, 438, 474], 6544985/10^8, 195668617/10^8⟩
theorem cell9075_ok : cell9075.linearCheck = true ∨ cell9075.check = true :=
  Or.inl (by decide +kernel)

def cell9076 : QuadraticCell :=
  ⟨48, ![4, 7, 21, 37, 38], ![54, 90, 258, 450, 462], 6544985/10^8, 196888360/10^8⟩
theorem cell9076_ok : cell9076.linearCheck = true ∨ cell9076.check = true :=
  Or.inl (by decide +kernel)

def cell9077 : QuadraticCell :=
  ⟨48, ![4, 7, 21, 37, 39], ![54, 90, 258, 450, 474], 6544985/10^8, 208436581/10^8⟩
theorem cell9077_ok : cell9077.linearCheck = true ∨ cell9077.check = true :=
  Or.inl (by decide +kernel)

def cell9078 : QuadraticCell :=
  ⟨48, ![4, 7, 22, 36, 38], ![54, 90, 270, 438, 462], 6544985/10^8, 182940398/10^8⟩
theorem cell9078_ok : cell9078.linearCheck = true ∨ cell9078.check = true :=
  Or.inl (by decide +kernel)

def cell9079 : QuadraticCell :=
  ⟨48, ![4, 7, 22, 36, 39], ![54, 90, 270, 438, 474], 6544985/10^8, 193930670/10^8⟩
theorem cell9079_ok : cell9079.linearCheck = true ∨ cell9079.check = true :=
  Or.inl (by decide +kernel)

def cell9080 : QuadraticCell :=
  ⟨48, ![4, 7, 22, 37, 38], ![54, 90, 270, 450, 462], 6544985/10^8, 195359383/10^8⟩
theorem cell9080_ok : cell9080.linearCheck = true ∨ cell9080.check = true :=
  Or.inl (by decide +kernel)

def cell9081 : QuadraticCell :=
  ⟨48, ![4, 7, 22, 37, 39], ![54, 90, 270, 450, 474], 6544985/10^8, 206489102/10^8⟩
theorem cell9081_ok : cell9081.linearCheck = true ∨ cell9081.check = true :=
  Or.inl (by decide +kernel)

def cell9082 : QuadraticCell :=
  ⟨48, ![4, 7, 23, 36, 38], ![54, 90, 282, 438, 462], 6544985/10^8, 184300413/10^8⟩
theorem cell9082_ok : cell9082.linearCheck = true ∨ cell9082.check = true :=
  Or.inl (by decide +kernel)

def cell9083 : QuadraticCell :=
  ⟨48, ![4, 7, 23, 36, 39], ![54, 90, 282, 438, 474], 6544985/10^8, 194775396/10^8⟩
theorem cell9083_ok : cell9083.linearCheck = true ∨ cell9083.check = true :=
  Or.inl (by decide +kernel)

def cell9084 : QuadraticCell :=
  ⟨48, ![4, 7, 23, 37, 38], ![54, 90, 282, 450, 462], 6544985/10^8, 196408178/10^8⟩
theorem cell9084_ok : cell9084.linearCheck = true ∨ cell9084.check = true :=
  Or.inl (by decide +kernel)

def cell9085 : QuadraticCell :=
  ⟨48, ![4, 7, 23, 37, 39], ![54, 90, 282, 450, 474], 6544985/10^8, 207068902/10^8⟩
theorem cell9085_ok : cell9085.linearCheck = true ∨ cell9085.check = true :=
  Or.inl (by decide +kernel)

def cell9086 : QuadraticCell :=
  ⟨48, ![4, 8, 8, 22, 22], ![54, 102, 102, 270, 270], 6544985/10^8, 284149168/10^8⟩
theorem cell9086_ok : cell9086.linearCheck = true ∨ cell9086.check = true :=
  Or.inl (by decide +kernel)

def cell9087 : QuadraticCell :=
  ⟨48, ![4, 8, 8, 22, 23], ![54, 102, 102, 270, 282], 6544985/10^8, 271198576/10^8⟩
theorem cell9087_ok : cell9087.linearCheck = true ∨ cell9087.check = true :=
  Or.inr (by decide +kernel)

def cell9088 : QuadraticCell :=
  ⟨48, ![4, 8, 8, 24, 25], ![54, 102, 102, 294, 306], 6544985/10^8, 221516169/10^8⟩
theorem cell9088_ok : cell9088.linearCheck = true ∨ cell9088.check = true :=
  Or.inr (by decide +kernel)

def cell9089 : QuadraticCell :=
  ⟨48, ![4, 8, 8, 25, 25], ![54, 102, 102, 306, 306], 6544985/10^8, 209939156/10^8⟩
theorem cell9089_ok : cell9089.linearCheck = true ∨ cell9089.check = true :=
  Or.inl (by decide +kernel)

def cell9090 : QuadraticCell :=
  ⟨48, ![4, 8, 9, 22, 22], ![54, 102, 114, 270, 270], 6544985/10^8, 286061069/10^8⟩
theorem cell9090_ok : cell9090.linearCheck = true ∨ cell9090.check = true :=
  Or.inl (by decide +kernel)

def cell9091 : QuadraticCell :=
  ⟨48, ![4, 8, 9, 22, 23], ![54, 102, 114, 270, 282], 6544985/10^8, 273038979/10^8⟩
theorem cell9091_ok : cell9091.linearCheck = true ∨ cell9091.check = true :=
  Or.inr (by decide +kernel)

def cell9092 : QuadraticCell :=
  ⟨48, ![4, 8, 9, 24, 25], ![54, 102, 114, 294, 306], 6544985/10^8, 222597046/10^8⟩
theorem cell9092_ok : cell9092.linearCheck = true ∨ cell9092.check = true :=
  Or.inr (by decide +kernel)

def cell9093 : QuadraticCell :=
  ⟨48, ![4, 8, 9, 25, 25], ![54, 102, 114, 306, 306], 6544985/10^8, 210673629/10^8⟩
theorem cell9093_ok : cell9093.linearCheck = true ∨ cell9093.check = true :=
  Or.inl (by decide +kernel)

def cell9094 : QuadraticCell :=
  ⟨48, ![4, 8, 14, 34, 36], ![54, 102, 174, 414, 438], 6544985/10^8, 187056112/10^8⟩
theorem cell9094_ok : cell9094.linearCheck = true ∨ cell9094.check = true :=
  Or.inl (by decide +kernel)

def cell9095 : QuadraticCell :=
  ⟨48, ![4, 8, 14, 34, 37], ![54, 102, 174, 414, 450], 6544985/10^8, 200080481/10^8⟩
theorem cell9095_ok : cell9095.linearCheck = true ∨ cell9095.check = true :=
  Or.inl (by decide +kernel)

def cell9096 : QuadraticCell :=
  ⟨48, ![4, 8, 14, 35, 36], ![54, 102, 174, 426, 438], 6544985/10^8, 199361140/10^8⟩
theorem cell9096_ok : cell9096.linearCheck = true ∨ cell9096.check = true :=
  Or.inl (by decide +kernel)

def cell9097 : QuadraticCell :=
  ⟨48, ![4, 8, 14, 35, 37], ![54, 102, 174, 426, 450], 6544985/10^8, 212409084/10^8⟩
theorem cell9097_ok : cell9097.linearCheck = true ∨ cell9097.check = true :=
  Or.inr (by decide +kernel)

def cell9098 : QuadraticCell :=
  ⟨48, ![4, 8, 14, 36, 36], ![54, 102, 174, 438, 438], 6544985/10^8, 212187364/10^8⟩
theorem cell9098_ok : cell9098.linearCheck = true ∨ cell9098.check = true :=
  Or.inl (by decide +kernel)

def cell9099 : QuadraticCell :=
  ⟨48, ![4, 8, 15, 34, 36], ![54, 102, 186, 414, 438], 6544985/10^8, 174168332/10^8⟩
theorem cell9099_ok : cell9099.linearCheck = true ∨ cell9099.check = true :=
  Or.inl (by decide +kernel)

def cell9100 : QuadraticCell :=
  ⟨48, ![4, 8, 15, 34, 37], ![54, 102, 186, 414, 450], 6544985/10^8, 187206497/10^8⟩
theorem cell9100_ok : cell9100.linearCheck = true ∨ cell9100.check = true :=
  Or.inl (by decide +kernel)

def cell9101 : QuadraticCell :=
  ⟨48, ![4, 8, 15, 35, 36], ![54, 102, 186, 426, 438], 6544985/10^8, 186529151/10^8⟩
theorem cell9101_ok : cell9101.linearCheck = true ∨ cell9101.check = true :=
  Or.inl (by decide +kernel)

def cell9102 : QuadraticCell :=
  ⟨48, ![4, 8, 15, 35, 37], ![54, 102, 186, 426, 450], 6544985/10^8, 199587910/10^8⟩
theorem cell9102_ok : cell9102.linearCheck = true ∨ cell9102.check = true :=
  Or.inl (by decide +kernel)

def cell9103 : QuadraticCell :=
  ⟨48, ![4, 8, 15, 36, 36], ![54, 102, 186, 438, 438], 6544985/10^8, 199388015/10^8⟩
theorem cell9103_ok : cell9103.linearCheck = true ∨ cell9103.check = true :=
  Or.inl (by decide +kernel)

def cell9104 : QuadraticCell :=
  ⟨48, ![4, 8, 15, 36, 37], ![54, 102, 186, 438, 450], 6544985/10^8, 212454862/10^8⟩
theorem cell9104_ok : cell9104.linearCheck = true ∨ cell9104.check = true :=
  Or.inr (by decide +kernel)

def cell9105 : QuadraticCell :=
  ⟨48, ![4, 8, 16, 36, 36], ![54, 102, 198, 438, 438], 6544985/10^8, 187131939/10^8⟩
theorem cell9105_ok : cell9105.linearCheck = true ∨ cell9105.check = true :=
  Or.inl (by decide +kernel)

def cell9106 : QuadraticCell :=
  ⟨48, ![4, 8, 16, 36, 37], ![54, 102, 198, 438, 450], 6544985/10^8, 200209125/10^8⟩
theorem cell9106_ok : cell9106.linearCheck = true ∨ cell9106.check = true :=
  Or.inl (by decide +kernel)

def cell9107 : QuadraticCell :=
  ⟨48, ![4, 8, 16, 36, 38], ![54, 102, 198, 438, 462], 6544985/10^8, 213217235/10^8⟩
theorem cell9107_ok : cell9107.linearCheck = true ∨ cell9107.check = true :=
  Or.inr (by decide +kernel)

def cell9108 : QuadraticCell :=
  ⟨48, ![4, 8, 16, 37, 37], ![54, 102, 198, 450, 450], 6544985/10^8, 213286732/10^8⟩
theorem cell9108_ok : cell9108.linearCheck = true ∨ cell9108.check = true :=
  Or.inr (by decide +kernel)

def cell9109 : QuadraticCell :=
  ⟨48, ![4, 8, 17, 36, 36], ![54, 102, 210, 438, 438], 6544985/10^8, 175763699/10^8⟩
theorem cell9109_ok : cell9109.linearCheck = true ∨ cell9109.check = true :=
  Or.inl (by decide +kernel)

def cell9110 : QuadraticCell :=
  ⟨48, ![4, 8, 17, 36, 37], ![54, 102, 210, 438, 450], 6544985/10^8, 188843455/10^8⟩
theorem cell9110_ok : cell9110.linearCheck = true ∨ cell9110.check = true :=
  Or.inl (by decide +kernel)

def cell9111 : QuadraticCell :=
  ⟨48, ![4, 8, 17, 36, 38], ![54, 102, 210, 438, 462], 6544985/10^8, 201800865/10^8⟩
theorem cell9111_ok : cell9111.linearCheck = true ∨ cell9111.check = true :=
  Or.inl (by decide +kernel)

def cell9112 : QuadraticCell :=
  ⟨48, ![4, 8, 17, 36, 39], ![54, 102, 210, 438, 474], 6544985/10^8, 214456256/10^8⟩
theorem cell9112_ok : cell9112.linearCheck = true ∨ cell9112.check = true :=
  Or.inr (by decide +kernel)

def cell9113 : QuadraticCell :=
  ⟨48, ![4, 8, 17, 37, 37], ![54, 102, 210, 450, 450], 6544985/10^8, 201923323/10^8⟩
theorem cell9113_ok : cell9113.linearCheck = true ∨ cell9113.check = true :=
  Or.inl (by decide +kernel)

def cell9114 : QuadraticCell :=
  ⟨48, ![4, 8, 17, 37, 38], ![54, 102, 210, 450, 462], 6544985/10^8, 214881467/10^8⟩
theorem cell9114_ok : cell9114.linearCheck = true ∨ cell9114.check = true :=
  Or.inr (by decide +kernel)

def cell9115 : QuadraticCell :=
  ⟨48, ![4, 8, 18, 18, 38], ![54, 102, 222, 222, 462], 6544985/10^8, 212582546/10^8⟩
theorem cell9115_ok : cell9115.linearCheck = true ∨ cell9115.check = true :=
  Or.inr (by decide +kernel)

def cell9116 : QuadraticCell :=
  ⟨48, ![4, 8, 18, 19, 38], ![54, 102, 222, 234, 462], 6544985/10^8, 199594429/10^8⟩
theorem cell9116_ok : cell9116.linearCheck = true ∨ cell9116.check = true :=
  Or.inl (by decide +kernel)

def cell9117 : QuadraticCell :=
  ⟨48, ![4, 8, 18, 19, 39], ![54, 102, 222, 234, 474], 6544985/10^8, 210183636/10^8⟩
theorem cell9117_ok : cell9117.linearCheck = true ∨ cell9117.check = true :=
  Or.inl (by decide +kernel)

def cell9118 : QuadraticCell :=
  ⟨48, ![4, 8, 18, 20, 40], ![54, 102, 222, 246, 486], 6544985/10^8, 208835629/10^8⟩
theorem cell9118_ok : cell9118.linearCheck = true ∨ cell9118.check = true :=
  Or.inl (by decide +kernel)

def cell9119 : QuadraticCell :=
  ⟨48, ![4, 8, 18, 21, 40], ![54, 102, 222, 258, 486], 6544985/10^8, 196055949/10^8⟩
theorem cell9119_ok : cell9119.linearCheck = true ∨ cell9119.check = true :=
  Or.inl (by decide +kernel)

def cell9120 : QuadraticCell :=
  ⟨48, ![4, 8, 18, 21, 41], ![54, 102, 222, 258, 498], 6544985/10^8, 208582070/10^8⟩
theorem cell9120_ok : cell9120.linearCheck = true ∨ cell9120.check = true :=
  Or.inl (by decide +kernel)

def cell9121 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 19, 38], ![54, 102, 234, 234, 462], 6544985/10^8, 186619236/10^8⟩
theorem cell9121_ok : cell9121.linearCheck = true ∨ cell9121.check = true :=
  Or.inl (by decide +kernel)

def cell9122 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 19, 39], ![54, 102, 234, 234, 474], 6544985/10^8, 197153760/10^8⟩
theorem cell9122_ok : cell9122.linearCheck = true ∨ cell9122.check = true :=
  Or.inl (by decide +kernel)

def cell9123 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 19, 40], ![54, 102, 234, 234, 486], 6544985/10^8, 208822468/10^8⟩
theorem cell9123_ok : cell9123.linearCheck = true ∨ cell9123.check = true :=
  Or.inl (by decide +kernel)

def cell9124 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 20, 40], ![54, 102, 234, 246, 486], 6544985/10^8, 195775089/10^8⟩
theorem cell9124_ok : cell9124.linearCheck = true ∨ cell9124.check = true :=
  Or.inl (by decide +kernel)

def cell9125 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 20, 41], ![54, 102, 234, 246, 498], 6544985/10^8, 208236029/10^8⟩
theorem cell9125_ok : cell9125.linearCheck = true ∨ cell9125.check = true :=
  Or.inl (by decide +kernel)

def cell9126 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 21, 40], ![54, 102, 234, 258, 486], 6544985/10^8, 182986464/10^8⟩
theorem cell9126_ok : cell9126.linearCheck = true ∨ cell9126.check = true :=
  Or.inl (by decide +kernel)

def cell9127 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 21, 41], ![54, 102, 234, 258, 498], 6544985/10^8, 195504592/10^8⟩
theorem cell9127_ok : cell9127.linearCheck = true ∨ cell9127.check = true :=
  Or.inl (by decide +kernel)

def cell9128 : QuadraticCell :=
  ⟨48, ![4, 8, 19, 38, 38], ![54, 102, 234, 462, 462], 6544985/10^8, 208828996/10^8⟩
theorem cell9128_ok : cell9128.linearCheck = true ∨ cell9128.check = true :=
  Or.inl (by decide +kernel)

def cell9129 : QuadraticCell :=
  ⟨48, ![4, 8, 20, 38, 38], ![54, 102, 246, 462, 462], 6544985/10^8, 201976469/10^8⟩
theorem cell9129_ok : cell9129.linearCheck = true ∨ cell9129.check = true :=
  Or.inl (by decide +kernel)

def cell9130 : QuadraticCell :=
  ⟨48, ![4, 8, 20, 38, 39], ![54, 102, 246, 462, 474], 6544985/10^8, 214121948/10^8⟩
theorem cell9130_ok : cell9130.linearCheck = true ∨ cell9130.check = true :=
  Or.inr (by decide +kernel)

def cell9131 : QuadraticCell :=
  ⟨48, ![4, 8, 21, 38, 38], ![54, 102, 258, 462, 462], 6544985/10^8, 197335775/10^8⟩
theorem cell9131_ok : cell9131.linearCheck = true ∨ cell9131.check = true :=
  Or.inl (by decide +kernel)

def cell9132 : QuadraticCell :=
  ⟨48, ![4, 8, 21, 38, 39], ![54, 102, 258, 462, 474], 6544985/10^8, 209172528/10^8⟩
theorem cell9132_ok : cell9132.linearCheck = true ∨ cell9132.check = true :=
  Or.inl (by decide +kernel)

def cell9133 : QuadraticCell :=
  ⟨48, ![4, 9, 9, 22, 22], ![54, 114, 114, 270, 270], 6544985/10^8, 288553854/10^8⟩
theorem cell9133_ok : cell9133.linearCheck = true ∨ cell9133.check = true :=
  Or.inl (by decide +kernel)

def cell9134 : QuadraticCell :=
  ⟨48, ![4, 9, 9, 22, 23], ![54, 114, 114, 270, 282], 6544985/10^8, 275488849/10^8⟩
theorem cell9134_ok : cell9134.linearCheck = true ∨ cell9134.check = true :=
  Or.inr (by decide +kernel)

def cell9135 : QuadraticCell :=
  ⟨48, ![4, 9, 9, 25, 25], ![54, 114, 114, 306, 306], 6544985/10^8, 212213365/10^8⟩
theorem cell9135_ok : cell9135.linearCheck = true ∨ cell9135.check = true :=
  Or.inl (by decide +kernel)

def cell9136 : QuadraticCell :=
  ⟨48, ![4, 9, 9, 34, 34], ![54, 114, 114, 414, 414], 6544985/10^8, 214050536/10^8⟩
theorem cell9136_ok : cell9136.linearCheck = true ∨ cell9136.check = true :=
  Or.inr (by decide +kernel)

def cell9137 : QuadraticCell :=
  ⟨48, ![4, 9, 14, 34, 36], ![54, 114, 174, 414, 438], 6544985/10^8, 176570189/10^8⟩
theorem cell9137_ok : cell9137.linearCheck = true ∨ cell9137.check = true :=
  Or.inl (by decide +kernel)

def cell9138 : QuadraticCell :=
  ⟨48, ![4, 9, 14, 34, 37], ![54, 114, 174, 414, 450], 6544985/10^8, 189533329/10^8⟩
theorem cell9138_ok : cell9138.linearCheck = true ∨ cell9138.check = true :=
  Or.inl (by decide +kernel)

def cell9139 : QuadraticCell :=
  ⟨48, ![4, 9, 14, 35, 36], ![54, 114, 174, 426, 438], 6544985/10^8, 188683230/10^8⟩
theorem cell9139_ok : cell9139.linearCheck = true ∨ cell9139.check = true :=
  Or.inl (by decide +kernel)

def cell9140 : QuadraticCell :=
  ⟨48, ![4, 9, 14, 35, 37], ![54, 114, 174, 426, 450], 6544985/10^8, 201687276/10^8⟩
theorem cell9140_ok : cell9140.linearCheck = true ∨ cell9140.check = true :=
  Or.inl (by decide +kernel)

def cell9141 : QuadraticCell :=
  ⟨48, ![4, 9, 14, 36, 36], ![54, 114, 174, 438, 438], 6544985/10^8, 201404612/10^8⟩
theorem cell9141_ok : cell9141.linearCheck = true ∨ cell9141.check = true :=
  Or.inl (by decide +kernel)

def cell9142 : QuadraticCell :=
  ⟨48, ![4, 9, 14, 36, 37], ![54, 114, 174, 438, 450], 6544985/10^8, 214428291/10^8⟩
theorem cell9142_ok : cell9142.linearCheck = true ∨ cell9142.check = true :=
  Or.inr (by decide +kernel)

def cell9143 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 34, 36], ![54, 114, 186, 414, 438], 6544985/10^8, 163595923/10^8⟩
theorem cell9143_ok : cell9143.linearCheck = true ∨ cell9143.check = true :=
  Or.inl (by decide +kernel)

def cell9144 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 34, 37], ![54, 114, 186, 414, 450], 6544985/10^8, 176575570/10^8⟩
theorem cell9144_ok : cell9144.linearCheck = true ∨ cell9144.check = true :=
  Or.inl (by decide +kernel)

def cell9145 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 35, 36], ![54, 114, 186, 426, 438], 6544985/10^8, 175760055/10^8⟩
theorem cell9145_ok : cell9145.linearCheck = true ∨ cell9145.check = true :=
  Or.inl (by decide +kernel)

def cell9146 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 35, 37], ![54, 114, 186, 426, 450], 6544985/10^8, 188778834/10^8⟩
theorem cell9146_ok : cell9146.linearCheck = true ∨ cell9146.check = true :=
  Or.inl (by decide +kernel)

def cell9147 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 36, 36], ![54, 114, 186, 438, 438], 6544985/10^8, 188514978/10^8⟩
theorem cell9147_ok : cell9147.linearCheck = true ∨ cell9147.check = true :=
  Or.inl (by decide +kernel)

def cell9148 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 36, 37], ![54, 114, 186, 438, 450], 6544985/10^8, 201551547/10^8⟩
theorem cell9148_ok : cell9148.linearCheck = true ∨ cell9148.check = true :=
  Or.inl (by decide +kernel)

def cell9149 : QuadraticCell :=
  ⟨48, ![4, 9, 15, 37, 37], ![54, 114, 186, 450, 450], 6544985/10^8, 214593477/10^8⟩
theorem cell9149_ok : cell9149.linearCheck = true ∨ cell9149.check = true :=
  Or.inr (by decide +kernel)

def cell9150 : QuadraticCell :=
  ⟨48, ![4, 9, 16, 36, 36], ![54, 114, 198, 438, 438], 6544985/10^8, 176093726/10^8⟩
theorem cell9150_ok : cell9150.linearCheck = true ∨ cell9150.check = true :=
  Or.inl (by decide +kernel)

def cell9151 : QuadraticCell :=
  ⟨48, ![4, 9, 16, 36, 37], ![54, 114, 198, 438, 450], 6544985/10^8, 189150662/10^8⟩
theorem cell9151_ok : cell9151.linearCheck = true ∨ cell9151.check = true :=
  Or.inl (by decide +kernel)

def cell9152 : QuadraticCell :=
  ⟨48, ![4, 9, 16, 36, 38], ![54, 114, 198, 438, 462], 6544985/10^8, 202198858/10^8⟩
theorem cell9152_ok : cell9152.linearCheck = true ∨ cell9152.check = true :=
  Or.inl (by decide +kernel)

def cell9153 : QuadraticCell :=
  ⟨48, ![4, 9, 16, 36, 39], ![54, 114, 198, 438, 474], 6544985/10^8, 215036844/10^8⟩
theorem cell9153_ok : cell9153.linearCheck = true ∨ cell9153.check = true :=
  Or.inr (by decide +kernel)

def cell9154 : QuadraticCell :=
  ⟨48, ![4, 9, 16, 37, 37], ![54, 114, 198, 450, 450], 6544985/10^8, 202210659/10^8⟩
theorem cell9154_ok : cell9154.linearCheck = true ∨ cell9154.check = true :=
  Or.inl (by decide +kernel)

def cell9155 : QuadraticCell :=
  ⟨48, ![4, 9, 16, 37, 38], ![54, 114, 198, 450, 462], 6544985/10^8, 215255277/10^8⟩
theorem cell9155_ok : cell9155.linearCheck = true ∨ cell9155.check = true :=
  Or.inr (by decide +kernel)

def cell9156 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 36, 36], ![54, 114, 210, 438, 438], 6544985/10^8, 164482882/10^8⟩
theorem cell9156_ok : cell9156.linearCheck = true ∨ cell9156.check = true :=
  Or.inl (by decide +kernel)

def cell9157 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 36, 37], ![54, 114, 210, 438, 450], 6544985/10^8, 177559095/10^8⟩
theorem cell9157_ok : cell9157.linearCheck = true ∨ cell9157.check = true :=
  Or.inl (by decide +kernel)

def cell9158 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 36, 38], ![54, 114, 210, 438, 462], 6544985/10^8, 190571459/10^8⟩
theorem cell9158_ok : cell9158.linearCheck = true ∨ cell9158.check = true :=
  Or.inl (by decide +kernel)

def cell9159 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 36, 39], ![54, 114, 210, 438, 474], 6544985/10^8, 203330770/10^8⟩
theorem cell9159_ok : cell9159.linearCheck = true ∨ cell9159.check = true :=
  Or.inl (by decide +kernel)

def cell9160 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 37, 37], ![54, 114, 210, 450, 450], 6544985/10^8, 190635913/10^8⟩
theorem cell9160_ok : cell9160.linearCheck = true ∨ cell9160.check = true :=
  Or.inl (by decide +kernel)

def cell9161 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 37, 38], ![54, 114, 210, 450, 462], 6544985/10^8, 203645717/10^8⟩
theorem cell9161_ok : cell9161.linearCheck = true ∨ cell9161.check = true :=
  Or.inl (by decide +kernel)

def cell9162 : QuadraticCell :=
  ⟨48, ![4, 9, 17, 37, 39], ![54, 114, 210, 450, 474], 6544985/10^8, 216397884/10^8⟩
theorem cell9162_ok : cell9162.linearCheck = true ∨ cell9162.check = true :=
  Or.inr (by decide +kernel)

def cell9163 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 18, 38], ![54, 114, 222, 222, 462], 6544985/10^8, 211070030/10^8⟩
theorem cell9163_ok : cell9163.linearCheck = true ∨ cell9163.check = true :=
  Or.inl (by decide +kernel)

def cell9164 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 19, 38], ![54, 114, 222, 234, 462], 6544985/10^8, 198206267/10^8⟩
theorem cell9164_ok : cell9164.linearCheck = true ∨ cell9164.check = true :=
  Or.inl (by decide +kernel)

def cell9165 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 19, 39], ![54, 114, 222, 234, 474], 6544985/10^8, 208285797/10^8⟩
theorem cell9165_ok : cell9165.linearCheck = true ∨ cell9165.check = true :=
  Or.inl (by decide +kernel)

def cell9166 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 19, 40], ![54, 114, 222, 234, 486], 6544985/10^8, 219608803/10^8⟩
theorem cell9166_ok : cell9166.linearCheck = true ∨ cell9166.check = true :=
  Or.inr (by decide +kernel)

def cell9167 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 20, 40], ![54, 114, 222, 246, 486], 6544985/10^8, 206529604/10^8⟩
theorem cell9167_ok : cell9167.linearCheck = true ∨ cell9167.check = true :=
  Or.inl (by decide +kernel)

def cell9168 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 20, 41], ![54, 114, 222, 246, 498], 6544985/10^8, 218742493/10^8⟩
theorem cell9168_ok : cell9168.linearCheck = true ∨ cell9168.check = true :=
  Or.inr (by decide +kernel)

def cell9169 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 21, 40], ![54, 114, 222, 258, 486], 6544985/10^8, 193597760/10^8⟩
theorem cell9169_ok : cell9169.linearCheck = true ∨ cell9169.check = true :=
  Or.inl (by decide +kernel)

def cell9170 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 21, 41], ![54, 114, 222, 258, 498], 6544985/10^8, 205858045/10^8⟩
theorem cell9170_ok : cell9170.linearCheck = true ∨ cell9170.check = true :=
  Or.inl (by decide +kernel)

def cell9171 : QuadraticCell :=
  ⟨48, ![4, 9, 18, 38, 38], ![54, 114, 222, 462, 462], 6544985/10^8, 206144143/10^8⟩
theorem cell9171_ok : cell9171.linearCheck = true ∨ cell9171.check = true :=
  Or.inl (by decide +kernel)

def cell9172 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 19, 38], ![54, 114, 234, 234, 462], 6544985/10^8, 185372858/10^8⟩
theorem cell9172_ok : cell9172.linearCheck = true ∨ cell9172.check = true :=
  Or.inl (by decide +kernel)

def cell9173 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 19, 39], ![54, 114, 234, 234, 474], 6544985/10^8, 195356051/10^8⟩
theorem cell9173_ok : cell9173.linearCheck = true ∨ cell9173.check = true :=
  Or.inl (by decide +kernel)

def cell9174 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 19, 40], ![54, 114, 234, 234, 486], 6544985/10^8, 206622562/10^8⟩
theorem cell9174_ok : cell9174.linearCheck = true ∨ cell9174.check = true :=
  Or.inl (by decide +kernel)

def cell9175 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 19, 41], ![54, 114, 234, 234, 498], 6544985/10^8, 218797385/10^8⟩
theorem cell9175_ok : cell9175.linearCheck = true ∨ cell9175.check = true :=
  Or.inr (by decide +kernel)

def cell9176 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 20, 40], ![54, 114, 234, 246, 486], 6544985/10^8, 193542275/10^8⟩
theorem cell9176_ok : cell9176.linearCheck = true ∨ cell9176.check = true :=
  Or.inl (by decide +kernel)

def cell9177 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 20, 41], ![54, 114, 234, 246, 498], 6544985/10^8, 205722793/10^8⟩
theorem cell9177_ok : cell9177.linearCheck = true ∨ cell9177.check = true :=
  Or.inl (by decide +kernel)

def cell9178 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 21, 40], ![54, 114, 234, 258, 486], 6544985/10^8, 180595605/10^8⟩
theorem cell9178_ok : cell9178.linearCheck = true ∨ cell9178.check = true :=
  Or.inl (by decide +kernel)

def cell9179 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 21, 41], ![54, 114, 234, 258, 498], 6544985/10^8, 192825490/10^8⟩
theorem cell9179_ok : cell9179.linearCheck = true ∨ cell9179.check = true :=
  Or.inl (by decide +kernel)

def cell9180 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 38, 38], ![54, 114, 234, 462, 462], 6544985/10^8, 197117018/10^8⟩
theorem cell9180_ok : cell9180.linearCheck = true ∨ cell9180.check = true :=
  Or.inl (by decide +kernel)

def cell9181 : QuadraticCell :=
  ⟨48, ![4, 9, 19, 38, 39], ![54, 114, 234, 462, 474], 6544985/10^8, 209614759/10^8⟩
theorem cell9181_ok : cell9181.linearCheck = true ∨ cell9181.check = true :=
  Or.inl (by decide +kernel)

def cell9182 : QuadraticCell :=
  ⟨48, ![4, 9, 20, 38, 38], ![54, 114, 246, 462, 462], 6544985/10^8, 189959812/10^8⟩
theorem cell9182_ok : cell9182.linearCheck = true ∨ cell9182.check = true :=
  Or.inl (by decide +kernel)

def cell9183 : QuadraticCell :=
  ⟨48, ![4, 9, 20, 38, 39], ![54, 114, 246, 462, 474], 6544985/10^8, 202228753/10^8⟩
theorem cell9183_ok : cell9183.linearCheck = true ∨ cell9183.check = true :=
  Or.inl (by decide +kernel)

def cell9184 : QuadraticCell :=
  ⟨48, ![4, 9, 20, 39, 39], ![54, 114, 246, 474, 474], 6544985/10^8, 214593599/10^8⟩
theorem cell9184_ok : cell9184.linearCheck = true ∨ cell9184.check = true :=
  Or.inr (by decide +kernel)

def cell9185 : QuadraticCell :=
  ⟨48, ![4, 9, 21, 38, 38], ![54, 114, 258, 462, 462], 6544985/10^8, 185017955/10^8⟩
theorem cell9185_ok : cell9185.linearCheck = true ∨ cell9185.check = true :=
  Or.inl (by decide +kernel)

def cell9186 : QuadraticCell :=
  ⟨48, ![4, 9, 21, 38, 39], ![54, 114, 258, 462, 474], 6544985/10^8, 196980726/10^8⟩
theorem cell9186_ok : cell9186.linearCheck = true ∨ cell9186.check = true :=
  Or.inl (by decide +kernel)

def cell9187 : QuadraticCell :=
  ⟨48, ![4, 9, 21, 39, 39], ![54, 114, 258, 474, 474], 6544985/10^8, 209077438/10^8⟩
theorem cell9187_ok : cell9187.linearCheck = true ∨ cell9187.check = true :=
  Or.inl (by decide +kernel)

def cell9188 : QuadraticCell :=
  ⟨48, ![4, 10, 16, 16, 26], ![54, 126, 198, 198, 318], 6544985/10^8, 287802777/10^8⟩
theorem cell9188_ok : cell9188.linearCheck = true ∨ cell9188.check = true :=
  Or.inl (by decide +kernel)

def cell9189 : QuadraticCell :=
  ⟨48, ![4, 10, 16, 16, 27], ![54, 126, 198, 198, 330], 6544985/10^8, 275706843/10^8⟩
theorem cell9189_ok : cell9189.linearCheck = true ∨ cell9189.check = true :=
  Or.inr (by decide +kernel)

def cell9190 : QuadraticCell :=
  ⟨48, ![4, 10, 16, 17, 26], ![54, 126, 198, 210, 318], 6544985/10^8, 280149391/10^8⟩
theorem cell9190_ok : cell9190.linearCheck = true ∨ cell9190.check = true :=
  Or.inl (by decide +kernel)

def cell9191 : QuadraticCell :=
  ⟨48, ![4, 10, 17, 17, 26], ![54, 126, 210, 210, 318], 6544985/10^8, 272908647/10^8⟩
theorem cell9191_ok : cell9191.linearCheck = true ∨ cell9191.check = true :=
  Or.inr (by decide +kernel)

def cell9192 : QuadraticCell :=
  ⟨48, ![4, 10, 32, 32, 42], ![54, 126, 390, 390, 510], 6544985/10^8, 210403604/10^8⟩
theorem cell9192_ok : cell9192.linearCheck = true ∨ cell9192.check = true :=
  Or.inl (by decide +kernel)

def cell9193 : QuadraticCell :=
  ⟨48, ![4, 10, 32, 32, 43], ![54, 126, 390, 390, 522], 6544985/10^8, 213434246/10^8⟩
theorem cell9193_ok : cell9193.linearCheck = true ∨ cell9193.check = true :=
  Or.inr (by decide +kernel)

def cell9194 : QuadraticCell :=
  ⟨48, ![4, 11, 16, 16, 26], ![54, 138, 198, 198, 318], 6544985/10^8, 289941341/10^8⟩
theorem cell9194_ok : cell9194.linearCheck = true ∨ cell9194.check = true :=
  Or.inl (by decide +kernel)

def cell9195 : QuadraticCell :=
  ⟨48, ![4, 11, 16, 16, 27], ![54, 138, 198, 198, 330], 6544985/10^8, 277630515/10^8⟩
theorem cell9195_ok : cell9195.linearCheck = true ∨ cell9195.check = true :=
  Or.inr (by decide +kernel)

def cell9196 : QuadraticCell :=
  ⟨48, ![4, 11, 16, 17, 26], ![54, 138, 198, 210, 318], 6544985/10^8, 282774114/10^8⟩
theorem cell9196_ok : cell9196.linearCheck = true ∨ cell9196.check = true :=
  Or.inl (by decide +kernel)

def cell9197 : QuadraticCell :=
  ⟨48, ![4, 11, 16, 17, 27], ![54, 138, 198, 210, 330], 6544985/10^8, 270300742/10^8⟩
theorem cell9197_ok : cell9197.linearCheck = true ∨ cell9197.check = true :=
  Or.inr (by decide +kernel)

def cell9198 : QuadraticCell :=
  ⟨48, ![4, 11, 17, 17, 26], ![54, 138, 210, 210, 318], 6544985/10^8, 276040982/10^8⟩
theorem cell9198_ok : cell9198.linearCheck = true ∨ cell9198.check = true :=
  Or.inr (by decide +kernel)

def cell9199 : QuadraticCell :=
  ⟨48, ![4, 11, 32, 32, 42], ![54, 138, 390, 390, 510], 6544985/10^8, 198029415/10^8⟩
theorem cell9199_ok : cell9199.linearCheck = true ∨ cell9199.check = true :=
  Or.inl (by decide +kernel)

def cell9200 : QuadraticCell :=
  ⟨48, ![4, 11, 32, 32, 43], ![54, 138, 390, 390, 522], 6544985/10^8, 200820933/10^8⟩
theorem cell9200_ok : cell9200.linearCheck = true ∨ cell9200.check = true :=
  Or.inl (by decide +kernel)

def cell9201 : QuadraticCell :=
  ⟨48, ![4, 11, 32, 33, 42], ![54, 138, 390, 402, 510], 6544985/10^8, 211071869/10^8⟩
theorem cell9201_ok : cell9201.linearCheck = true ∨ cell9201.check = true :=
  Or.inl (by decide +kernel)

def cell9202 : QuadraticCell :=
  ⟨48, ![4, 11, 32, 33, 43], ![54, 138, 390, 402, 522], 6544985/10^8, 213900213/10^8⟩
theorem cell9202_ok : cell9202.linearCheck = true ∨ cell9202.check = true :=
  Or.inr (by decide +kernel)

def cell9203 : QuadraticCell :=
  ⟨48, ![4, 12, 32, 32, 42], ![54, 150, 390, 390, 510], 6544985/10^8, 186471320/10^8⟩
theorem cell9203_ok : cell9203.linearCheck = true ∨ cell9203.check = true :=
  Or.inl (by decide +kernel)

def cell9204 : QuadraticCell :=
  ⟨48, ![4, 12, 32, 32, 43], ![54, 150, 390, 390, 522], 6544985/10^8, 188882582/10^8⟩
theorem cell9204_ok : cell9204.linearCheck = true ∨ cell9204.check = true :=
  Or.inl (by decide +kernel)

def cell9205 : QuadraticCell :=
  ⟨48, ![4, 12, 32, 33, 42], ![54, 150, 390, 402, 510], 6544985/10^8, 199477020/10^8⟩
theorem cell9205_ok : cell9205.linearCheck = true ∨ cell9205.check = true :=
  Or.inl (by decide +kernel)

def cell9206 : QuadraticCell :=
  ⟨48, ![4, 12, 32, 33, 43], ![54, 150, 390, 402, 522], 6544985/10^8, 201952289/10^8⟩
theorem cell9206_ok : cell9206.linearCheck = true ∨ cell9206.check = true :=
  Or.inl (by decide +kernel)

def cell9207 : QuadraticCell :=
  ⟨48, ![4, 12, 33, 33, 42], ![54, 150, 402, 402, 510], 6544985/10^8, 212491917/10^8⟩
theorem cell9207_ok : cell9207.linearCheck = true ∨ cell9207.check = true :=
  Or.inr (by decide +kernel)

def cell9208 : QuadraticCell :=
  ⟨48, ![4, 12, 33, 33, 43], ![54, 150, 402, 402, 522], 6544985/10^8, 215023324/10^8⟩
theorem cell9208_ok : cell9208.linearCheck = true ∨ cell9208.check = true :=
  Or.inr (by decide +kernel)

def cell9209 : QuadraticCell :=
  ⟨48, ![4, 13, 32, 32, 42], ![54, 162, 390, 390, 510], 6544985/10^8, 176106302/10^8⟩
theorem cell9209_ok : cell9209.linearCheck = true ∨ cell9209.check = true :=
  Or.inl (by decide +kernel)

def cell9210 : QuadraticCell :=
  ⟨48, ![4, 13, 32, 32, 43], ![54, 162, 390, 390, 522], 6544985/10^8, 177979016/10^8⟩
theorem cell9210_ok : cell9210.linearCheck = true ∨ cell9210.check = true :=
  Or.inl (by decide +kernel)

def cell9211 : QuadraticCell :=
  ⟨48, ![4, 13, 32, 33, 42], ![54, 162, 390, 402, 510], 6544985/10^8, 189041262/10^8⟩
theorem cell9211_ok : cell9211.linearCheck = true ∨ cell9211.check = true :=
  Or.inl (by decide +kernel)

def cell9212 : QuadraticCell :=
  ⟨48, ![4, 13, 32, 33, 43], ![54, 162, 390, 402, 522], 6544985/10^8, 191019027/10^8⟩
theorem cell9212_ok : cell9212.linearCheck = true ∨ cell9212.check = true :=
  Or.inl (by decide +kernel)

def cell9213 : QuadraticCell :=
  ⟨48, ![4, 13, 33, 33, 42], ![54, 162, 402, 402, 510], 6544985/10^8, 201994984/10^8⟩
theorem cell9213_ok : cell9213.linearCheck = true ∨ cell9213.check = true :=
  Or.inl (by decide +kernel)

def cell9214 : QuadraticCell :=
  ⟨48, ![4, 13, 33, 33, 43], ![54, 162, 402, 402, 522], 6544985/10^8, 204064237/10^8⟩
theorem cell9214_ok : cell9214.linearCheck = true ∨ cell9214.check = true :=
  Or.inl (by decide +kernel)

def cell9215 : QuadraticCell :=
  ⟨48, ![4, 14, 14, 34, 42], ![54, 174, 174, 414, 510], 6544985/10^8, 192384454/10^8⟩
theorem cell9215_ok : cell9215.linearCheck = true ∨ cell9215.check = true :=
  Or.inl (by decide +kernel)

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
end Profiles48_8832_9216
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_8832_9216.all_physical
