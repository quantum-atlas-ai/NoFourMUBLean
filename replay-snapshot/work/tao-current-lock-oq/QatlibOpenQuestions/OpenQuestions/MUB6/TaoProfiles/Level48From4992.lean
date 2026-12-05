module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_4992_5376

def cell4992 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 19, 22], ![18, 198, 198, 234, 270], 6544985/10^8, 277376599/10^8⟩
theorem cell4992_ok : cell4992.linearCheck = true ∨ cell4992.check = true :=
  Or.inr (by decide +kernel)

def cell4993 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 20, 20], ![18, 198, 198, 246, 246], 6544985/10^8, 289410690/10^8⟩
theorem cell4993_ok : cell4993.linearCheck = true ∨ cell4993.check = true :=
  Or.inl (by decide +kernel)

def cell4994 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 20, 21], ![18, 198, 198, 246, 258], 6544985/10^8, 279689066/10^8⟩
theorem cell4994_ok : cell4994.linearCheck = true ∨ cell4994.check = true :=
  Or.inl (by decide +kernel)

def cell4995 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 20, 22], ![18, 198, 198, 246, 270], 6544985/10^8, 269131092/10^8⟩
theorem cell4995_ok : cell4995.linearCheck = true ∨ cell4995.check = true :=
  Or.inr (by decide +kernel)

def cell4996 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 21, 21], ![18, 198, 198, 258, 258], 6544985/10^8, 270251004/10^8⟩
theorem cell4996_ok : cell4996.linearCheck = true ∨ cell4996.check = true :=
  Or.inr (by decide +kernel)

def cell4997 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 22, 25], ![18, 198, 198, 270, 306], 6544985/10^8, 215512775/10^8⟩
theorem cell4997_ok : cell4997.linearCheck = true ∨ cell4997.check = true :=
  Or.inr (by decide +kernel)

def cell4998 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 23, 24], ![18, 198, 198, 282, 294], 6544985/10^8, 217262842/10^8⟩
theorem cell4998_ok : cell4998.linearCheck = true ∨ cell4998.check = true :=
  Or.inr (by decide +kernel)

def cell4999 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 23, 25], ![18, 198, 198, 282, 306], 6544985/10^8, 205354497/10^8⟩
theorem cell4999_ok : cell4999.linearCheck = true ∨ cell4999.check = true :=
  Or.inl (by decide +kernel)

def cell5000 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 38, 42], ![18, 198, 198, 462, 510], 6544985/10^8, 195916665/10^8⟩
theorem cell5000_ok : cell5000.linearCheck = true ∨ cell5000.check = true :=
  Or.inl (by decide +kernel)

def cell5001 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 38, 43], ![18, 198, 198, 462, 522], 6544985/10^8, 205356405/10^8⟩
theorem cell5001_ok : cell5001.linearCheck = true ∨ cell5001.check = true :=
  Or.inl (by decide +kernel)

def cell5002 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 38, 44], ![18, 198, 198, 462, 534], 6544985/10^8, 213994114/10^8⟩
theorem cell5002_ok : cell5002.linearCheck = true ∨ cell5002.check = true :=
  Or.inr (by decide +kernel)

def cell5003 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 39, 42], ![18, 198, 198, 474, 510], 6544985/10^8, 208572534/10^8⟩
theorem cell5003_ok : cell5003.linearCheck = true ∨ cell5003.check = true :=
  Or.inl (by decide +kernel)

def cell5004 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 39, 43], ![18, 198, 198, 474, 522], 6544985/10^8, 218143930/10^8⟩
theorem cell5004_ok : cell5004.linearCheck = true ∨ cell5004.check = true :=
  Or.inr (by decide +kernel)

def cell5005 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 40, 40], ![18, 198, 198, 486, 486], 6544985/10^8, 199036946/10^8⟩
theorem cell5005_ok : cell5005.linearCheck = true ∨ cell5005.check = true :=
  Or.inl (by decide +kernel)

def cell5006 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 40, 41], ![18, 198, 198, 486, 498], 6544985/10^8, 210258536/10^8⟩
theorem cell5006_ok : cell5006.linearCheck = true ∨ cell5006.check = true :=
  Or.inl (by decide +kernel)

def cell5007 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 43, 44], ![18, 198, 198, 522, 534], 6544985/10^8, 273668245/10^8⟩
theorem cell5007_ok : cell5007.linearCheck = true ∨ cell5007.check = true :=
  Or.inr (by decide +kernel)

def cell5008 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 43, 45], ![18, 198, 198, 522, 546], 6544985/10^8, 282392279/10^8⟩
theorem cell5008_ok : cell5008.linearCheck = true ∨ cell5008.check = true :=
  Or.inl (by decide +kernel)

def cell5009 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 44, 44], ![18, 198, 198, 534, 534], 6544985/10^8, 283571103/10^8⟩
theorem cell5009_ok : cell5009.linearCheck = true ∨ cell5009.check = true :=
  Or.inl (by decide +kernel)

def cell5010 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 44, 45], ![18, 198, 198, 534, 546], 6544985/10^8, 292579799/10^8⟩
theorem cell5010_ok : cell5010.linearCheck = true ∨ cell5010.check = true :=
  Or.inl (by decide +kernel)

def cell5011 : QuadraticCell :=
  ⟨48, ![1, 16, 16, 45, 45], ![18, 198, 198, 546, 546], 6544985/10^8, 301886590/10^8⟩
theorem cell5011_ok : cell5011.linearCheck = true ∨ cell5011.check = true :=
  Or.inl (by decide +kernel)

def cell5012 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 18, 20], ![18, 198, 210, 222, 246], 6544985/10^8, 301230969/10^8⟩
theorem cell5012_ok : cell5012.linearCheck = true ∨ cell5012.check = true :=
  Or.inl (by decide +kernel)

def cell5013 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 18, 21], ![18, 198, 210, 222, 258], 6544985/10^8, 291262867/10^8⟩
theorem cell5013_ok : cell5013.linearCheck = true ∨ cell5013.check = true :=
  Or.inl (by decide +kernel)

def cell5014 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 18, 22], ![18, 198, 210, 222, 270], 6544985/10^8, 280471776/10^8⟩
theorem cell5014_ok : cell5014.linearCheck = true ∨ cell5014.check = true :=
  Or.inl (by decide +kernel)

def cell5015 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 18, 23], ![18, 198, 210, 222, 282], 6544985/10^8, 268954901/10^8⟩
theorem cell5015_ok : cell5015.linearCheck = true ∨ cell5015.check = true :=
  Or.inr (by decide +kernel)

def cell5016 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 19, 20], ![18, 198, 210, 234, 246], 6544985/10^8, 293836122/10^8⟩
theorem cell5016_ok : cell5016.linearCheck = true ∨ cell5016.check = true :=
  Or.inl (by decide +kernel)

def cell5017 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 19, 21], ![18, 198, 210, 234, 258], 6544985/10^8, 284190383/10^8⟩
theorem cell5017_ok : cell5017.linearCheck = true ∨ cell5017.check = true :=
  Or.inl (by decide +kernel)

def cell5018 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 19, 22], ![18, 198, 210, 234, 270], 6544985/10^8, 273698172/10^8⟩
theorem cell5018_ok : cell5018.linearCheck = true ∨ cell5018.check = true :=
  Or.inr (by decide +kernel)

def cell5019 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 20, 20], ![18, 198, 210, 246, 246], 6544985/10^8, 285446611/10^8⟩
theorem cell5019_ok : cell5019.linearCheck = true ∨ cell5019.check = true :=
  Or.inl (by decide +kernel)

def cell5020 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 20, 21], ![18, 198, 210, 246, 258], 6544985/10^8, 276122350/10^8⟩
theorem cell5020_ok : cell5020.linearCheck = true ∨ cell5020.check = true :=
  Or.inr (by decide +kernel)

def cell5021 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 21, 25], ![18, 198, 210, 258, 306], 6544985/10^8, 223113310/10^8⟩
theorem cell5021_ok : cell5021.linearCheck = true ∨ cell5021.check = true :=
  Or.inr (by decide +kernel)

def cell5022 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 22, 25], ![18, 198, 210, 270, 306], 6544985/10^8, 214299028/10^8⟩
theorem cell5022_ok : cell5022.linearCheck = true ∨ cell5022.check = true :=
  Or.inr (by decide +kernel)

def cell5023 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 23, 24], ![18, 198, 210, 282, 294], 6544985/10^8, 216222877/10^8⟩
theorem cell5023_ok : cell5023.linearCheck = true ∨ cell5023.check = true :=
  Or.inr (by decide +kernel)

def cell5024 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 23, 25], ![18, 198, 210, 282, 306], 6544985/10^8, 204672329/10^8⟩
theorem cell5024_ok : cell5024.linearCheck = true ∨ cell5024.check = true :=
  Or.inl (by decide +kernel)

def cell5025 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 38, 42], ![18, 198, 210, 462, 510], 6544985/10^8, 184718539/10^8⟩
theorem cell5025_ok : cell5025.linearCheck = true ∨ cell5025.check = true :=
  Or.inl (by decide +kernel)

def cell5026 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 38, 43], ![18, 198, 210, 462, 522], 6544985/10^8, 193851249/10^8⟩
theorem cell5026_ok : cell5026.linearCheck = true ∨ cell5026.check = true :=
  Or.inl (by decide +kernel)

def cell5027 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 38, 44], ![18, 198, 210, 462, 534], 6544985/10^8, 202198857/10^8⟩
theorem cell5027_ok : cell5027.linearCheck = true ∨ cell5027.check = true :=
  Or.inl (by decide +kernel)

def cell5028 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 38, 45], ![18, 198, 210, 462, 546], 6544985/10^8, 209720251/10^8⟩
theorem cell5028_ok : cell5028.linearCheck = true ∨ cell5028.check = true :=
  Or.inl (by decide +kernel)

def cell5029 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 39, 42], ![18, 198, 210, 474, 510], 6544985/10^8, 197255053/10^8⟩
theorem cell5029_ok : cell5029.linearCheck = true ∨ cell5029.check = true :=
  Or.inl (by decide +kernel)

def cell5030 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 39, 43], ![18, 198, 210, 474, 522], 6544985/10^8, 206550921/10^8⟩
theorem cell5030_ok : cell5030.linearCheck = true ∨ cell5030.check = true :=
  Or.inl (by decide +kernel)

def cell5031 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 39, 44], ![18, 198, 210, 474, 534], 6544985/10^8, 215036843/10^8⟩
theorem cell5031_ok : cell5031.linearCheck = true ∨ cell5031.check = true :=
  Or.inr (by decide +kernel)

def cell5032 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 40, 40], ![18, 198, 210, 486, 486], 6544985/10^8, 188055750/10^8⟩
theorem cell5032_ok : cell5032.linearCheck = true ∨ cell5032.check = true :=
  Or.inl (by decide +kernel)

def cell5033 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 40, 41], ![18, 198, 210, 486, 498], 6544985/10^8, 199036946/10^8⟩
theorem cell5033_ok : cell5033.linearCheck = true ∨ cell5033.check = true :=
  Or.inl (by decide +kernel)

def cell5034 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 40, 42], ![18, 198, 210, 486, 510], 6544985/10^8, 209312964/10^8⟩
theorem cell5034_ok : cell5034.linearCheck = true ∨ cell5034.check = true :=
  Or.inl (by decide +kernel)

def cell5035 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 40, 43], ![18, 198, 210, 486, 522], 6544985/10^8, 218819105/10^8⟩
theorem cell5035_ok : cell5035.linearCheck = true ∨ cell5035.check = true :=
  Or.inr (by decide +kernel)

def cell5036 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 41, 41], ![18, 198, 210, 498, 498], 6544985/10^8, 210258536/10^8⟩
theorem cell5036_ok : cell5036.linearCheck = true ∨ cell5036.check = true :=
  Or.inl (by decide +kernel)

def cell5037 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 44, 45], ![18, 198, 210, 534, 546], 6544985/10^8, 279999052/10^8⟩
theorem cell5037_ok : cell5037.linearCheck = true ∨ cell5037.check = true :=
  Or.inl (by decide +kernel)

def cell5038 : QuadraticCell :=
  ⟨48, ![1, 16, 17, 45, 45], ![18, 198, 210, 546, 546], 6544985/10^8, 289198348/10^8⟩
theorem cell5038_ok : cell5038.linearCheck = true ∨ cell5038.check = true :=
  Or.inl (by decide +kernel)

def cell5039 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 21, 25], ![18, 198, 222, 258, 306], 6544985/10^8, 220400479/10^8⟩
theorem cell5039_ok : cell5039.linearCheck = true ∨ cell5039.check = true :=
  Or.inr (by decide +kernel)

def cell5040 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 22, 24], ![18, 198, 222, 270, 294], 6544985/10^8, 223609141/10^8⟩
theorem cell5040_ok : cell5040.linearCheck = true ∨ cell5040.check = true :=
  Or.inr (by decide +kernel)

def cell5041 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 22, 25], ![18, 198, 222, 270, 306], 6544985/10^8, 212172699/10^8⟩
theorem cell5041_ok : cell5041.linearCheck = true ∨ cell5041.check = true :=
  Or.inl (by decide +kernel)

def cell5042 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 23, 23], ![18, 198, 222, 282, 282], 6544985/10^8, 224700523/10^8⟩
theorem cell5042_ok : cell5042.linearCheck = true ∨ cell5042.check = true :=
  Or.inr (by decide +kernel)

def cell5043 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 23, 24], ![18, 198, 222, 282, 294], 6544985/10^8, 214263113/10^8⟩
theorem cell5043_ok : cell5043.linearCheck = true ∨ cell5043.check = true :=
  Or.inr (by decide +kernel)

def cell5044 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 23, 25], ![18, 198, 222, 282, 306], 6544985/10^8, 203114334/10^8⟩
theorem cell5044_ok : cell5044.linearCheck = true ∨ cell5044.check = true :=
  Or.inl (by decide +kernel)

def cell5045 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 40, 42], ![18, 198, 222, 486, 510], 6544985/10^8, 199036946/10^8⟩
theorem cell5045_ok : cell5045.linearCheck = true ∨ cell5045.check = true :=
  Or.inl (by decide +kernel)

def cell5046 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 40, 43], ![18, 198, 222, 486, 522], 6544985/10^8, 208197770/10^8⟩
theorem cell5046_ok : cell5046.linearCheck = true ∨ cell5046.check = true :=
  Or.inl (by decide +kernel)

def cell5047 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 40, 44], ![18, 198, 222, 486, 534], 6544985/10^8, 216540264/10^8⟩
theorem cell5047_ok : cell5047.linearCheck = true ∨ cell5047.check = true :=
  Or.inr (by decide +kernel)

def cell5048 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 41, 42], ![18, 198, 222, 498, 510], 6544985/10^8, 210258536/10^8⟩
theorem cell5048_ok : cell5048.linearCheck = true ∨ cell5048.check = true :=
  Or.inl (by decide +kernel)

def cell5049 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 41, 43], ![18, 198, 222, 498, 522], 6544985/10^8, 219703898/10^8⟩
theorem cell5049_ok : cell5049.linearCheck = true ∨ cell5049.check = true :=
  Or.inr (by decide +kernel)

def cell5050 : QuadraticCell :=
  ⟨48, ![1, 16, 18, 42, 42], ![18, 198, 222, 510, 510], 6544985/10^8, 220780753/10^8⟩
theorem cell5050_ok : cell5050.linearCheck = true ∨ cell5050.check = true :=
  Or.inr (by decide +kernel)

def cell5051 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 20, 25], ![18, 198, 234, 246, 306], 6544985/10^8, 223492157/10^8⟩
theorem cell5051_ok : cell5051.linearCheck = true ∨ cell5051.check = true :=
  Or.inr (by decide +kernel)

def cell5052 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 21, 25], ![18, 198, 234, 258, 306], 6544985/10^8, 216757409/10^8⟩
theorem cell5052_ok : cell5052.linearCheck = true ∨ cell5052.check = true :=
  Or.inr (by decide +kernel)

def cell5053 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 22, 24], ![18, 198, 234, 270, 294], 6544985/10^8, 220187721/10^8⟩
theorem cell5053_ok : cell5053.linearCheck = true ∨ cell5053.check = true :=
  Or.inr (by decide +kernel)

def cell5054 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 22, 25], ![18, 198, 234, 270, 306], 6544985/10^8, 209143047/10^8⟩
theorem cell5054_ok : cell5054.linearCheck = true ∨ cell5054.check = true :=
  Or.inl (by decide +kernel)

def cell5055 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 23, 23], ![18, 198, 234, 282, 282], 6544985/10^8, 221352159/10^8⟩
theorem cell5055_ok : cell5055.linearCheck = true ∨ cell5055.check = true :=
  Or.inr (by decide +kernel)

def cell5056 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 23, 24], ![18, 198, 234, 282, 294], 6544985/10^8, 211392111/10^8⟩
theorem cell5056_ok : cell5056.linearCheck = true ∨ cell5056.check = true :=
  Or.inl (by decide +kernel)

def cell5057 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 23, 25], ![18, 198, 234, 282, 306], 6544985/10^8, 200687199/10^8⟩
theorem cell5057_ok : cell5057.linearCheck = true ∨ cell5057.check = true :=
  Or.inl (by decide +kernel)

def cell5058 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 40, 42], ![18, 198, 234, 486, 510], 6544985/10^8, 190334720/10^8⟩
theorem cell5058_ok : cell5058.linearCheck = true ∨ cell5058.check = true :=
  Or.inl (by decide +kernel)

def cell5059 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 40, 43], ![18, 198, 234, 486, 522], 6544985/10^8, 199036946/10^8⟩
theorem cell5059_ok : cell5059.linearCheck = true ∨ cell5059.check = true :=
  Or.inl (by decide +kernel)

def cell5060 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 40, 44], ![18, 198, 234, 486, 534], 6544985/10^8, 206929462/10^8⟩
theorem cell5060_ok : cell5060.linearCheck = true ∨ cell5060.check = true :=
  Or.inl (by decide +kernel)

def cell5061 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 40, 45], ![18, 198, 234, 486, 546], 6544985/10^8, 213973765/10^8⟩
theorem cell5061_ok : cell5061.linearCheck = true ∨ cell5061.check = true :=
  Or.inr (by decide +kernel)

def cell5062 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 41, 42], ![18, 198, 234, 498, 510], 6544985/10^8, 201220542/10^8⟩
theorem cell5062_ok : cell5062.linearCheck = true ∨ cell5062.check = true :=
  Or.inl (by decide +kernel)

def cell5063 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 41, 43], ![18, 198, 234, 498, 522], 6544985/10^8, 210258536/10^8⟩
theorem cell5063_ok : cell5063.linearCheck = true ∨ cell5063.check = true :=
  Or.inl (by decide +kernel)

def cell5064 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 41, 44], ![18, 198, 234, 498, 534], 6544985/10^8, 218469460/10^8⟩
theorem cell5064_ok : cell5064.linearCheck = true ∨ cell5064.check = true :=
  Or.inr (by decide +kernel)

def cell5065 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 42, 42], ![18, 198, 234, 510, 510], 6544985/10^8, 211390439/10^8⟩
theorem cell5065_ok : cell5065.linearCheck = true ∨ cell5065.check = true :=
  Or.inl (by decide +kernel)

def cell5066 : QuadraticCell :=
  ⟨48, ![1, 16, 19, 42, 43], ![18, 198, 234, 510, 522], 6544985/10^8, 220780753/10^8⟩
theorem cell5066_ok : cell5066.linearCheck = true ∨ cell5066.check = true :=
  Or.inr (by decide +kernel)

def cell5067 : QuadraticCell :=
  ⟨48, ![1, 16, 20, 42, 42], ![18, 198, 246, 510, 510], 6544985/10^8, 203756233/10^8⟩
theorem cell5067_ok : cell5067.linearCheck = true ∨ cell5067.check = true :=
  Or.inl (by decide +kernel)

def cell5068 : QuadraticCell :=
  ⟨48, ![1, 16, 20, 42, 43], ![18, 198, 246, 510, 522], 6544985/10^8, 212686502/10^8⟩
theorem cell5068_ok : cell5068.linearCheck = true ∨ cell5068.check = true :=
  Or.inr (by decide +kernel)

def cell5069 : QuadraticCell :=
  ⟨48, ![1, 16, 20, 42, 44], ![18, 198, 246, 510, 534], 6544985/10^8, 220780753/10^8⟩
theorem cell5069_ok : cell5069.linearCheck = true ∨ cell5069.check = true :=
  Or.inr (by decide +kernel)

def cell5070 : QuadraticCell :=
  ⟨48, ![1, 16, 20, 43, 43], ![18, 198, 246, 522, 522], 6544985/10^8, 222028599/10^8⟩
theorem cell5070_ok : cell5070.linearCheck = true ∨ cell5070.check = true :=
  Or.inr (by decide +kernel)

def cell5071 : QuadraticCell :=
  ⟨48, ![1, 16, 21, 42, 42], ![18, 198, 258, 510, 510], 6544985/10^8, 198218122/10^8⟩
theorem cell5071_ok : cell5071.linearCheck = true ∨ cell5071.check = true :=
  Or.inl (by decide +kernel)

def cell5072 : QuadraticCell :=
  ⟨48, ![1, 16, 21, 42, 43], ![18, 198, 258, 510, 522], 6544985/10^8, 206588538/10^8⟩
theorem cell5072_ok : cell5072.linearCheck = true ∨ cell5072.check = true :=
  Or.inl (by decide +kernel)

def cell5073 : QuadraticCell :=
  ⟨48, ![1, 16, 21, 42, 44], ![18, 198, 258, 510, 534], 6544985/10^8, 214121786/10^8⟩
theorem cell5073_ok : cell5073.linearCheck = true ∨ cell5073.check = true :=
  Or.inr (by decide +kernel)

def cell5074 : QuadraticCell :=
  ⟨48, ![1, 16, 21, 42, 45], ![18, 198, 258, 510, 546], 6544985/10^8, 220780753/10^8⟩
theorem cell5074_ok : cell5074.linearCheck = true ∨ cell5074.check = true :=
  Or.inr (by decide +kernel)

def cell5075 : QuadraticCell :=
  ⟨48, ![1, 16, 21, 43, 43], ![18, 198, 258, 522, 522], 6544985/10^8, 215428480/10^8⟩
theorem cell5075_ok : cell5075.linearCheck = true ∨ cell5075.check = true :=
  Or.inr (by decide +kernel)

def cell5076 : QuadraticCell :=
  ⟨48, ![1, 16, 21, 43, 44], ![18, 198, 258, 522, 534], 6544985/10^8, 223423416/10^8⟩
theorem cell5076_ok : cell5076.linearCheck = true ∨ cell5076.check = true :=
  Or.inr (by decide +kernel)

def cell5077 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 18, 20], ![18, 210, 210, 222, 246], 6544985/10^8, 296912142/10^8⟩
theorem cell5077_ok : cell5077.linearCheck = true ∨ cell5077.check = true :=
  Or.inl (by decide +kernel)

def cell5078 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 18, 21], ![18, 210, 210, 222, 258], 6544985/10^8, 287310181/10^8⟩
theorem cell5078_ok : cell5078.linearCheck = true ∨ cell5078.check = true :=
  Or.inl (by decide +kernel)

def cell5079 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 18, 22], ![18, 210, 210, 222, 270], 6544985/10^8, 276855538/10^8⟩
theorem cell5079_ok : cell5079.linearCheck = true ∨ cell5079.check = true :=
  Or.inr (by decide +kernel)

def cell5080 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 19, 20], ![18, 210, 210, 234, 246], 6544985/10^8, 289977474/10^8⟩
theorem cell5080_ok : cell5080.linearCheck = true ∨ cell5080.check = true :=
  Or.inl (by decide +kernel)

def cell5081 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 19, 21], ![18, 210, 210, 234, 258], 6544985/10^8, 280727271/10^8⟩
theorem cell5081_ok : cell5081.linearCheck = true ∨ cell5081.check = true :=
  Or.inl (by decide +kernel)

def cell5082 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 19, 22], ![18, 210, 210, 234, 270], 6544985/10^8, 270602673/10^8⟩
theorem cell5082_ok : cell5082.linearCheck = true ∨ cell5082.check = true :=
  Or.inr (by decide +kernel)

def cell5083 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 20, 20], ![18, 210, 210, 246, 246], 6544985/10^8, 282034028/10^8⟩
theorem cell5083_ok : cell5083.linearCheck = true ∨ cell5083.check = true :=
  Or.inl (by decide +kernel)

def cell5084 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 20, 21], ![18, 210, 210, 246, 258], 6544985/10^8, 273136113/10^8⟩
theorem cell5084_ok : cell5084.linearCheck = true ∨ cell5084.check = true :=
  Or.inr (by decide +kernel)

def cell5085 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 21, 25], ![18, 210, 210, 258, 306], 6544985/10^8, 222100387/10^8⟩
theorem cell5085_ok : cell5085.linearCheck = true ∨ cell5085.check = true :=
  Or.inr (by decide +kernel)

def cell5086 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 22, 25], ![18, 210, 210, 270, 306], 6544985/10^8, 213879863/10^8⟩
theorem cell5086_ok : cell5086.linearCheck = true ∨ cell5086.check = true :=
  Or.inr (by decide +kernel)

def cell5087 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 23, 24], ![18, 210, 210, 282, 294], 6544985/10^8, 215971592/10^8⟩
theorem cell5087_ok : cell5087.linearCheck = true ∨ cell5087.check = true :=
  Or.inr (by decide +kernel)

def cell5088 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 23, 25], ![18, 210, 210, 282, 306], 6544985/10^8, 204824951/10^8⟩
theorem cell5088_ok : cell5088.linearCheck = true ∨ cell5088.check = true :=
  Or.inl (by decide +kernel)

def cell5089 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 38, 42], ![18, 210, 210, 462, 510], 6544985/10^8, 173783610/10^8⟩
theorem cell5089_ok : cell5089.linearCheck = true ∨ cell5089.check = true :=
  Or.inl (by decide +kernel)

def cell5090 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 38, 43], ![18, 210, 210, 462, 522], 6544985/10^8, 182558392/10^8⟩
theorem cell5090_ok : cell5090.linearCheck = true ∨ cell5090.check = true :=
  Or.inl (by decide +kernel)

def cell5091 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 38, 44], ![18, 210, 210, 462, 534], 6544985/10^8, 190571458/10^8⟩
theorem cell5091_ok : cell5091.linearCheck = true ∨ cell5091.check = true :=
  Or.inl (by decide +kernel)

def cell5092 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 38, 45], ![18, 210, 210, 462, 546], 6544985/10^8, 197786066/10^8⟩
theorem cell5092_ok : cell5092.linearCheck = true ∨ cell5092.check = true :=
  Or.inl (by decide +kernel)

def cell5093 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 39, 42], ![18, 210, 210, 474, 510], 6544985/10^8, 186168782/10^8⟩
theorem cell5093_ok : cell5093.linearCheck = true ∨ cell5093.check = true :=
  Or.inl (by decide +kernel)

def cell5094 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 39, 43], ![18, 210, 210, 474, 522], 6544985/10^8, 195146092/10^8⟩
theorem cell5094_ok : cell5094.linearCheck = true ∨ cell5094.check = true :=
  Or.inl (by decide +kernel)

def cell5095 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 39, 44], ![18, 210, 210, 474, 534], 6544985/10^8, 203330769/10^8⟩
theorem cell5095_ok : cell5095.linearCheck = true ∨ cell5095.check = true :=
  Or.inl (by decide +kernel)

def cell5096 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 39, 45], ![18, 210, 210, 474, 546], 6544985/10^8, 210682758/10^8⟩
theorem cell5096_ok : cell5096.linearCheck = true ∨ cell5096.check = true :=
  Or.inl (by decide +kernel)

def cell5097 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 40, 40], ![18, 210, 210, 486, 486], 6544985/10^8, 177359607/10^8⟩
theorem cell5097_ok : cell5097.linearCheck = true ∨ cell5097.check = true :=
  Or.inl (by decide +kernel)

def cell5098 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 40, 41], ![18, 210, 210, 486, 498], 6544985/10^8, 188055750/10^8⟩
theorem cell5098_ok : cell5098.linearCheck = true ∨ cell5098.check = true :=
  Or.inl (by decide +kernel)

def cell5099 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 40, 42], ![18, 210, 210, 486, 510], 6544985/10^8, 198045193/10^8⟩
theorem cell5099_ok : cell5099.linearCheck = true ∨ cell5099.check = true :=
  Or.inl (by decide +kernel)

def cell5100 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 40, 43], ![18, 210, 210, 486, 522], 6544985/10^8, 207270926/10^8⟩
theorem cell5100_ok : cell5100.linearCheck = true ∨ cell5100.check = true :=
  Or.inl (by decide +kernel)

def cell5101 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 40, 44], ![18, 210, 210, 486, 534], 6544985/10^8, 215682637/10^8⟩
theorem cell5101_ok : cell5101.linearCheck = true ∨ cell5101.check = true :=
  Or.inr (by decide +kernel)

def cell5102 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 41, 41], ![18, 210, 210, 498, 498], 6544985/10^8, 199036946/10^8⟩
theorem cell5102_ok : cell5102.linearCheck = true ∨ cell5102.check = true :=
  Or.inl (by decide +kernel)

def cell5103 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 41, 42], ![18, 210, 210, 498, 510], 6544985/10^8, 209312964/10^8⟩
theorem cell5103_ok : cell5103.linearCheck = true ∨ cell5103.check = true :=
  Or.inl (by decide +kernel)

def cell5104 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 41, 43], ![18, 210, 210, 498, 522], 6544985/10^8, 218819105/10^8⟩
theorem cell5104_ok : cell5104.linearCheck = true ∨ cell5104.check = true :=
  Or.inr (by decide +kernel)

def cell5105 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 42, 42], ![18, 210, 210, 510, 510], 6544985/10^8, 219887093/10^8⟩
theorem cell5105_ok : cell5105.linearCheck = true ∨ cell5105.check = true :=
  Or.inr (by decide +kernel)

def cell5106 : QuadraticCell :=
  ⟨48, ![1, 17, 17, 45, 45], ![18, 210, 210, 546, 546], 6544985/10^8, 276546672/10^8⟩
theorem cell5106_ok : cell5106.linearCheck = true ∨ cell5106.check = true :=
  Or.inr (by decide +kernel)

def cell5107 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 21, 25], ![18, 210, 222, 258, 306], 6544985/10^8, 220146955/10^8⟩
theorem cell5107_ok : cell5107.linearCheck = true ∨ cell5107.check = true :=
  Or.inr (by decide +kernel)

def cell5108 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 22, 24], ![18, 210, 222, 270, 294], 6544985/10^8, 223583868/10^8⟩
theorem cell5108_ok : cell5108.linearCheck = true ∨ cell5108.check = true :=
  Or.inr (by decide +kernel)

def cell5109 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 22, 25], ![18, 210, 222, 270, 306], 6544985/10^8, 212548946/10^8⟩
theorem cell5109_ok : cell5109.linearCheck = true ∨ cell5109.check = true :=
  Or.inr (by decide +kernel)

def cell5110 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 23, 23], ![18, 210, 222, 282, 282], 6544985/10^8, 224750255/10^8⟩
theorem cell5110_ok : cell5110.linearCheck = true ∨ cell5110.check = true :=
  Or.inr (by decide +kernel)

def cell5111 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 23, 24], ![18, 210, 222, 282, 294], 6544985/10^8, 214800734/10^8⟩
theorem cell5111_ok : cell5111.linearCheck = true ∨ cell5111.check = true :=
  Or.inr (by decide +kernel)

def cell5112 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 23, 25], ![18, 210, 222, 282, 306], 6544985/10^8, 204100978/10^8⟩
theorem cell5112_ok : cell5112.linearCheck = true ∨ cell5112.check = true :=
  Or.inl (by decide +kernel)

def cell5113 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 40, 42], ![18, 210, 222, 486, 510], 6544985/10^8, 188055750/10^8⟩
theorem cell5113_ok : cell5113.linearCheck = true ∨ cell5113.check = true :=
  Or.inl (by decide +kernel)

def cell5114 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 40, 43], ![18, 210, 222, 486, 522], 6544985/10^8, 196888359/10^8⟩
theorem cell5114_ok : cell5114.linearCheck = true ∨ cell5114.check = true :=
  Or.inl (by decide +kernel)

def cell5115 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 40, 44], ![18, 210, 222, 486, 534], 6544985/10^8, 204920091/10^8⟩
theorem cell5115_ok : cell5115.linearCheck = true ∨ cell5115.check = true :=
  Or.inl (by decide +kernel)

def cell5116 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 40, 45], ![18, 210, 222, 486, 546], 6544985/10^8, 212111763/10^8⟩
theorem cell5116_ok : cell5116.linearCheck = true ∨ cell5116.check = true :=
  Or.inl (by decide +kernel)

def cell5117 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 41, 42], ![18, 210, 222, 498, 510], 6544985/10^8, 199036946/10^8⟩
theorem cell5117_ok : cell5117.linearCheck = true ∨ cell5117.check = true :=
  Or.inl (by decide +kernel)

def cell5118 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 41, 43], ![18, 210, 222, 498, 522], 6544985/10^8, 208197770/10^8⟩
theorem cell5118_ok : cell5118.linearCheck = true ∨ cell5118.check = true :=
  Or.inl (by decide +kernel)

def cell5119 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 41, 44], ![18, 210, 222, 498, 534], 6544985/10^8, 216540264/10^8⟩
theorem cell5119_ok : cell5119.linearCheck = true ∨ cell5119.check = true :=
  Or.inr (by decide +kernel)

def cell5120 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 42, 42], ![18, 210, 222, 510, 510], 6544985/10^8, 209312964/10^8⟩
theorem cell5120_ok : cell5120.linearCheck = true ∨ cell5120.check = true :=
  Or.inl (by decide +kernel)

def cell5121 : QuadraticCell :=
  ⟨48, ![1, 17, 18, 42, 43], ![18, 210, 222, 510, 522], 6544985/10^8, 218819105/10^8⟩
theorem cell5121_ok : cell5121.linearCheck = true ∨ cell5121.check = true :=
  Or.inr (by decide +kernel)

def cell5122 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 20, 25], ![18, 210, 234, 246, 306], 6544985/10^8, 223318699/10^8⟩
theorem cell5122_ok : cell5122.linearCheck = true ∨ cell5122.check = true :=
  Or.inr (by decide +kernel)

def cell5123 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 21, 25], ![18, 210, 234, 258, 306], 6544985/10^8, 217261664/10^8⟩
theorem cell5123_ok : cell5123.linearCheck = true ∨ cell5123.check = true :=
  Or.inr (by decide +kernel)

def cell5124 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 22, 24], ![18, 210, 234, 270, 294], 6544985/10^8, 220911465/10^8⟩
theorem cell5124_ok : cell5124.linearCheck = true ∨ cell5124.check = true :=
  Or.inr (by decide +kernel)

def cell5125 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 22, 25], ![18, 210, 234, 270, 306], 6544985/10^8, 210312054/10^8⟩
theorem cell5125_ok : cell5125.linearCheck = true ∨ cell5125.check = true :=
  Or.inl (by decide +kernel)

def cell5126 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 23, 23], ![18, 210, 234, 282, 282], 6544985/10^8, 222147868/10^8⟩
theorem cell5126_ok : cell5126.linearCheck = true ∨ cell5126.check = true :=
  Or.inr (by decide +kernel)

def cell5127 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 23, 24], ![18, 210, 234, 282, 294], 6544985/10^8, 212715405/10^8⟩
theorem cell5127_ok : cell5127.linearCheck = true ∨ cell5127.check = true :=
  Or.inr (by decide +kernel)

def cell5128 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 23, 25], ![18, 210, 234, 282, 306], 6544985/10^8, 202503515/10^8⟩
theorem cell5128_ok : cell5128.linearCheck = true ∨ cell5128.check = true :=
  Or.inl (by decide +kernel)

def cell5129 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 40, 42], ![18, 210, 234, 486, 510], 6544985/10^8, 179741788/10^8⟩
theorem cell5129_ok : cell5129.linearCheck = true ∨ cell5129.check = true :=
  Or.inl (by decide +kernel)

def cell5130 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 40, 43], ![18, 210, 234, 486, 522], 6544985/10^8, 188055750/10^8⟩
theorem cell5130_ok : cell5130.linearCheck = true ∨ cell5130.check = true :=
  Or.inl (by decide +kernel)

def cell5131 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 40, 44], ![18, 210, 234, 486, 534], 6544985/10^8, 195583499/10^8⟩
theorem cell5131_ok : cell5131.linearCheck = true ∨ cell5131.check = true :=
  Or.inl (by decide +kernel)

def cell5132 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 40, 45], ![18, 210, 234, 486, 546], 6544985/10^8, 202290673/10^8⟩
theorem cell5132_ok : cell5132.linearCheck = true ∨ cell5132.check = true :=
  Or.inl (by decide +kernel)

def cell5133 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 41, 42], ![18, 210, 234, 498, 510], 6544985/10^8, 190334720/10^8⟩
theorem cell5133_ok : cell5133.linearCheck = true ∨ cell5133.check = true :=
  Or.inl (by decide +kernel)

def cell5134 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 41, 43], ![18, 210, 234, 498, 522], 6544985/10^8, 199036946/10^8⟩
theorem cell5134_ok : cell5134.linearCheck = true ∨ cell5134.check = true :=
  Or.inl (by decide +kernel)

def cell5135 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 41, 44], ![18, 210, 234, 498, 534], 6544985/10^8, 206929462/10^8⟩
theorem cell5135_ok : cell5135.linearCheck = true ∨ cell5135.check = true :=
  Or.inl (by decide +kernel)

def cell5136 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 41, 45], ![18, 210, 234, 498, 546], 6544985/10^8, 213973765/10^8⟩
theorem cell5136_ok : cell5136.linearCheck = true ∨ cell5136.check = true :=
  Or.inr (by decide +kernel)

def cell5137 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 42, 42], ![18, 210, 234, 510, 510], 6544985/10^8, 200210486/10^8⟩
theorem cell5137_ok : cell5137.linearCheck = true ∨ cell5137.check = true :=
  Or.inl (by decide +kernel)

def cell5138 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 42, 43], ![18, 210, 234, 510, 522], 6544985/10^8, 209312964/10^8⟩
theorem cell5138_ok : cell5138.linearCheck = true ∨ cell5138.check = true :=
  Or.inl (by decide +kernel)

def cell5139 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 42, 44], ![18, 210, 234, 510, 534], 6544985/10^8, 217592644/10^8⟩
theorem cell5139_ok : cell5139.linearCheck = true ∨ cell5139.check = true :=
  Or.inr (by decide +kernel)

def cell5140 : QuadraticCell :=
  ⟨48, ![1, 17, 19, 43, 43], ![18, 210, 234, 522, 522], 6544985/10^8, 218819105/10^8⟩
theorem cell5140_ok : cell5140.linearCheck = true ∨ cell5140.check = true :=
  Or.inr (by decide +kernel)

def cell5141 : QuadraticCell :=
  ⟨48, ![1, 17, 20, 42, 42], ![18, 210, 246, 510, 510], 6544985/10^8, 192953571/10^8⟩
theorem cell5141_ok : cell5141.linearCheck = true ∨ cell5141.check = true :=
  Or.inl (by decide +kernel)

def cell5142 : QuadraticCell :=
  ⟨48, ![1, 17, 20, 42, 43], ![18, 210, 246, 510, 522], 6544985/10^8, 201542752/10^8⟩
theorem cell5142_ok : cell5142.linearCheck = true ∨ cell5142.check = true :=
  Or.inl (by decide +kernel)

def cell5143 : QuadraticCell :=
  ⟨48, ![1, 17, 20, 42, 44], ![18, 210, 246, 510, 534], 6544985/10^8, 209312964/10^8⟩
theorem cell5143_ok : cell5143.linearCheck = true ∨ cell5143.check = true :=
  Or.inl (by decide +kernel)

def cell5144 : QuadraticCell :=
  ⟨48, ![1, 17, 20, 42, 45], ![18, 210, 246, 510, 546], 6544985/10^8, 216226190/10^8⟩
theorem cell5144_ok : cell5144.linearCheck = true ∨ cell5144.check = true :=
  Or.inr (by decide +kernel)

def cell5145 : QuadraticCell :=
  ⟨48, ![1, 17, 20, 43, 43], ![18, 210, 246, 522, 522], 6544985/10^8, 210594602/10^8⟩
theorem cell5145_ok : cell5145.linearCheck = true ∨ cell5145.check = true :=
  Or.inl (by decide +kernel)

def cell5146 : QuadraticCell :=
  ⟨48, ![1, 17, 20, 43, 44], ![18, 210, 246, 522, 534], 6544985/10^8, 218819105/10^8⟩
theorem cell5146_ok : cell5146.linearCheck = true ∨ cell5146.check = true :=
  Or.inr (by decide +kernel)

def cell5147 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 42, 42], ![18, 210, 258, 510, 510], 6544985/10^8, 187886297/10^8⟩
theorem cell5147_ok : cell5147.linearCheck = true ∨ cell5147.check = true :=
  Or.inl (by decide +kernel)

def cell5148 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 42, 43], ![18, 210, 258, 510, 522], 6544985/10^8, 195854833/10^8⟩
theorem cell5148_ok : cell5148.linearCheck = true ∨ cell5148.check = true :=
  Or.inl (by decide +kernel)

def cell5149 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 42, 44], ![18, 210, 258, 510, 534], 6544985/10^8, 203008064/10^8⟩
theorem cell5149_ok : cell5149.linearCheck = true ∨ cell5149.check = true :=
  Or.inl (by decide +kernel)

def cell5150 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 42, 45], ![18, 210, 258, 510, 546], 6544985/10^8, 209312964/10^8⟩
theorem cell5150_ok : cell5150.linearCheck = true ∨ cell5150.check = true :=
  Or.inl (by decide +kernel)

def cell5151 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 43, 43], ![18, 210, 258, 522, 522], 6544985/10^8, 204350621/10^8⟩
theorem cell5151_ok : cell5151.linearCheck = true ∨ cell5151.check = true :=
  Or.inl (by decide +kernel)

def cell5152 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 43, 44], ![18, 210, 258, 522, 534], 6544985/10^8, 212017953/10^8⟩
theorem cell5152_ok : cell5152.linearCheck = true ∨ cell5152.check = true :=
  Or.inl (by decide +kernel)

def cell5153 : QuadraticCell :=
  ⟨48, ![1, 17, 21, 43, 45], ![18, 210, 258, 522, 546], 6544985/10^8, 218819105/10^8⟩
theorem cell5153_ok : cell5153.linearCheck = true ∨ cell5153.check = true :=
  Or.inr (by decide +kernel)

def cell5154 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 20, 25], ![18, 222, 222, 246, 306], 6544985/10^8, 225002192/10^8⟩
theorem cell5154_ok : cell5154.linearCheck = true ∨ cell5154.check = true :=
  Or.inr (by decide +kernel)

def cell5155 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 21, 25], ![18, 222, 222, 258, 306], 6544985/10^8, 218958871/10^8⟩
theorem cell5155_ok : cell5155.linearCheck = true ∨ cell5155.check = true :=
  Or.inr (by decide +kernel)

def cell5156 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 22, 24], ![18, 222, 222, 270, 294], 6544985/10^8, 222611969/10^8⟩
theorem cell5156_ok : cell5156.linearCheck = true ∨ cell5156.check = true :=
  Or.inr (by decide +kernel)

def cell5157 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 22, 25], ![18, 222, 222, 270, 306], 6544985/10^8, 212018204/10^8⟩
theorem cell5157_ok : cell5157.linearCheck = true ∨ cell5157.check = true :=
  Or.inl (by decide +kernel)

def cell5158 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 23, 23], ![18, 222, 222, 282, 282], 6544985/10^8, 223849355/10^8⟩
theorem cell5158_ok : cell5158.linearCheck = true ∨ cell5158.check = true :=
  Or.inr (by decide +kernel)

def cell5159 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 23, 24], ![18, 222, 222, 282, 294], 6544985/10^8, 214422918/10^8⟩
theorem cell5159_ok : cell5159.linearCheck = true ∨ cell5159.check = true :=
  Or.inr (by decide +kernel)

def cell5160 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 23, 25], ![18, 222, 222, 282, 306], 6544985/10^8, 204214014/10^8⟩
theorem cell5160_ok : cell5160.linearCheck = true ∨ cell5160.check = true :=
  Or.inl (by decide +kernel)

def cell5161 : QuadraticCell :=
  ⟨48, ![1, 18, 18, 42, 44], ![18, 222, 222, 510, 534], 6544985/10^8, 216540264/10^8⟩
theorem cell5161_ok : cell5161.linearCheck = true ∨ cell5161.check = true :=
  Or.inr (by decide +kernel)

def cell5162 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 20, 25], ![18, 222, 234, 246, 306], 6544985/10^8, 222199613/10^8⟩
theorem cell5162_ok : cell5162.linearCheck = true ∨ cell5162.check = true :=
  Or.inr (by decide +kernel)

def cell5163 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 21, 25], ![18, 222, 234, 258, 306], 6544985/10^8, 216841449/10^8⟩
theorem cell5163_ok : cell5163.linearCheck = true ∨ cell5163.check = true :=
  Or.inr (by decide +kernel)

def cell5164 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 22, 24], ![18, 222, 234, 270, 294], 6544985/10^8, 220697748/10^8⟩
theorem cell5164_ok : cell5164.linearCheck = true ∨ cell5164.check = true :=
  Or.inr (by decide +kernel)

def cell5165 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 22, 25], ![18, 222, 234, 270, 306], 6544985/10^8, 210582768/10^8⟩
theorem cell5165_ok : cell5165.linearCheck = true ∨ cell5165.check = true :=
  Or.inl (by decide +kernel)

def cell5166 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 23, 23], ![18, 222, 234, 282, 282], 6544985/10^8, 222001825/10^8⟩
theorem cell5166_ok : cell5166.linearCheck = true ∨ cell5166.check = true :=
  Or.inr (by decide +kernel)

def cell5167 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 23, 24], ![18, 222, 234, 282, 294], 6544985/10^8, 213131307/10^8⟩
theorem cell5167_ok : cell5167.linearCheck = true ∨ cell5167.check = true :=
  Or.inr (by decide +kernel)

def cell5168 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 23, 25], ![18, 222, 234, 282, 306], 6544985/10^8, 203452956/10^8⟩
theorem cell5168_ok : cell5168.linearCheck = true ∨ cell5168.check = true :=
  Or.inl (by decide +kernel)

def cell5169 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 42, 44], ![18, 222, 234, 510, 534], 6544985/10^8, 206929462/10^8⟩
theorem cell5169_ok : cell5169.linearCheck = true ∨ cell5169.check = true :=
  Or.inl (by decide +kernel)

def cell5170 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 42, 45], ![18, 222, 234, 510, 546], 6544985/10^8, 213973765/10^8⟩
theorem cell5170_ok : cell5170.linearCheck = true ∨ cell5170.check = true :=
  Or.inr (by decide +kernel)

def cell5171 : QuadraticCell :=
  ⟨48, ![1, 18, 19, 43, 44], ![18, 222, 234, 522, 534], 6544985/10^8, 216540264/10^8⟩
theorem cell5171_ok : cell5171.linearCheck = true ∨ cell5171.check = true :=
  Or.inr (by decide +kernel)

def cell5172 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 32, 36], ![18, 222, 366, 390, 438], 6544985/10^8, 180246714/10^8⟩
theorem cell5172_ok : cell5172.linearCheck = true ∨ cell5172.check = true :=
  Or.inl (by decide +kernel)

def cell5173 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 32, 37], ![18, 222, 366, 390, 450], 6544985/10^8, 180410272/10^8⟩
theorem cell5173_ok : cell5173.linearCheck = true ∨ cell5173.check = true :=
  Or.inl (by decide +kernel)

def cell5174 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 32, 38], ![18, 222, 366, 390, 462], 6544985/10^8, 179810377/10^8⟩
theorem cell5174_ok : cell5174.linearCheck = true ∨ cell5174.check = true :=
  Or.inl (by decide +kernel)

def cell5175 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 32, 39], ![18, 222, 366, 390, 474], 6544985/10^8, 178449691/10^8⟩
theorem cell5175_ok : cell5175.linearCheck = true ∨ cell5175.check = true :=
  Or.inl (by decide +kernel)

def cell5176 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 32, 40], ![18, 222, 366, 390, 486], 6544985/10^8, 176334252/10^8⟩
theorem cell5176_ok : cell5176.linearCheck = true ∨ cell5176.check = true :=
  Or.inl (by decide +kernel)

def cell5177 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 32, 41], ![18, 222, 366, 390, 498], 6544985/10^8, 173473464/10^8⟩
theorem cell5177_ok : cell5177.linearCheck = true ∨ cell5177.check = true :=
  Or.inl (by decide +kernel)

def cell5178 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 33, 36], ![18, 222, 366, 402, 438], 6544985/10^8, 186868831/10^8⟩
theorem cell5178_ok : cell5178.linearCheck = true ∨ cell5178.check = true :=
  Or.inl (by decide +kernel)

def cell5179 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 33, 37], ![18, 222, 366, 402, 450], 6544985/10^8, 187817216/10^8⟩
theorem cell5179_ok : cell5179.linearCheck = true ∨ cell5179.check = true :=
  Or.inl (by decide +kernel)

def cell5180 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 33, 38], ![18, 222, 366, 402, 462], 6544985/10^8, 187964631/10^8⟩
theorem cell5180_ok : cell5180.linearCheck = true ∨ cell5180.check = true :=
  Or.inl (by decide +kernel)

def cell5181 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 33, 39], ![18, 222, 366, 402, 474], 6544985/10^8, 187310434/10^8⟩
theorem cell5181_ok : cell5181.linearCheck = true ∨ cell5181.check = true :=
  Or.inl (by decide +kernel)

def cell5182 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 33, 40], ![18, 222, 366, 402, 486], 6544985/10^8, 185857463/10^8⟩
theorem cell5182_ok : cell5182.linearCheck = true ∨ cell5182.check = true :=
  Or.inl (by decide +kernel)

def cell5183 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 33, 41], ![18, 222, 366, 402, 498], 6544985/10^8, 183612019/10^8⟩
theorem cell5183_ok : cell5183.linearCheck = true ∨ cell5183.check = true :=
  Or.inl (by decide +kernel)

def cell5184 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 34, 38], ![18, 222, 366, 414, 462], 6544985/10^8, 195330602/10^8⟩
theorem cell5184_ok : cell5184.linearCheck = true ∨ cell5184.check = true :=
  Or.inl (by decide +kernel)

def cell5185 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 34, 39], ![18, 222, 366, 414, 474], 6544985/10^8, 195397109/10^8⟩
theorem cell5185_ok : cell5185.linearCheck = true ∨ cell5185.check = true :=
  Or.inl (by decide +kernel)

def cell5186 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 35, 38], ![18, 222, 366, 426, 462], 6544985/10^8, 201874932/10^8⟩
theorem cell5186_ok : cell5186.linearCheck = true ∨ cell5186.check = true :=
  Or.inl (by decide +kernel)

def cell5187 : QuadraticCell :=
  ⟨48, ![1, 18, 30, 35, 39], ![18, 222, 366, 426, 474], 6544985/10^8, 202671737/10^8⟩
theorem cell5187_ok : cell5187.linearCheck = true ∨ cell5187.check = true :=
  Or.inl (by decide +kernel)

def cell5188 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 32, 36], ![18, 222, 378, 390, 438], 6544985/10^8, 189510180/10^8⟩
theorem cell5188_ok : cell5188.linearCheck = true ∨ cell5188.check = true :=
  Or.inl (by decide +kernel)

def cell5189 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 32, 37], ![18, 222, 378, 390, 450], 6544985/10^8, 190302582/10^8⟩
theorem cell5189_ok : cell5189.linearCheck = true ∨ cell5189.check = true :=
  Or.inl (by decide +kernel)

def cell5190 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 32, 38], ![18, 222, 378, 390, 462], 6544985/10^8, 190282159/10^8⟩
theorem cell5190_ok : cell5190.linearCheck = true ∨ cell5190.check = true :=
  Or.inl (by decide +kernel)

def cell5191 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 32, 39], ![18, 222, 378, 390, 474], 6544985/10^8, 189448999/10^8⟩
theorem cell5191_ok : cell5191.linearCheck = true ∨ cell5191.check = true :=
  Or.inl (by decide +kernel)

def cell5192 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 32, 40], ![18, 222, 378, 390, 486], 6544985/10^8, 187806698/10^8⟩
theorem cell5192_ok : cell5192.linearCheck = true ∨ cell5192.check = true :=
  Or.inl (by decide +kernel)

def cell5193 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 32, 41], ![18, 222, 378, 390, 498], 6544985/10^8, 185362346/10^8⟩
theorem cell5193_ok : cell5193.linearCheck = true ∨ cell5193.check = true :=
  Or.inl (by decide +kernel)

def cell5194 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 33, 36], ![18, 222, 378, 402, 438], 6544985/10^8, 196661475/10^8⟩
theorem cell5194_ok : cell5194.linearCheck = true ∨ cell5194.check = true :=
  Or.inl (by decide +kernel)

def cell5195 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 33, 37], ![18, 222, 378, 402, 450], 6544985/10^8, 198174314/10^8⟩
theorem cell5195_ok : cell5195.linearCheck = true ∨ cell5195.check = true :=
  Or.inl (by decide +kernel)

def cell5196 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 33, 38], ![18, 222, 378, 402, 462], 6544985/10^8, 198838567/10^8⟩
theorem cell5196_ok : cell5196.linearCheck = true ∨ cell5196.check = true :=
  Or.inl (by decide +kernel)

def cell5197 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 33, 39], ![18, 222, 378, 402, 474], 6544985/10^8, 198651390/10^8⟩
theorem cell5197_ok : cell5197.linearCheck = true ∨ cell5197.check = true :=
  Or.inl (by decide +kernel)

def cell5198 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 33, 40], ![18, 222, 378, 402, 486], 6544985/10^8, 197613585/10^8⟩
theorem cell5198_ok : cell5198.linearCheck = true ∨ cell5198.check = true :=
  Or.inl (by decide +kernel)

def cell5199 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 33, 41], ![18, 222, 378, 402, 498], 6544985/10^8, 195729598/10^8⟩
theorem cell5199_ok : cell5199.linearCheck = true ∨ cell5199.check = true :=
  Or.inl (by decide +kernel)

def cell5200 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 34, 38], ![18, 222, 378, 414, 462], 6544985/10^8, 206582367/10^8⟩
theorem cell5200_ok : cell5200.linearCheck = true ∨ cell5200.check = true :=
  Or.inl (by decide +kernel)

def cell5201 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 34, 39], ![18, 222, 378, 414, 474], 6544985/10^8, 207058840/10^8⟩
theorem cell5201_ok : cell5201.linearCheck = true ∨ cell5201.check = true :=
  Or.inl (by decide +kernel)

def cell5202 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 35, 38], ![18, 222, 378, 426, 462], 6544985/10^8, 213476174/10^8⟩
theorem cell5202_ok : cell5202.linearCheck = true ∨ cell5202.check = true :=
  Or.inr (by decide +kernel)

def cell5203 : QuadraticCell :=
  ⟨48, ![1, 18, 31, 35, 39], ![18, 222, 378, 426, 474], 6544985/10^8, 214628807/10^8⟩
theorem cell5203_ok : cell5203.linearCheck = true ∨ cell5203.check = true :=
  Or.inr (by decide +kernel)

def cell5204 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 32, 36], ![18, 222, 390, 390, 438], 6544985/10^8, 198003367/10^8⟩
theorem cell5204_ok : cell5204.linearCheck = true ∨ cell5204.check = true :=
  Or.inl (by decide +kernel)

def cell5205 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 32, 37], ![18, 222, 390, 390, 450], 6544985/10^8, 199443695/10^8⟩
theorem cell5205_ok : cell5205.linearCheck = true ∨ cell5205.check = true :=
  Or.inl (by decide +kernel)

def cell5206 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 32, 38], ![18, 222, 390, 390, 462], 6544985/10^8, 200029974/10^8⟩
theorem cell5206_ok : cell5206.linearCheck = true ∨ cell5206.check = true :=
  Or.inl (by decide +kernel)

def cell5207 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 32, 39], ![18, 222, 390, 390, 474], 6544985/10^8, 199759694/10^8⟩
theorem cell5207_ok : cell5207.linearCheck = true ∨ cell5207.check = true :=
  Or.inl (by decide +kernel)

def cell5208 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 32, 40], ![18, 222, 390, 390, 486], 6544985/10^8, 198634012/10^8⟩
theorem cell5208_ok : cell5208.linearCheck = true ∨ cell5208.check = true :=
  Or.inl (by decide +kernel)

def cell5209 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 32, 41], ![18, 222, 390, 390, 498], 6544985/10^8, 196657750/10^8⟩
theorem cell5209_ok : cell5209.linearCheck = true ∨ cell5209.check = true :=
  Or.inl (by decide +kernel)

def cell5210 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 33, 36], ![18, 222, 390, 402, 438], 6544985/10^8, 205684804/10^8⟩
theorem cell5210_ok : cell5210.linearCheck = true ∨ cell5210.check = true :=
  Or.inl (by decide +kernel)

def cell5211 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 33, 37], ![18, 222, 390, 402, 450], 6544985/10^8, 207786071/10^8⟩
theorem cell5211_ok : cell5211.linearCheck = true ∨ cell5211.check = true :=
  Or.inl (by decide +kernel)

def cell5212 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 33, 38], ![18, 222, 390, 402, 462], 6544985/10^8, 208999389/10^8⟩
theorem cell5212_ok : cell5212.linearCheck = true ∨ cell5212.check = true :=
  Or.inl (by decide +kernel)

def cell5213 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 33, 39], ![18, 222, 390, 402, 474], 6544985/10^8, 209319528/10^8⟩
theorem cell5213_ok : cell5213.linearCheck = true ∨ cell5213.check = true :=
  Or.inl (by decide +kernel)

def cell5214 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 33, 40], ![18, 222, 390, 402, 486], 6544985/10^8, 208745113/10^8⟩
theorem cell5214_ok : cell5214.linearCheck = true ∨ cell5214.check = true :=
  Or.inl (by decide +kernel)

def cell5215 : QuadraticCell :=
  ⟨48, ![1, 18, 32, 33, 41], ![18, 222, 390, 402, 498], 6544985/10^8, 207278616/10^8⟩
theorem cell5215_ok : cell5215.linearCheck = true ∨ cell5215.check = true :=
  Or.inl (by decide +kernel)

def cell5216 : QuadraticCell :=
  ⟨48, ![1, 18, 33, 33, 36], ![18, 222, 402, 402, 438], 6544985/10^8, 213890975/10^8⟩
theorem cell5216_ok : cell5216.linearCheck = true ∨ cell5216.check = true :=
  Or.inr (by decide +kernel)

def cell5217 : QuadraticCell :=
  ⟨48, ![1, 18, 33, 33, 37], ![18, 222, 402, 402, 450], 6544985/10^8, 216597601/10^8⟩
theorem cell5217_ok : cell5217.linearCheck = true ∨ cell5217.check = true :=
  Or.inr (by decide +kernel)

def cell5218 : QuadraticCell :=
  ⟨48, ![1, 18, 33, 33, 38], ![18, 222, 402, 402, 462], 6544985/10^8, 218384303/10^8⟩
theorem cell5218_ok : cell5218.linearCheck = true ∨ cell5218.check = true :=
  Or.inr (by decide +kernel)

def cell5219 : QuadraticCell :=
  ⟨48, ![1, 18, 33, 33, 39], ![18, 222, 402, 402, 474], 6544985/10^8, 219243244/10^8⟩
theorem cell5219_ok : cell5219.linearCheck = true ∨ cell5219.check = true :=
  Or.inr (by decide +kernel)

def cell5220 : QuadraticCell :=
  ⟨48, ![1, 18, 33, 33, 40], ![18, 222, 402, 402, 486], 6544985/10^8, 219170661/10^8⟩
theorem cell5220_ok : cell5220.linearCheck = true ∨ cell5220.check = true :=
  Or.inr (by decide +kernel)

def cell5221 : QuadraticCell :=
  ⟨48, ![1, 18, 33, 33, 41], ![18, 222, 402, 402, 498], 6544985/10^8, 218166872/10^8⟩
theorem cell5221_ok : cell5221.linearCheck = true ∨ cell5221.check = true :=
  Or.inr (by decide +kernel)

def cell5222 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 20, 25], ![18, 234, 234, 246, 306], 6544985/10^8, 220139853/10^8⟩
theorem cell5222_ok : cell5222.linearCheck = true ∨ cell5222.check = true :=
  Or.inr (by decide +kernel)

def cell5223 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 21, 24], ![18, 234, 234, 258, 294], 6544985/10^8, 225557577/10^8⟩
theorem cell5223_ok : cell5223.linearCheck = true ∨ cell5223.check = true :=
  Or.inr (by decide +kernel)

def cell5224 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 21, 25], ![18, 234, 234, 258, 306], 6544985/10^8, 215498599/10^8⟩
theorem cell5224_ok : cell5224.linearCheck = true ∨ cell5224.check = true :=
  Or.inr (by decide +kernel)

def cell5225 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 22, 24], ![18, 234, 234, 270, 294], 6544985/10^8, 219547510/10^8⟩
theorem cell5225_ok : cell5225.linearCheck = true ∨ cell5225.check = true :=
  Or.inr (by decide +kernel)

def cell5226 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 22, 25], ![18, 234, 234, 270, 306], 6544985/10^8, 209954021/10^8⟩
theorem cell5226_ok : cell5226.linearCheck = true ∨ cell5226.check = true :=
  Or.inl (by decide +kernel)

def cell5227 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 23, 23], ![18, 234, 234, 282, 282], 6544985/10^8, 220914671/10^8⟩
theorem cell5227_ok : cell5227.linearCheck = true ∨ cell5227.check = true :=
  Or.inr (by decide +kernel)

def cell5228 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 23, 24], ![18, 234, 234, 282, 294], 6544985/10^8, 212638016/10^8⟩
theorem cell5228_ok : cell5228.linearCheck = true ∨ cell5228.check = true :=
  Or.inr (by decide +kernel)

def cell5229 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 23, 25], ![18, 234, 234, 282, 306], 6544985/10^8, 203531455/10^8⟩
theorem cell5229_ok : cell5229.linearCheck = true ∨ cell5229.check = true :=
  Or.inl (by decide +kernel)

def cell5230 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 42, 44], ![18, 234, 234, 510, 534], 6544985/10^8, 197717284/10^8⟩
theorem cell5230_ok : cell5230.linearCheck = true ∨ cell5230.check = true :=
  Or.inl (by decide +kernel)

def cell5231 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 42, 45], ![18, 234, 234, 510, 546], 6544985/10^8, 204270773/10^8⟩
theorem cell5231_ok : cell5231.linearCheck = true ∨ cell5231.check = true :=
  Or.inl (by decide +kernel)

def cell5232 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 43, 44], ![18, 234, 234, 522, 534], 6544985/10^8, 206929462/10^8⟩
theorem cell5232_ok : cell5232.linearCheck = true ∨ cell5232.check = true :=
  Or.inl (by decide +kernel)

def cell5233 : QuadraticCell :=
  ⟨48, ![1, 19, 19, 43, 45], ![18, 234, 234, 522, 546], 6544985/10^8, 213973765/10^8⟩
theorem cell5233_ok : cell5233.linearCheck = true ∨ cell5233.check = true :=
  Or.inr (by decide +kernel)

def cell5234 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 32, 36], ![18, 234, 366, 390, 438], 6544985/10^8, 189928047/10^8⟩
theorem cell5234_ok : cell5234.linearCheck = true ∨ cell5234.check = true :=
  Or.inl (by decide +kernel)

def cell5235 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 32, 37], ![18, 234, 366, 390, 450], 6544985/10^8, 189445706/10^8⟩
theorem cell5235_ok : cell5235.linearCheck = true ∨ cell5235.check = true :=
  Or.inl (by decide +kernel)

def cell5236 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 32, 38], ![18, 234, 366, 390, 462], 6544985/10^8, 188154434/10^8⟩
theorem cell5236_ok : cell5236.linearCheck = true ∨ cell5236.check = true :=
  Or.inl (by decide +kernel)

def cell5237 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 32, 39], ![18, 234, 366, 390, 474], 6544985/10^8, 186059810/10^8⟩
theorem cell5237_ok : cell5237.linearCheck = true ∨ cell5237.check = true :=
  Or.inl (by decide +kernel)

def cell5238 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 32, 40], ![18, 234, 366, 390, 486], 6544985/10^8, 183170884/10^8⟩
theorem cell5238_ok : cell5238.linearCheck = true ∨ cell5238.check = true :=
  Or.inl (by decide +kernel)

def cell5239 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 32, 41], ![18, 234, 366, 390, 498], 6544985/10^8, 179500144/10^8⟩
theorem cell5239_ok : cell5239.linearCheck = true ∨ cell5239.check = true :=
  Or.inl (by decide +kernel)

def cell5240 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 33, 36], ![18, 234, 366, 402, 438], 6544985/10^8, 195997897/10^8⟩
theorem cell5240_ok : cell5240.linearCheck = true ∨ cell5240.check = true :=
  Or.inl (by decide +kernel)

def cell5241 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 33, 37], ![18, 234, 366, 402, 450], 6544985/10^8, 196286899/10^8⟩
theorem cell5241_ok : cell5241.linearCheck = true ∨ cell5241.check = true :=
  Or.inl (by decide +kernel)

def cell5242 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 33, 38], ![18, 234, 366, 402, 462], 6544985/10^8, 195735670/10^8⟩
theorem cell5242_ok : cell5242.linearCheck = true ∨ cell5242.check = true :=
  Or.inl (by decide +kernel)

def cell5243 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 33, 39], ![18, 234, 366, 402, 474], 6544985/10^8, 194346572/10^8⟩
theorem cell5243_ok : cell5243.linearCheck = true ∨ cell5243.check = true :=
  Or.inl (by decide +kernel)

def cell5244 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 33, 40], ![18, 234, 366, 402, 486], 6544985/10^8, 192125561/10^8⟩
theorem cell5244_ok : cell5244.linearCheck = true ∨ cell5244.check = true :=
  Or.inl (by decide +kernel)

def cell5245 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 33, 41], ![18, 234, 366, 402, 498], 6544985/10^8, 189082159/10^8⟩
theorem cell5245_ok : cell5245.linearCheck = true ∨ cell5245.check = true :=
  Or.inl (by decide +kernel)

def cell5246 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 34, 38], ![18, 234, 366, 414, 462], 6544985/10^8, 202496513/10^8⟩
theorem cell5246_ok : cell5246.linearCheck = true ∨ cell5246.check = true :=
  Or.inl (by decide +kernel)

def cell5247 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 34, 39], ![18, 234, 366, 414, 474], 6544985/10^8, 201827811/10^8⟩
theorem cell5247_ok : cell5247.linearCheck = true ∨ cell5247.check = true :=
  Or.inl (by decide +kernel)

def cell5248 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 35, 38], ![18, 234, 366, 426, 462], 6544985/10^8, 208406284/10^8⟩
theorem cell5248_ok : cell5248.linearCheck = true ∨ cell5248.check = true :=
  Or.inl (by decide +kernel)

def cell5249 : QuadraticCell :=
  ⟨48, ![1, 19, 30, 35, 39], ![18, 234, 366, 426, 474], 6544985/10^8, 208468620/10^8⟩
theorem cell5249_ok : cell5249.linearCheck = true ∨ cell5249.check = true :=
  Or.inl (by decide +kernel)

def cell5250 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 32, 36], ![18, 234, 378, 390, 438], 6544985/10^8, 198740770/10^8⟩
theorem cell5250_ok : cell5250.linearCheck = true ∨ cell5250.check = true :=
  Or.inl (by decide +kernel)

def cell5251 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 32, 37], ![18, 234, 378, 390, 450], 6544985/10^8, 198889120/10^8⟩
theorem cell5251_ok : cell5251.linearCheck = true ∨ cell5251.check = true :=
  Or.inl (by decide +kernel)

def cell5252 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 32, 38], ![18, 234, 378, 390, 462], 6544985/10^8, 198185820/10^8⟩
theorem cell5252_ok : cell5252.linearCheck = true ∨ cell5252.check = true :=
  Or.inl (by decide +kernel)

def cell5253 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 32, 39], ![18, 234, 378, 390, 474], 6544985/10^8, 196633883/10^8⟩
theorem cell5253_ok : cell5253.linearCheck = true ∨ cell5253.check = true :=
  Or.inl (by decide +kernel)

def cell5254 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 32, 40], ![18, 234, 378, 390, 486], 6544985/10^8, 194239955/10^8⟩
theorem cell5254_ok : cell5254.linearCheck = true ∨ cell5254.check = true :=
  Or.inl (by decide +kernel)

def cell5255 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 32, 41], ![18, 234, 378, 390, 498], 6544985/10^8, 191014288/10^8⟩
theorem cell5255_ok : cell5255.linearCheck = true ∨ cell5255.check = true :=
  Or.inl (by decide +kernel)

def cell5256 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 33, 36], ![18, 234, 378, 402, 438], 6544985/10^8, 205355671/10^8⟩
theorem cell5256_ok : cell5256.linearCheck = true ∨ cell5256.check = true :=
  Or.inl (by decide +kernel)

def cell5257 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 33, 37], ![18, 234, 378, 402, 450], 6544985/10^8, 206219055/10^8⟩
theorem cell5257_ok : cell5257.linearCheck = true ∨ cell5257.check = true :=
  Or.inl (by decide +kernel)

def cell5258 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 33, 38], ![18, 234, 378, 402, 462], 6544985/10^8, 206200208/10^8⟩
theorem cell5258_ok : cell5258.linearCheck = true ∨ cell5258.check = true :=
  Or.inl (by decide +kernel)

def cell5259 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 33, 39], ![18, 234, 378, 402, 474], 6544985/10^8, 205299212/10^8⟩
theorem cell5259_ok : cell5259.linearCheck = true ∨ cell5259.check = true :=
  Or.inl (by decide +kernel)

def cell5260 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 33, 40], ![18, 234, 378, 402, 486], 6544985/10^8, 203519935/10^8⟩
theorem cell5260_ok : cell5260.linearCheck = true ∨ cell5260.check = true :=
  Or.inl (by decide +kernel)

def cell5261 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 33, 41], ![18, 234, 378, 402, 498], 6544985/10^8, 200870020/10^8⟩
theorem cell5261_ok : cell5261.linearCheck = true ∨ cell5261.check = true :=
  Or.inl (by decide +kernel)

def cell5262 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 34, 38], ![18, 234, 378, 414, 462], 6544985/10^8, 213370729/10^8⟩
theorem cell5262_ok : cell5262.linearCheck = true ∨ cell5262.check = true :=
  Or.inr (by decide +kernel)

def cell5263 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 34, 39], ![18, 234, 378, 414, 474], 6544985/10^8, 213137979/10^8⟩
theorem cell5263_ok : cell5263.linearCheck = true ∨ cell5263.check = true :=
  Or.inr (by decide +kernel)

def cell5264 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 35, 38], ![18, 234, 378, 426, 462], 6544985/10^8, 219662851/10^8⟩
theorem cell5264_ok : cell5264.linearCheck = true ∨ cell5264.check = true :=
  Or.inr (by decide +kernel)

def cell5265 : QuadraticCell :=
  ⟨48, ![1, 19, 31, 35, 39], ![18, 234, 378, 426, 474], 6544985/10^8, 220111011/10^8⟩
theorem cell5265_ok : cell5265.linearCheck = true ∨ cell5265.check = true :=
  Or.inr (by decide +kernel)

def cell5266 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 32, 36], ![18, 234, 390, 390, 438], 6544985/10^8, 206747314/10^8⟩
theorem cell5266_ok : cell5266.linearCheck = true ∨ cell5266.check = true :=
  Or.inl (by decide +kernel)

def cell5267 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 32, 37], ![18, 234, 390, 390, 450], 6544985/10^8, 207545007/10^8⟩
theorem cell5267_ok : cell5267.linearCheck = true ∨ cell5267.check = true :=
  Or.inl (by decide +kernel)

def cell5268 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 32, 38], ![18, 234, 390, 390, 462], 6544985/10^8, 207455160/10^8⟩
theorem cell5268_ok : cell5268.linearCheck = true ∨ cell5268.check = true :=
  Or.inl (by decide +kernel)

def cell5269 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 32, 39], ![18, 234, 390, 390, 474], 6544985/10^8, 206478157/10^8⟩
theorem cell5269_ok : cell5269.linearCheck = true ∨ cell5269.check = true :=
  Or.inl (by decide +kernel)

def cell5270 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 32, 40], ![18, 234, 390, 390, 486], 6544985/10^8, 204618201/10^8⟩
theorem cell5270_ok : cell5270.linearCheck = true ∨ cell5270.check = true :=
  Or.inl (by decide +kernel)

def cell5271 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 32, 41], ![18, 234, 390, 390, 498], 6544985/10^8, 201883290/10^8⟩
theorem cell5271_ok : cell5271.linearCheck = true ∨ cell5271.check = true :=
  Or.inl (by decide +kernel)

def cell5272 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 33, 36], ![18, 234, 390, 402, 438], 6544985/10^8, 213908363/10^8⟩
theorem cell5272_ok : cell5272.linearCheck = true ∨ cell5272.check = true :=
  Or.inr (by decide +kernel)

def cell5273 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 33, 37], ![18, 234, 390, 402, 450], 6544985/10^8, 215368578/10^8⟩
theorem cell5273_ok : cell5273.linearCheck = true ∨ cell5273.check = true :=
  Or.inr (by decide +kernel)

def cell5274 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 33, 38], ![18, 234, 390, 402, 462], 6544985/10^8, 215911620/10^8⟩
theorem cell5274_ok : cell5274.linearCheck = true ∨ cell5274.check = true :=
  Or.inr (by decide +kernel)

def cell5275 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 33, 39], ![18, 234, 390, 402, 474], 6544985/10^8, 215535124/10^8⟩
theorem cell5275_ok : cell5275.linearCheck = true ∨ cell5275.check = true :=
  Or.inr (by decide +kernel)

def cell5276 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 33, 40], ![18, 234, 390, 402, 486], 6544985/10^8, 214240729/10^8⟩
theorem cell5276_ok : cell5276.linearCheck = true ∨ cell5276.check = true :=
  Or.inr (by decide +kernel)

def cell5277 : QuadraticCell :=
  ⟨48, ![1, 19, 32, 33, 41], ![18, 234, 390, 402, 498], 6544985/10^8, 212034071/10^8⟩
theorem cell5277_ok : cell5277.linearCheck = true ∨ cell5277.check = true :=
  Or.inl (by decide +kernel)

def cell5278 : QuadraticCell :=
  ⟨48, ![1, 19, 33, 33, 36], ![18, 234, 402, 402, 438], 6544985/10^8, 221610760/10^8⟩
theorem cell5278_ok : cell5278.linearCheck = true ∨ cell5278.check = true :=
  Or.inr (by decide +kernel)

def cell5279 : QuadraticCell :=
  ⟨48, ![1, 19, 33, 33, 41], ![18, 234, 402, 402, 498], 6544985/10^8, 222490983/10^8⟩
theorem cell5279_ok : cell5279.linearCheck = true ∨ cell5279.check = true :=
  Or.inr (by decide +kernel)

def cell5280 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 32, 36], ![18, 246, 342, 390, 438], 6544985/10^8, 181718886/10^8⟩
theorem cell5280_ok : cell5280.linearCheck = true ∨ cell5280.check = true :=
  Or.inl (by decide +kernel)

def cell5281 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 32, 37], ![18, 246, 342, 390, 450], 6544985/10^8, 179585690/10^8⟩
theorem cell5281_ok : cell5281.linearCheck = true ∨ cell5281.check = true :=
  Or.inl (by decide +kernel)

def cell5282 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 32, 38], ![18, 246, 342, 390, 462], 6544985/10^8, 176690127/10^8⟩
theorem cell5282_ok : cell5282.linearCheck = true ∨ cell5282.check = true :=
  Or.inl (by decide +kernel)

def cell5283 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 32, 39], ![18, 246, 342, 390, 474], 6544985/10^8, 173044928/10^8⟩
theorem cell5283_ok : cell5283.linearCheck = true ∨ cell5283.check = true :=
  Or.inl (by decide +kernel)

def cell5284 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 33, 36], ![18, 246, 342, 402, 438], 6544985/10^8, 186298374/10^8⟩
theorem cell5284_ok : cell5284.linearCheck = true ∨ cell5284.check = true :=
  Or.inl (by decide +kernel)

def cell5285 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 33, 37], ![18, 246, 342, 402, 450], 6544985/10^8, 185020835/10^8⟩
theorem cell5285_ok : cell5285.linearCheck = true ∨ cell5285.check = true :=
  Or.inl (by decide +kernel)

def cell5286 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 33, 38], ![18, 246, 342, 402, 462], 6544985/10^8, 182955132/10^8⟩
theorem cell5286_ok : cell5286.linearCheck = true ∨ cell5286.check = true :=
  Or.inl (by decide +kernel)

def cell5287 : QuadraticCell :=
  ⟨48, ![1, 20, 28, 33, 39], ![18, 246, 342, 402, 474], 6544985/10^8, 180110250/10^8⟩
theorem cell5287_ok : cell5287.linearCheck = true ∨ cell5287.check = true :=
  Or.inl (by decide +kernel)

def cell5288 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 32, 36], ![18, 246, 354, 390, 438], 6544985/10^8, 191722227/10^8⟩
theorem cell5288_ok : cell5288.linearCheck = true ∨ cell5288.check = true :=
  Or.inl (by decide +kernel)

def cell5289 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 32, 37], ![18, 246, 354, 390, 450], 6544985/10^8, 190151996/10^8⟩
theorem cell5289_ok : cell5289.linearCheck = true ∨ cell5289.check = true :=
  Or.inl (by decide +kernel)

def cell5290 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 32, 38], ![18, 246, 354, 390, 462], 6544985/10^8, 187768791/10^8⟩
theorem cell5290_ok : cell5290.linearCheck = true ∨ cell5290.check = true :=
  Or.inl (by decide +kernel)

def cell5291 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 32, 39], ![18, 246, 354, 390, 474], 6544985/10^8, 184582866/10^8⟩
theorem cell5291_ok : cell5291.linearCheck = true ∨ cell5291.check = true :=
  Or.inl (by decide +kernel)

def cell5292 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 33, 36], ![18, 246, 354, 402, 438], 6544985/10^8, 196822513/10^8⟩
theorem cell5292_ok : cell5292.linearCheck = true ∨ cell5292.check = true :=
  Or.inl (by decide +kernel)

def cell5293 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 33, 37], ![18, 246, 354, 402, 450], 6544985/10^8, 196050579/10^8⟩
theorem cell5293_ok : cell5293.linearCheck = true ∨ cell5293.check = true :=
  Or.inl (by decide +kernel)

def cell5294 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 33, 38], ![18, 246, 354, 402, 462], 6544985/10^8, 194439340/10^8⟩
theorem cell5294_ok : cell5294.linearCheck = true ∨ cell5294.check = true :=
  Or.inl (by decide +kernel)

def cell5295 : QuadraticCell :=
  ⟨48, ![1, 20, 29, 33, 39], ![18, 246, 354, 402, 474], 6544985/10^8, 191995698/10^8⟩
theorem cell5295_ok : cell5295.linearCheck = true ∨ cell5295.check = true :=
  Or.inl (by decide +kernel)

def cell5296 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 34], ![18, 246, 366, 366, 414], 6544985/10^8, 189644774/10^8⟩
theorem cell5296_ok : cell5296.linearCheck = true ∨ cell5296.check = true :=
  Or.inl (by decide +kernel)

def cell5297 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 35], ![18, 246, 366, 366, 426], 6544985/10^8, 188817376/10^8⟩
theorem cell5297_ok : cell5297.linearCheck = true ∨ cell5297.check = true :=
  Or.inl (by decide +kernel)

def cell5298 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 36], ![18, 246, 366, 366, 438], 6544985/10^8, 187183840/10^8⟩
theorem cell5298_ok : cell5298.linearCheck = true ∨ cell5298.check = true :=
  Or.inl (by decide +kernel)

def cell5299 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 37], ![18, 246, 366, 366, 450], 6544985/10^8, 184751225/10^8⟩
theorem cell5299_ok : cell5299.linearCheck = true ∨ cell5299.check = true :=
  Or.inl (by decide +kernel)

def cell5300 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 38], ![18, 246, 366, 366, 462], 6544985/10^8, 181530046/10^8⟩
theorem cell5300_ok : cell5300.linearCheck = true ∨ cell5300.check = true :=
  Or.inl (by decide +kernel)

def cell5301 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 39], ![18, 246, 366, 366, 474], 6544985/10^8, 177534236/10^8⟩
theorem cell5301_ok : cell5301.linearCheck = true ∨ cell5301.check = true :=
  Or.inl (by decide +kernel)

def cell5302 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 40], ![18, 246, 366, 366, 486], 6544985/10^8, 172781095/10^8⟩
theorem cell5302_ok : cell5302.linearCheck = true ∨ cell5302.check = true :=
  Or.inl (by decide +kernel)

def cell5303 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 30, 41], ![18, 246, 366, 366, 498], 6544985/10^8, 167291223/10^8⟩
theorem cell5303_ok : cell5303.linearCheck = true ∨ cell5303.check = true :=
  Or.inl (by decide +kernel)

def cell5304 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 34], ![18, 246, 366, 378, 414], 6544985/10^8, 195411631/10^8⟩
theorem cell5304_ok : cell5304.linearCheck = true ∨ cell5304.check = true :=
  Or.inl (by decide +kernel)

def cell5305 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 35], ![18, 246, 366, 378, 426], 6544985/10^8, 195368691/10^8⟩
theorem cell5305_ok : cell5305.linearCheck = true ∨ cell5305.check = true :=
  Or.inl (by decide +kernel)

def cell5306 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 36], ![18, 246, 366, 378, 438], 6544985/10^8, 194489598/10^8⟩
theorem cell5306_ok : cell5306.linearCheck = true ∨ cell5306.check = true :=
  Or.inl (by decide +kernel)

def cell5307 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 37], ![18, 246, 366, 378, 450], 6544985/10^8, 192778123/10^8⟩
theorem cell5307_ok : cell5307.linearCheck = true ∨ cell5307.check = true :=
  Or.inl (by decide +kernel)

def cell5308 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 38], ![18, 246, 366, 378, 462], 6544985/10^8, 190241607/10^8⟩
theorem cell5308_ok : cell5308.linearCheck = true ∨ cell5308.check = true :=
  Or.inl (by decide +kernel)

def cell5309 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 39], ![18, 246, 366, 378, 474], 6544985/10^8, 186890929/10^8⟩
theorem cell5309_ok : cell5309.linearCheck = true ∨ cell5309.check = true :=
  Or.inl (by decide +kernel)

def cell5310 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 40], ![18, 246, 366, 378, 486], 6544985/10^8, 182740465/10^8⟩
theorem cell5310_ok : cell5310.linearCheck = true ∨ cell5310.check = true :=
  Or.inl (by decide +kernel)

def cell5311 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 31, 41], ![18, 246, 366, 378, 498], 6544985/10^8, 177808024/10^8⟩
theorem cell5311_ok : cell5311.linearCheck = true ∨ cell5311.check = true :=
  Or.inl (by decide +kernel)

def cell5312 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 32, 36], ![18, 246, 366, 390, 438], 6544985/10^8, 200975816/10^8⟩
theorem cell5312_ok : cell5312.linearCheck = true ∨ cell5312.check = true :=
  Or.inl (by decide +kernel)

def cell5313 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 32, 37], ![18, 246, 366, 390, 450], 6544985/10^8, 199999924/10^8⟩
theorem cell5313_ok : cell5313.linearCheck = true ∨ cell5313.check = true :=
  Or.inl (by decide +kernel)

def cell5314 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 32, 38], ![18, 246, 366, 390, 462], 6544985/10^8, 198167630/10^8⟩
theorem cell5314_ok : cell5314.linearCheck = true ∨ cell5314.check = true :=
  Or.inl (by decide +kernel)

def cell5315 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 32, 39], ![18, 246, 366, 390, 474], 6544985/10^8, 195486780/10^8⟩
theorem cell5315_ok : cell5315.linearCheck = true ∨ cell5315.check = true :=
  Or.inl (by decide +kernel)

def cell5316 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 32, 40], ![18, 246, 366, 390, 486], 6544985/10^8, 191968857/10^8⟩
theorem cell5316_ok : cell5316.linearCheck = true ∨ cell5316.check = true :=
  Or.inl (by decide +kernel)

def cell5317 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 32, 41], ![18, 246, 366, 390, 498], 6544985/10^8, 187628928/10^8⟩
theorem cell5317_ok : cell5317.linearCheck = true ∨ cell5317.check = true :=
  Or.inl (by decide +kernel)

def cell5318 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 33, 36], ![18, 246, 366, 402, 438], 6544985/10^8, 206613467/10^8⟩
theorem cell5318_ok : cell5318.linearCheck = true ∨ cell5318.check = true :=
  Or.inl (by decide +kernel)

def cell5319 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 33, 37], ![18, 246, 366, 402, 450], 6544985/10^8, 206383561/10^8⟩
theorem cell5319_ok : cell5319.linearCheck = true ∨ cell5319.check = true :=
  Or.inl (by decide +kernel)

def cell5320 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 33, 38], ![18, 246, 366, 402, 462], 6544985/10^8, 205270807/10^8⟩
theorem cell5320_ok : cell5320.linearCheck = true ∨ cell5320.check = true :=
  Or.inl (by decide +kernel)

def cell5321 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 33, 39], ![18, 246, 366, 402, 474], 6544985/10^8, 203279983/10^8⟩
theorem cell5321_ok : cell5321.linearCheck = true ∨ cell5321.check = true :=
  Or.inl (by decide +kernel)

def cell5322 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 33, 40], ![18, 246, 366, 402, 486], 6544985/10^8, 200419645/10^8⟩
theorem cell5322_ok : cell5322.linearCheck = true ∨ cell5322.check = true :=
  Or.inl (by decide +kernel)

def cell5323 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 33, 41], ![18, 246, 366, 402, 498], 6544985/10^8, 196702082/10^8⟩
theorem cell5323_ok : cell5323.linearCheck = true ∨ cell5323.check = true :=
  Or.inl (by decide +kernel)

def cell5324 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 34, 38], ![18, 246, 366, 414, 462], 6544985/10^8, 211518131/10^8⟩
theorem cell5324_ok : cell5324.linearCheck = true ∨ cell5324.check = true :=
  Or.inl (by decide +kernel)

def cell5325 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 34, 39], ![18, 246, 366, 414, 474], 6544985/10^8, 210233341/10^8⟩
theorem cell5325_ok : cell5325.linearCheck = true ∨ cell5325.check = true :=
  Or.inl (by decide +kernel)

def cell5326 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 35, 38], ![18, 246, 366, 426, 462], 6544985/10^8, 216880854/10^8⟩
theorem cell5326_ok : cell5326.linearCheck = true ∨ cell5326.check = true :=
  Or.inr (by decide +kernel)

def cell5327 : QuadraticCell :=
  ⟨48, ![1, 20, 30, 35, 39], ![18, 246, 366, 426, 474], 6544985/10^8, 216314126/10^8⟩
theorem cell5327_ok : cell5327.linearCheck = true ∨ cell5327.check = true :=
  Or.inr (by decide +kernel)

def cell5328 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 34], ![18, 246, 378, 378, 414], 6544985/10^8, 201862519/10^8⟩
theorem cell5328_ok : cell5328.linearCheck = true ∨ cell5328.check = true :=
  Or.inl (by decide +kernel)

def cell5329 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 35], ![18, 246, 378, 378, 426], 6544985/10^8, 202553833/10^8⟩
theorem cell5329_ok : cell5329.linearCheck = true ∨ cell5329.check = true :=
  Or.inl (by decide +kernel)

def cell5330 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 36], ![18, 246, 378, 378, 438], 6544985/10^8, 202377922/10^8⟩
theorem cell5330_ok : cell5330.linearCheck = true ∨ cell5330.check = true :=
  Or.inl (by decide +kernel)

def cell5331 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 37], ![18, 246, 378, 378, 450], 6544985/10^8, 201335542/10^8⟩
theorem cell5331_ok : cell5331.linearCheck = true ∨ cell5331.check = true :=
  Or.inl (by decide +kernel)

def cell5332 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 38], ![18, 246, 378, 378, 462], 6544985/10^8, 199431156/10^8⟩
theorem cell5332_ok : cell5332.linearCheck = true ∨ cell5332.check = true :=
  Or.inl (by decide +kernel)

def cell5333 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 39], ![18, 246, 378, 378, 474], 6544985/10^8, 196672924/10^8⟩
theorem cell5333_ok : cell5333.linearCheck = true ∨ cell5333.check = true :=
  Or.inl (by decide +kernel)

def cell5334 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 40], ![18, 246, 378, 378, 486], 6544985/10^8, 193072664/10^8⟩
theorem cell5334_ok : cell5334.linearCheck = true ∨ cell5334.check = true :=
  Or.inl (by decide +kernel)

def cell5335 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 31, 41], ![18, 246, 378, 378, 498], 6544985/10^8, 188645803/10^8⟩
theorem cell5335_ok : cell5335.linearCheck = true ∨ cell5335.check = true :=
  Or.inl (by decide +kernel)

def cell5336 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 32, 36], ![18, 246, 378, 390, 438], 6544985/10^8, 209430600/10^8⟩
theorem cell5336_ok : cell5336.linearCheck = true ∨ cell5336.check = true :=
  Or.inl (by decide +kernel)

def cell5337 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 32, 37], ![18, 246, 378, 390, 450], 6544985/10^8, 209073774/10^8⟩
theorem cell5337_ok : cell5337.linearCheck = true ∨ cell5337.check = true :=
  Or.inl (by decide +kernel)

def cell5338 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 32, 38], ![18, 246, 378, 390, 462], 6544985/10^8, 207823493/10^8⟩
theorem cell5338_ok : cell5338.linearCheck = true ∨ cell5338.check = true :=
  Or.inl (by decide +kernel)

def cell5339 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 32, 39], ![18, 246, 378, 390, 474], 6544985/10^8, 205685145/10^8⟩
theorem cell5339_ok : cell5339.linearCheck = true ∨ cell5339.check = true :=
  Or.inl (by decide +kernel)

def cell5340 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 32, 40], ![18, 246, 378, 390, 486], 6544985/10^8, 202667946/10^8⟩
theorem cell5340_ok : cell5340.linearCheck = true ∨ cell5340.check = true :=
  Or.inl (by decide +kernel)

def cell5341 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 32, 41], ![18, 246, 378, 390, 498], 6544985/10^8, 198784904/10^8⟩
theorem cell5341_ok : cell5341.linearCheck = true ∨ cell5341.check = true :=
  Or.inl (by decide +kernel)

def cell5342 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 33, 36], ![18, 246, 378, 402, 438], 6544985/10^8, 215614395/10^8⟩
theorem cell5342_ok : cell5342.linearCheck = true ∨ cell5342.check = true :=
  Or.inr (by decide +kernel)

def cell5343 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 33, 37], ![18, 246, 378, 402, 450], 6544985/10^8, 215955071/10^8⟩
theorem cell5343_ok : cell5343.linearCheck = true ∨ cell5343.check = true :=
  Or.inr (by decide +kernel)

def cell5344 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 33, 38], ![18, 246, 378, 402, 462], 6544985/10^8, 215376053/10^8⟩
theorem cell5344_ok : cell5344.linearCheck = true ∨ cell5344.check = true :=
  Or.inr (by decide +kernel)

def cell5345 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 33, 39], ![18, 246, 378, 402, 474], 6544985/10^8, 213879860/10^8⟩
theorem cell5345_ok : cell5345.linearCheck = true ∨ cell5345.check = true :=
  Or.inr (by decide +kernel)

def cell5346 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 33, 40], ![18, 246, 378, 402, 486], 6544985/10^8, 211473009/10^8⟩
theorem cell5346_ok : cell5346.linearCheck = true ∨ cell5346.check = true :=
  Or.inl (by decide +kernel)

def cell5347 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 33, 41], ![18, 246, 378, 402, 498], 6544985/10^8, 208165986/10^8⟩
theorem cell5347_ok : cell5347.linearCheck = true ∨ cell5347.check = true :=
  Or.inl (by decide +kernel)

def cell5348 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 34, 38], ![18, 246, 378, 414, 462], 6544985/10^8, 222051383/10^8⟩
theorem cell5348_ok : cell5348.linearCheck = true ∨ cell5348.check = true :=
  Or.inr (by decide +kernel)

def cell5349 : QuadraticCell :=
  ⟨48, ![1, 20, 31, 34, 39], ![18, 246, 378, 414, 474], 6544985/10^8, 221214957/10^8⟩
theorem cell5349_ok : cell5349.linearCheck = true ∨ cell5349.check = true :=
  Or.inr (by decide +kernel)

def cell5350 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 34], ![18, 246, 390, 390, 414], 6544985/10^8, 213715597/10^8⟩
theorem cell5350_ok : cell5350.linearCheck = true ∨ cell5350.check = true :=
  Or.inr (by decide +kernel)

def cell5351 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 35], ![18, 246, 390, 390, 426], 6544985/10^8, 215838478/10^8⟩
theorem cell5351_ok : cell5351.linearCheck = true ∨ cell5351.check = true :=
  Or.inr (by decide +kernel)

def cell5352 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 36], ![18, 246, 390, 390, 438], 6544985/10^8, 217043162/10^8⟩
theorem cell5352_ok : cell5352.linearCheck = true ∨ cell5352.check = true :=
  Or.inr (by decide +kernel)

def cell5353 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 37], ![18, 246, 390, 390, 450], 6544985/10^8, 217324391/10^8⟩
theorem cell5353_ok : cell5353.linearCheck = true ∨ cell5353.check = true :=
  Or.inr (by decide +kernel)

def cell5354 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 38], ![18, 246, 390, 390, 462], 6544985/10^8, 216680937/10^8⟩
theorem cell5354_ok : cell5354.linearCheck = true ∨ cell5354.check = true :=
  Or.inr (by decide +kernel)

def cell5355 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 39], ![18, 246, 390, 390, 474], 6544985/10^8, 215115607/10^8⟩
theorem cell5355_ok : cell5355.linearCheck = true ∨ cell5355.check = true :=
  Or.inr (by decide +kernel)

def cell5356 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 40], ![18, 246, 390, 390, 486], 6544985/10^8, 212635238/10^8⟩
theorem cell5356_ok : cell5356.linearCheck = true ∨ cell5356.check = true :=
  Or.inr (by decide +kernel)

def cell5357 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 32, 41], ![18, 246, 390, 390, 498], 6544985/10^8, 209250669/10^8⟩
theorem cell5357_ok : cell5357.linearCheck = true ∨ cell5357.check = true :=
  Or.inl (by decide +kernel)

def cell5358 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 33, 34], ![18, 246, 390, 402, 414], 6544985/10^8, 219078351/10^8⟩
theorem cell5358_ok : cell5358.linearCheck = true ∨ cell5358.check = true :=
  Or.inr (by decide +kernel)

def cell5359 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 33, 35], ![18, 246, 390, 402, 426], 6544985/10^8, 221895833/10^8⟩
theorem cell5359_ok : cell5359.linearCheck = true ∨ cell5359.check = true :=
  Or.inr (by decide +kernel)

def cell5360 : QuadraticCell :=
  ⟨48, ![1, 20, 32, 33, 41], ![18, 246, 390, 402, 498], 6544985/10^8, 218958353/10^8⟩
theorem cell5360_ok : cell5360.linearCheck = true ∨ cell5360.check = true :=
  Or.inr (by decide +kernel)

def cell5361 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 32, 36], ![18, 258, 342, 390, 438], 6544985/10^8, 194162942/10^8⟩
theorem cell5361_ok : cell5361.linearCheck = true ∨ cell5361.check = true :=
  Or.inl (by decide +kernel)

def cell5362 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 32, 37], ![18, 258, 342, 390, 450], 6544985/10^8, 191722226/10^8⟩
theorem cell5362_ok : cell5362.linearCheck = true ∨ cell5362.check = true :=
  Or.inl (by decide +kernel)

def cell5363 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 32, 38], ![18, 258, 342, 390, 462], 6544985/10^8, 188460795/10^8⟩
theorem cell5363_ok : cell5363.linearCheck = true ∨ cell5363.check = true :=
  Or.inl (by decide +kernel)

def cell5364 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 32, 39], ![18, 258, 342, 390, 474], 6544985/10^8, 184392629/10^8⟩
theorem cell5364_ok : cell5364.linearCheck = true ∨ cell5364.check = true :=
  Or.inl (by decide +kernel)

def cell5365 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 33, 36], ![18, 258, 342, 402, 438], 6544985/10^8, 198455483/10^8⟩
theorem cell5365_ok : cell5365.linearCheck = true ∨ cell5365.check = true :=
  Or.inl (by decide +kernel)

def cell5366 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 33, 37], ![18, 258, 342, 402, 450], 6544985/10^8, 196822512/10^8⟩
theorem cell5366_ok : cell5366.linearCheck = true ∨ cell5366.check = true :=
  Or.inl (by decide +kernel)

def cell5367 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 33, 38], ![18, 258, 342, 402, 462], 6544985/10^8, 194346727/10^8⟩
theorem cell5367_ok : cell5367.linearCheck = true ∨ cell5367.check = true :=
  Or.inl (by decide +kernel)

def cell5368 : QuadraticCell :=
  ⟨48, ![1, 21, 28, 33, 39], ![18, 258, 342, 402, 474], 6544985/10^8, 191038731/10^8⟩
theorem cell5368_ok : cell5368.linearCheck = true ∨ cell5368.check = true :=
  Or.inl (by decide +kernel)

def cell5369 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 32, 36], ![18, 258, 354, 390, 438], 6544985/10^8, 203975512/10^8⟩
theorem cell5369_ok : cell5369.linearCheck = true ∨ cell5369.check = true :=
  Or.inl (by decide +kernel)

def cell5370 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 32, 37], ![18, 258, 354, 390, 450], 6544985/10^8, 202077402/10^8⟩
theorem cell5370_ok : cell5370.linearCheck = true ∨ cell5370.check = true :=
  Or.inl (by decide +kernel)

def cell5371 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 32, 38], ![18, 258, 354, 390, 462], 6544985/10^8, 199314555/10^8⟩
theorem cell5371_ok : cell5371.linearCheck = true ∨ cell5371.check = true :=
  Or.inl (by decide +kernel)

def cell5372 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 32, 39], ![18, 258, 354, 390, 474], 6544985/10^8, 195698829/10^8⟩
theorem cell5372_ok : cell5372.linearCheck = true ∨ cell5372.check = true :=
  Or.inl (by decide +kernel)

def cell5373 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 33, 36], ![18, 258, 354, 402, 438], 6544985/10^8, 208776673/10^8⟩
theorem cell5373_ok : cell5373.linearCheck = true ∨ cell5373.check = true :=
  Or.inl (by decide +kernel)

def cell5374 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 33, 37], ![18, 258, 354, 402, 450], 6544985/10^8, 207637483/10^8⟩
theorem cell5374_ok : cell5374.linearCheck = true ∨ cell5374.check = true :=
  Or.inl (by decide +kernel)

def cell5375 : QuadraticCell :=
  ⟨48, ![1, 21, 29, 33, 38], ![18, 258, 354, 402, 462], 6544985/10^8, 205610870/10^8⟩
theorem cell5375_ok : cell5375.linearCheck = true ∨ cell5375.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell4992, cell4993, cell4994, cell4995, cell4996, cell4997, cell4998, cell4999, cell5000, cell5001, cell5002, cell5003]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4992_ok
  · exact cell4993_ok
  · exact cell4994_ok
  · exact cell4995_ok
  · exact cell4996_ok
  · exact cell4997_ok
  · exact cell4998_ok
  · exact cell4999_ok
  · exact cell5000_ok
  · exact cell5001_ok
  · exact cell5002_ok
  · exact cell5003_ok

def part1 : List QuadraticCell := [cell5004, cell5005, cell5006, cell5007, cell5008, cell5009, cell5010, cell5011, cell5012, cell5013, cell5014, cell5015]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5004_ok
  · exact cell5005_ok
  · exact cell5006_ok
  · exact cell5007_ok
  · exact cell5008_ok
  · exact cell5009_ok
  · exact cell5010_ok
  · exact cell5011_ok
  · exact cell5012_ok
  · exact cell5013_ok
  · exact cell5014_ok
  · exact cell5015_ok

def part2 : List QuadraticCell := [cell5016, cell5017, cell5018, cell5019, cell5020, cell5021, cell5022, cell5023, cell5024, cell5025, cell5026, cell5027]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5016_ok
  · exact cell5017_ok
  · exact cell5018_ok
  · exact cell5019_ok
  · exact cell5020_ok
  · exact cell5021_ok
  · exact cell5022_ok
  · exact cell5023_ok
  · exact cell5024_ok
  · exact cell5025_ok
  · exact cell5026_ok
  · exact cell5027_ok

def part3 : List QuadraticCell := [cell5028, cell5029, cell5030, cell5031, cell5032, cell5033, cell5034, cell5035, cell5036, cell5037, cell5038, cell5039]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5028_ok
  · exact cell5029_ok
  · exact cell5030_ok
  · exact cell5031_ok
  · exact cell5032_ok
  · exact cell5033_ok
  · exact cell5034_ok
  · exact cell5035_ok
  · exact cell5036_ok
  · exact cell5037_ok
  · exact cell5038_ok
  · exact cell5039_ok

def part4 : List QuadraticCell := [cell5040, cell5041, cell5042, cell5043, cell5044, cell5045, cell5046, cell5047, cell5048, cell5049, cell5050, cell5051]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5040_ok
  · exact cell5041_ok
  · exact cell5042_ok
  · exact cell5043_ok
  · exact cell5044_ok
  · exact cell5045_ok
  · exact cell5046_ok
  · exact cell5047_ok
  · exact cell5048_ok
  · exact cell5049_ok
  · exact cell5050_ok
  · exact cell5051_ok

def part5 : List QuadraticCell := [cell5052, cell5053, cell5054, cell5055, cell5056, cell5057, cell5058, cell5059, cell5060, cell5061, cell5062, cell5063]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5052_ok
  · exact cell5053_ok
  · exact cell5054_ok
  · exact cell5055_ok
  · exact cell5056_ok
  · exact cell5057_ok
  · exact cell5058_ok
  · exact cell5059_ok
  · exact cell5060_ok
  · exact cell5061_ok
  · exact cell5062_ok
  · exact cell5063_ok

def part6 : List QuadraticCell := [cell5064, cell5065, cell5066, cell5067, cell5068, cell5069, cell5070, cell5071, cell5072, cell5073, cell5074, cell5075]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5064_ok
  · exact cell5065_ok
  · exact cell5066_ok
  · exact cell5067_ok
  · exact cell5068_ok
  · exact cell5069_ok
  · exact cell5070_ok
  · exact cell5071_ok
  · exact cell5072_ok
  · exact cell5073_ok
  · exact cell5074_ok
  · exact cell5075_ok

def part7 : List QuadraticCell := [cell5076, cell5077, cell5078, cell5079, cell5080, cell5081, cell5082, cell5083, cell5084, cell5085, cell5086, cell5087]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5076_ok
  · exact cell5077_ok
  · exact cell5078_ok
  · exact cell5079_ok
  · exact cell5080_ok
  · exact cell5081_ok
  · exact cell5082_ok
  · exact cell5083_ok
  · exact cell5084_ok
  · exact cell5085_ok
  · exact cell5086_ok
  · exact cell5087_ok

def part8 : List QuadraticCell := [cell5088, cell5089, cell5090, cell5091, cell5092, cell5093, cell5094, cell5095, cell5096, cell5097, cell5098, cell5099]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5088_ok
  · exact cell5089_ok
  · exact cell5090_ok
  · exact cell5091_ok
  · exact cell5092_ok
  · exact cell5093_ok
  · exact cell5094_ok
  · exact cell5095_ok
  · exact cell5096_ok
  · exact cell5097_ok
  · exact cell5098_ok
  · exact cell5099_ok

def part9 : List QuadraticCell := [cell5100, cell5101, cell5102, cell5103, cell5104, cell5105, cell5106, cell5107, cell5108, cell5109, cell5110, cell5111]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5100_ok
  · exact cell5101_ok
  · exact cell5102_ok
  · exact cell5103_ok
  · exact cell5104_ok
  · exact cell5105_ok
  · exact cell5106_ok
  · exact cell5107_ok
  · exact cell5108_ok
  · exact cell5109_ok
  · exact cell5110_ok
  · exact cell5111_ok

def part10 : List QuadraticCell := [cell5112, cell5113, cell5114, cell5115, cell5116, cell5117, cell5118, cell5119, cell5120, cell5121, cell5122, cell5123]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5112_ok
  · exact cell5113_ok
  · exact cell5114_ok
  · exact cell5115_ok
  · exact cell5116_ok
  · exact cell5117_ok
  · exact cell5118_ok
  · exact cell5119_ok
  · exact cell5120_ok
  · exact cell5121_ok
  · exact cell5122_ok
  · exact cell5123_ok

def part11 : List QuadraticCell := [cell5124, cell5125, cell5126, cell5127, cell5128, cell5129, cell5130, cell5131, cell5132, cell5133, cell5134, cell5135]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5124_ok
  · exact cell5125_ok
  · exact cell5126_ok
  · exact cell5127_ok
  · exact cell5128_ok
  · exact cell5129_ok
  · exact cell5130_ok
  · exact cell5131_ok
  · exact cell5132_ok
  · exact cell5133_ok
  · exact cell5134_ok
  · exact cell5135_ok

def part12 : List QuadraticCell := [cell5136, cell5137, cell5138, cell5139, cell5140, cell5141, cell5142, cell5143, cell5144, cell5145, cell5146, cell5147]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5136_ok
  · exact cell5137_ok
  · exact cell5138_ok
  · exact cell5139_ok
  · exact cell5140_ok
  · exact cell5141_ok
  · exact cell5142_ok
  · exact cell5143_ok
  · exact cell5144_ok
  · exact cell5145_ok
  · exact cell5146_ok
  · exact cell5147_ok

def part13 : List QuadraticCell := [cell5148, cell5149, cell5150, cell5151, cell5152, cell5153, cell5154, cell5155, cell5156, cell5157, cell5158, cell5159]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5148_ok
  · exact cell5149_ok
  · exact cell5150_ok
  · exact cell5151_ok
  · exact cell5152_ok
  · exact cell5153_ok
  · exact cell5154_ok
  · exact cell5155_ok
  · exact cell5156_ok
  · exact cell5157_ok
  · exact cell5158_ok
  · exact cell5159_ok

def part14 : List QuadraticCell := [cell5160, cell5161, cell5162, cell5163, cell5164, cell5165, cell5166, cell5167, cell5168, cell5169, cell5170, cell5171]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5160_ok
  · exact cell5161_ok
  · exact cell5162_ok
  · exact cell5163_ok
  · exact cell5164_ok
  · exact cell5165_ok
  · exact cell5166_ok
  · exact cell5167_ok
  · exact cell5168_ok
  · exact cell5169_ok
  · exact cell5170_ok
  · exact cell5171_ok

def part15 : List QuadraticCell := [cell5172, cell5173, cell5174, cell5175, cell5176, cell5177, cell5178, cell5179, cell5180, cell5181, cell5182, cell5183]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5172_ok
  · exact cell5173_ok
  · exact cell5174_ok
  · exact cell5175_ok
  · exact cell5176_ok
  · exact cell5177_ok
  · exact cell5178_ok
  · exact cell5179_ok
  · exact cell5180_ok
  · exact cell5181_ok
  · exact cell5182_ok
  · exact cell5183_ok

def part16 : List QuadraticCell := [cell5184, cell5185, cell5186, cell5187, cell5188, cell5189, cell5190, cell5191, cell5192, cell5193, cell5194, cell5195]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5184_ok
  · exact cell5185_ok
  · exact cell5186_ok
  · exact cell5187_ok
  · exact cell5188_ok
  · exact cell5189_ok
  · exact cell5190_ok
  · exact cell5191_ok
  · exact cell5192_ok
  · exact cell5193_ok
  · exact cell5194_ok
  · exact cell5195_ok

def part17 : List QuadraticCell := [cell5196, cell5197, cell5198, cell5199, cell5200, cell5201, cell5202, cell5203, cell5204, cell5205, cell5206, cell5207]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5196_ok
  · exact cell5197_ok
  · exact cell5198_ok
  · exact cell5199_ok
  · exact cell5200_ok
  · exact cell5201_ok
  · exact cell5202_ok
  · exact cell5203_ok
  · exact cell5204_ok
  · exact cell5205_ok
  · exact cell5206_ok
  · exact cell5207_ok

def part18 : List QuadraticCell := [cell5208, cell5209, cell5210, cell5211, cell5212, cell5213, cell5214, cell5215, cell5216, cell5217, cell5218, cell5219]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5208_ok
  · exact cell5209_ok
  · exact cell5210_ok
  · exact cell5211_ok
  · exact cell5212_ok
  · exact cell5213_ok
  · exact cell5214_ok
  · exact cell5215_ok
  · exact cell5216_ok
  · exact cell5217_ok
  · exact cell5218_ok
  · exact cell5219_ok

def part19 : List QuadraticCell := [cell5220, cell5221, cell5222, cell5223, cell5224, cell5225, cell5226, cell5227, cell5228, cell5229, cell5230, cell5231]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5220_ok
  · exact cell5221_ok
  · exact cell5222_ok
  · exact cell5223_ok
  · exact cell5224_ok
  · exact cell5225_ok
  · exact cell5226_ok
  · exact cell5227_ok
  · exact cell5228_ok
  · exact cell5229_ok
  · exact cell5230_ok
  · exact cell5231_ok

def part20 : List QuadraticCell := [cell5232, cell5233, cell5234, cell5235, cell5236, cell5237, cell5238, cell5239, cell5240, cell5241, cell5242, cell5243]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5232_ok
  · exact cell5233_ok
  · exact cell5234_ok
  · exact cell5235_ok
  · exact cell5236_ok
  · exact cell5237_ok
  · exact cell5238_ok
  · exact cell5239_ok
  · exact cell5240_ok
  · exact cell5241_ok
  · exact cell5242_ok
  · exact cell5243_ok

def part21 : List QuadraticCell := [cell5244, cell5245, cell5246, cell5247, cell5248, cell5249, cell5250, cell5251, cell5252, cell5253, cell5254, cell5255]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5244_ok
  · exact cell5245_ok
  · exact cell5246_ok
  · exact cell5247_ok
  · exact cell5248_ok
  · exact cell5249_ok
  · exact cell5250_ok
  · exact cell5251_ok
  · exact cell5252_ok
  · exact cell5253_ok
  · exact cell5254_ok
  · exact cell5255_ok

def part22 : List QuadraticCell := [cell5256, cell5257, cell5258, cell5259, cell5260, cell5261, cell5262, cell5263, cell5264, cell5265, cell5266, cell5267]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5256_ok
  · exact cell5257_ok
  · exact cell5258_ok
  · exact cell5259_ok
  · exact cell5260_ok
  · exact cell5261_ok
  · exact cell5262_ok
  · exact cell5263_ok
  · exact cell5264_ok
  · exact cell5265_ok
  · exact cell5266_ok
  · exact cell5267_ok

def part23 : List QuadraticCell := [cell5268, cell5269, cell5270, cell5271, cell5272, cell5273, cell5274, cell5275, cell5276, cell5277, cell5278, cell5279]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5268_ok
  · exact cell5269_ok
  · exact cell5270_ok
  · exact cell5271_ok
  · exact cell5272_ok
  · exact cell5273_ok
  · exact cell5274_ok
  · exact cell5275_ok
  · exact cell5276_ok
  · exact cell5277_ok
  · exact cell5278_ok
  · exact cell5279_ok

def part24 : List QuadraticCell := [cell5280, cell5281, cell5282, cell5283, cell5284, cell5285, cell5286, cell5287, cell5288, cell5289, cell5290, cell5291]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5280_ok
  · exact cell5281_ok
  · exact cell5282_ok
  · exact cell5283_ok
  · exact cell5284_ok
  · exact cell5285_ok
  · exact cell5286_ok
  · exact cell5287_ok
  · exact cell5288_ok
  · exact cell5289_ok
  · exact cell5290_ok
  · exact cell5291_ok

def part25 : List QuadraticCell := [cell5292, cell5293, cell5294, cell5295, cell5296, cell5297, cell5298, cell5299, cell5300, cell5301, cell5302, cell5303]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5292_ok
  · exact cell5293_ok
  · exact cell5294_ok
  · exact cell5295_ok
  · exact cell5296_ok
  · exact cell5297_ok
  · exact cell5298_ok
  · exact cell5299_ok
  · exact cell5300_ok
  · exact cell5301_ok
  · exact cell5302_ok
  · exact cell5303_ok

def part26 : List QuadraticCell := [cell5304, cell5305, cell5306, cell5307, cell5308, cell5309, cell5310, cell5311, cell5312, cell5313, cell5314, cell5315]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5304_ok
  · exact cell5305_ok
  · exact cell5306_ok
  · exact cell5307_ok
  · exact cell5308_ok
  · exact cell5309_ok
  · exact cell5310_ok
  · exact cell5311_ok
  · exact cell5312_ok
  · exact cell5313_ok
  · exact cell5314_ok
  · exact cell5315_ok

def part27 : List QuadraticCell := [cell5316, cell5317, cell5318, cell5319, cell5320, cell5321, cell5322, cell5323, cell5324, cell5325, cell5326, cell5327]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5316_ok
  · exact cell5317_ok
  · exact cell5318_ok
  · exact cell5319_ok
  · exact cell5320_ok
  · exact cell5321_ok
  · exact cell5322_ok
  · exact cell5323_ok
  · exact cell5324_ok
  · exact cell5325_ok
  · exact cell5326_ok
  · exact cell5327_ok

def part28 : List QuadraticCell := [cell5328, cell5329, cell5330, cell5331, cell5332, cell5333, cell5334, cell5335, cell5336, cell5337, cell5338, cell5339]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5328_ok
  · exact cell5329_ok
  · exact cell5330_ok
  · exact cell5331_ok
  · exact cell5332_ok
  · exact cell5333_ok
  · exact cell5334_ok
  · exact cell5335_ok
  · exact cell5336_ok
  · exact cell5337_ok
  · exact cell5338_ok
  · exact cell5339_ok

def part29 : List QuadraticCell := [cell5340, cell5341, cell5342, cell5343, cell5344, cell5345, cell5346, cell5347, cell5348, cell5349, cell5350, cell5351]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5340_ok
  · exact cell5341_ok
  · exact cell5342_ok
  · exact cell5343_ok
  · exact cell5344_ok
  · exact cell5345_ok
  · exact cell5346_ok
  · exact cell5347_ok
  · exact cell5348_ok
  · exact cell5349_ok
  · exact cell5350_ok
  · exact cell5351_ok

def part30 : List QuadraticCell := [cell5352, cell5353, cell5354, cell5355, cell5356, cell5357, cell5358, cell5359, cell5360, cell5361, cell5362, cell5363]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5352_ok
  · exact cell5353_ok
  · exact cell5354_ok
  · exact cell5355_ok
  · exact cell5356_ok
  · exact cell5357_ok
  · exact cell5358_ok
  · exact cell5359_ok
  · exact cell5360_ok
  · exact cell5361_ok
  · exact cell5362_ok
  · exact cell5363_ok

def part31 : List QuadraticCell := [cell5364, cell5365, cell5366, cell5367, cell5368, cell5369, cell5370, cell5371, cell5372, cell5373, cell5374, cell5375]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5364_ok
  · exact cell5365_ok
  · exact cell5366_ok
  · exact cell5367_ok
  · exact cell5368_ok
  · exact cell5369_ok
  · exact cell5370_ok
  · exact cell5371_ok
  · exact cell5372_ok
  · exact cell5373_ok
  · exact cell5374_ok
  · exact cell5375_ok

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
end Profiles48_4992_5376
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_4992_5376.all_physical
