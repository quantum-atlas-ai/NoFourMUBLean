module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_9984_10368

def cell9984 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 23, 23], ![78, 114, 138, 282, 282], 6544985/10^8, 282788555/10^8⟩
theorem cell9984_ok : cell9984.linearCheck = true ∨ cell9984.check = true :=
  Or.inl (by decide +kernel)

def cell9985 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 23, 24], ![78, 114, 138, 282, 294], 6544985/10^8, 269710113/10^8⟩
theorem cell9985_ok : cell9985.linearCheck = true ∨ cell9985.check = true :=
  Or.inr (by decide +kernel)

def cell9986 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 24, 27], ![78, 114, 138, 294, 330], 6544985/10^8, 219417058/10^8⟩
theorem cell9986_ok : cell9986.linearCheck = true ∨ cell9986.check = true :=
  Or.inr (by decide +kernel)

def cell9987 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 25, 26], ![78, 114, 138, 306, 318], 6544985/10^8, 218331579/10^8⟩
theorem cell9987_ok : cell9987.linearCheck = true ∨ cell9987.check = true :=
  Or.inr (by decide +kernel)

def cell9988 : QuadraticCell :=
  ⟨48, ![6, 9, 11, 25, 27], ![78, 114, 138, 306, 330], 6544985/10^8, 206613467/10^8⟩
theorem cell9988_ok : cell9988.linearCheck = true ∨ cell9988.check = true :=
  Or.inl (by decide +kernel)

def cell9989 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 22, 22], ![78, 114, 150, 270, 270], 6544985/10^8, 308715505/10^8⟩
theorem cell9989_ok : cell9989.linearCheck = true ∨ cell9989.check = true :=
  Or.inl (by decide +kernel)

def cell9990 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 22, 23], ![78, 114, 150, 270, 282], 6544985/10^8, 295779892/10^8⟩
theorem cell9990_ok : cell9990.linearCheck = true ∨ cell9990.check = true :=
  Or.inl (by decide +kernel)

def cell9991 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 22, 24], ![78, 114, 150, 270, 294], 6544985/10^8, 282702397/10^8⟩
theorem cell9991_ok : cell9991.linearCheck = true ∨ cell9991.check = true :=
  Or.inl (by decide +kernel)

def cell9992 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 22, 25], ![78, 114, 150, 270, 306], 6544985/10^8, 269702440/10^8⟩
theorem cell9992_ok : cell9992.linearCheck = true ∨ cell9992.check = true :=
  Or.inr (by decide +kernel)

def cell9993 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 23, 23], ![78, 114, 150, 282, 282], 6544985/10^8, 282857618/10^8⟩
theorem cell9993_ok : cell9993.linearCheck = true ∨ cell9993.check = true :=
  Or.inl (by decide +kernel)

def cell9994 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 23, 24], ![78, 114, 150, 282, 294], 6544985/10^8, 269782525/10^8⟩
theorem cell9994_ok : cell9994.linearCheck = true ∨ cell9994.check = true :=
  Or.inr (by decide +kernel)

def cell9995 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 24, 27], ![78, 114, 150, 294, 330], 6544985/10^8, 218903445/10^8⟩
theorem cell9995_ok : cell9995.linearCheck = true ∨ cell9995.check = true :=
  Or.inr (by decide +kernel)

def cell9996 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 25, 26], ![78, 114, 150, 306, 318], 6544985/10^8, 218013396/10^8⟩
theorem cell9996_ok : cell9996.linearCheck = true ∨ cell9996.check = true :=
  Or.inr (by decide +kernel)

def cell9997 : QuadraticCell :=
  ⟨48, ![6, 9, 12, 25, 27], ![78, 114, 150, 306, 330], 6544985/10^8, 205959537/10^8⟩
theorem cell9997_ok : cell9997.linearCheck = true ∨ cell9997.check = true :=
  Or.inl (by decide +kernel)

def cell9998 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 22, 22], ![78, 114, 162, 270, 270], 6544985/10^8, 307476999/10^8⟩
theorem cell9998_ok : cell9998.linearCheck = true ∨ cell9998.check = true :=
  Or.inl (by decide +kernel)

def cell9999 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 22, 23], ![78, 114, 162, 270, 282], 6544985/10^8, 294637330/10^8⟩
theorem cell9999_ok : cell9999.linearCheck = true ∨ cell9999.check = true :=
  Or.inl (by decide +kernel)

def cell10000 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 22, 24], ![78, 114, 162, 270, 294], 6544985/10^8, 281586085/10^8⟩
theorem cell10000_ok : cell10000.linearCheck = true ∨ cell10000.check = true :=
  Or.inl (by decide +kernel)

def cell10001 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 23, 23], ![78, 114, 162, 282, 282], 6544985/10^8, 281819823/10^8⟩
theorem cell10001_ok : cell10001.linearCheck = true ∨ cell10001.check = true :=
  Or.inl (by decide +kernel)

def cell10002 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 24, 27], ![78, 114, 162, 294, 330], 6544985/10^8, 217459873/10^8⟩
theorem cell10002_ok : cell10002.linearCheck = true ∨ cell10002.check = true :=
  Or.inr (by decide +kernel)

def cell10003 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 25, 26], ![78, 114, 162, 306, 318], 6544985/10^8, 216768283/10^8⟩
theorem cell10003_ok : cell10003.linearCheck = true ∨ cell10003.check = true :=
  Or.inr (by decide +kernel)

def cell10004 : QuadraticCell :=
  ⟨48, ![6, 9, 13, 25, 27], ![78, 114, 162, 306, 330], 6544985/10^8, 204424580/10^8⟩
theorem cell10004_ok : cell10004.linearCheck = true ∨ cell10004.check = true :=
  Or.inl (by decide +kernel)

def cell10005 : QuadraticCell :=
  ⟨48, ![6, 9, 14, 22, 24], ![78, 114, 174, 270, 294], 6544985/10^8, 279369396/10^8⟩
theorem cell10005_ok : cell10005.linearCheck = true ∨ cell10005.check = true :=
  Or.inl (by decide +kernel)

def cell10006 : QuadraticCell :=
  ⟨48, ![6, 9, 14, 24, 27], ![78, 114, 174, 294, 330], 6544985/10^8, 215092673/10^8⟩
theorem cell10006_ok : cell10006.linearCheck = true ∨ cell10006.check = true :=
  Or.inr (by decide +kernel)

def cell10007 : QuadraticCell :=
  ⟨48, ![6, 9, 14, 25, 26], ![78, 114, 174, 306, 318], 6544985/10^8, 214601685/10^8⟩
theorem cell10007_ok : cell10007.linearCheck = true ∨ cell10007.check = true :=
  Or.inr (by decide +kernel)

def cell10008 : QuadraticCell :=
  ⟨48, ![6, 9, 14, 25, 27], ![78, 114, 174, 306, 330], 6544985/10^8, 202015190/10^8⟩
theorem cell10008_ok : cell10008.linearCheck = true ∨ cell10008.check = true :=
  Or.inl (by decide +kernel)

def cell10009 : QuadraticCell :=
  ⟨48, ![6, 9, 15, 22, 24], ![78, 114, 186, 270, 294], 6544985/10^8, 276064355/10^8⟩
theorem cell10009_ok : cell10009.linearCheck = true ∨ cell10009.check = true :=
  Or.inr (by decide +kernel)

def cell10010 : QuadraticCell :=
  ⟨48, ![6, 9, 15, 24, 27], ![78, 114, 186, 294, 330], 6544985/10^8, 211812234/10^8⟩
theorem cell10010_ok : cell10010.linearCheck = true ∨ cell10010.check = true :=
  Or.inl (by decide +kernel)

def cell10011 : QuadraticCell :=
  ⟨48, ![6, 9, 15, 25, 26], ![78, 114, 186, 306, 318], 6544985/10^8, 211523089/10^8⟩
theorem cell10011_ok : cell10011.linearCheck = true ∨ cell10011.check = true :=
  Or.inl (by decide +kernel)

def cell10012 : QuadraticCell :=
  ⟨48, ![6, 9, 15, 25, 27], ![78, 114, 186, 306, 330], 6544985/10^8, 198741719/10^8⟩
theorem cell10012_ok : cell10012.linearCheck = true ∨ cell10012.check = true :=
  Or.inl (by decide +kernel)

def cell10013 : QuadraticCell :=
  ⟨48, ![6, 9, 15, 36, 38], ![78, 114, 186, 438, 462], 6544985/10^8, 203237337/10^8⟩
theorem cell10013_ok : cell10013.linearCheck = true ∨ cell10013.check = true :=
  Or.inl (by decide +kernel)

def cell10014 : QuadraticCell :=
  ⟨48, ![6, 9, 16, 24, 27], ![78, 114, 198, 294, 330], 6544985/10^8, 207632974/10^8⟩
theorem cell10014_ok : cell10014.linearCheck = true ∨ cell10014.check = true :=
  Or.inl (by decide +kernel)

def cell10015 : QuadraticCell :=
  ⟨48, ![6, 9, 16, 25, 26], ![78, 114, 198, 306, 318], 6544985/10^8, 207545986/10^8⟩
theorem cell10015_ok : cell10015.linearCheck = true ∨ cell10015.check = true :=
  Or.inl (by decide +kernel)

def cell10016 : QuadraticCell :=
  ⟨48, ![6, 9, 16, 25, 27], ![78, 114, 198, 306, 330], 6544985/10^8, 194618233/10^8⟩
theorem cell10016_ok : cell10016.linearCheck = true ∨ cell10016.check = true :=
  Or.inl (by decide +kernel)

def cell10017 : QuadraticCell :=
  ⟨48, ![6, 9, 16, 36, 38], ![78, 114, 198, 438, 462], 6544985/10^8, 190428603/10^8⟩
theorem cell10017_ok : cell10017.linearCheck = true ∨ cell10017.check = true :=
  Or.inl (by decide +kernel)

def cell10018 : QuadraticCell :=
  ⟨48, ![6, 9, 16, 36, 39], ![78, 114, 198, 438, 474], 6544985/10^8, 203469882/10^8⟩
theorem cell10018_ok : cell10018.linearCheck = true ∨ cell10018.check = true :=
  Or.inl (by decide +kernel)

def cell10019 : QuadraticCell :=
  ⟨48, ![6, 9, 16, 37, 38], ![78, 114, 198, 450, 462], 6544985/10^8, 203307856/10^8⟩
theorem cell10019_ok : cell10019.linearCheck = true ∨ cell10019.check = true :=
  Or.inl (by decide +kernel)

def cell10020 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 24, 26], ![78, 114, 210, 294, 318], 6544985/10^8, 215585240/10^8⟩
theorem cell10020_ok : cell10020.linearCheck = true ∨ cell10020.check = true :=
  Or.inr (by decide +kernel)

def cell10021 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 24, 27], ![78, 114, 210, 294, 330], 6544985/10^8, 202573296/10^8⟩
theorem cell10021_ok : cell10021.linearCheck = true ∨ cell10021.check = true :=
  Or.inl (by decide +kernel)

def cell10022 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 25, 26], ![78, 114, 210, 306, 318], 6544985/10^8, 202687835/10^8⟩
theorem cell10022_ok : cell10022.linearCheck = true ∨ cell10022.check = true :=
  Or.inl (by decide +kernel)

def cell10023 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 25, 27], ![78, 114, 210, 306, 330], 6544985/10^8, 189662458/10^8⟩
theorem cell10023_ok : cell10023.linearCheck = true ∨ cell10023.check = true :=
  Or.inl (by decide +kernel)

def cell10024 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 36, 38], ![78, 114, 210, 438, 462], 6544985/10^8, 178159542/10^8⟩
theorem cell10024_ok : cell10024.linearCheck = true ∨ cell10024.check = true :=
  Or.inl (by decide +kernel)

def cell10025 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 36, 39], ![78, 114, 210, 438, 474], 6544985/10^8, 191173266/10^8⟩
theorem cell10025_ok : cell10025.linearCheck = true ∨ cell10025.check = true :=
  Or.inl (by decide +kernel)

def cell10026 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 37, 38], ![78, 114, 210, 450, 462], 6544985/10^8, 191090280/10^8⟩
theorem cell10026_ok : cell10026.linearCheck = true ∨ cell10026.check = true :=
  Or.inl (by decide +kernel)

def cell10027 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 37, 39], ![78, 114, 210, 450, 474], 6544985/10^8, 204089283/10^8⟩
theorem cell10027_ok : cell10027.linearCheck = true ∨ cell10027.check = true :=
  Or.inl (by decide +kernel)

def cell10028 : QuadraticCell :=
  ⟨48, ![6, 9, 17, 38, 38], ![78, 114, 210, 462, 462], 6544985/10^8, 204169460/10^8⟩
theorem cell10028_ok : cell10028.linearCheck = true ∨ cell10028.check = true :=
  Or.inl (by decide +kernel)

def cell10029 : QuadraticCell :=
  ⟨48, ![6, 9, 18, 38, 38], ![78, 114, 222, 462, 462], 6544985/10^8, 192853827/10^8⟩
theorem cell10029_ok : cell10029.linearCheck = true ∨ cell10029.check = true :=
  Or.inl (by decide +kernel)

def cell10030 : QuadraticCell :=
  ⟨48, ![6, 9, 18, 38, 39], ![78, 114, 222, 462, 474], 6544985/10^8, 205797619/10^8⟩
theorem cell10030_ok : cell10030.linearCheck = true ∨ cell10030.check = true :=
  Or.inl (by decide +kernel)

def cell10031 : QuadraticCell :=
  ⟨48, ![6, 9, 19, 38, 38], ![78, 114, 234, 462, 462], 6544985/10^8, 182808844/10^8⟩
theorem cell10031_ok : cell10031.linearCheck = true ∨ cell10031.check = true :=
  Or.inl (by decide +kernel)

def cell10032 : QuadraticCell :=
  ⟨48, ![6, 9, 19, 38, 39], ![78, 114, 234, 462, 474], 6544985/10^8, 195659848/10^8⟩
theorem cell10032_ok : cell10032.linearCheck = true ∨ cell10032.check = true :=
  Or.inl (by decide +kernel)

def cell10033 : QuadraticCell :=
  ⟨48, ![6, 9, 19, 38, 40], ![78, 114, 234, 462, 486], 6544985/10^8, 208146916/10^8⟩
theorem cell10033_ok : cell10033.linearCheck = true ∨ cell10033.check = true :=
  Or.inl (by decide +kernel)

def cell10034 : QuadraticCell :=
  ⟨48, ![6, 9, 19, 39, 39], ![78, 114, 234, 474, 474], 6544985/10^8, 208539408/10^8⟩
theorem cell10034_ok : cell10034.linearCheck = true ∨ cell10034.check = true :=
  Or.inl (by decide +kernel)

def cell10035 : QuadraticCell :=
  ⟨48, ![6, 9, 20, 38, 40], ![78, 114, 246, 462, 486], 6544985/10^8, 199417591/10^8⟩
theorem cell10035_ok : cell10035.linearCheck = true ∨ cell10035.check = true :=
  Or.inl (by decide +kernel)

def cell10036 : QuadraticCell :=
  ⟨48, ![6, 9, 20, 38, 41], ![78, 114, 246, 462, 498], 6544985/10^8, 211153889/10^8⟩
theorem cell10036_ok : cell10036.linearCheck = true ∨ cell10036.check = true :=
  Or.inl (by decide +kernel)

def cell10037 : QuadraticCell :=
  ⟨48, ![6, 9, 20, 39, 40], ![78, 114, 246, 474, 486], 6544985/10^8, 212228820/10^8⟩
theorem cell10037_ok : cell10037.linearCheck = true ∨ cell10037.check = true :=
  Or.inr (by decide +kernel)

def cell10038 : QuadraticCell :=
  ⟨48, ![6, 9, 21, 38, 40], ![78, 114, 258, 462, 486], 6544985/10^8, 192610396/10^8⟩
theorem cell10038_ok : cell10038.linearCheck = true ∨ cell10038.check = true :=
  Or.inl (by decide +kernel)

def cell10039 : QuadraticCell :=
  ⟨48, ![6, 9, 21, 38, 41], ![78, 114, 258, 462, 498], 6544985/10^8, 204012242/10^8⟩
theorem cell10039_ok : cell10039.linearCheck = true ∨ cell10039.check = true :=
  Or.inl (by decide +kernel)

def cell10040 : QuadraticCell :=
  ⟨48, ![6, 9, 21, 39, 40], ![78, 114, 258, 474, 486], 6544985/10^8, 205257119/10^8⟩
theorem cell10040_ok : cell10040.linearCheck = true ∨ cell10040.check = true :=
  Or.inl (by decide +kernel)

def cell10041 : QuadraticCell :=
  ⟨48, ![6, 9, 21, 40, 40], ![78, 114, 258, 486, 486], 6544985/10^8, 217454552/10^8⟩
theorem cell10041_ok : cell10041.linearCheck = true ∨ cell10041.check = true :=
  Or.inr (by decide +kernel)

def cell10042 : QuadraticCell :=
  ⟨48, ![6, 9, 22, 38, 40], ![78, 114, 270, 462, 486], 6544985/10^8, 188055752/10^8⟩
theorem cell10042_ok : cell10042.linearCheck = true ∨ cell10042.check = true :=
  Or.inl (by decide +kernel)

def cell10043 : QuadraticCell :=
  ⟨48, ![6, 9, 22, 38, 41], ![78, 114, 270, 462, 498], 6544985/10^8, 199036948/10^8⟩
theorem cell10043_ok : cell10043.linearCheck = true ∨ cell10043.check = true :=
  Or.inl (by decide +kernel)

def cell10044 : QuadraticCell :=
  ⟨48, ![6, 9, 22, 39, 40], ![78, 114, 270, 474, 486], 6544985/10^8, 200470359/10^8⟩
theorem cell10044_ok : cell10044.linearCheck = true ∨ cell10044.check = true :=
  Or.inl (by decide +kernel)

def cell10045 : QuadraticCell :=
  ⟨48, ![6, 9, 23, 38, 40], ![78, 114, 282, 462, 486], 6544985/10^8, 185999048/10^8⟩
theorem cell10045_ok : cell10045.linearCheck = true ∨ cell10045.check = true :=
  Or.inl (by decide +kernel)

def cell10046 : QuadraticCell :=
  ⟨48, ![6, 9, 23, 38, 41], ![78, 114, 282, 462, 498], 6544985/10^8, 196480052/10^8⟩
theorem cell10046_ok : cell10046.linearCheck = true ∨ cell10046.check = true :=
  Or.inl (by decide +kernel)

def cell10047 : QuadraticCell :=
  ⟨48, ![6, 9, 23, 39, 40], ![78, 114, 282, 474, 486], 6544985/10^8, 198110934/10^8⟩
theorem cell10047_ok : cell10047.linearCheck = true ∨ cell10047.check = true :=
  Or.inl (by decide +kernel)

def cell10048 : QuadraticCell :=
  ⟨48, ![6, 9, 24, 38, 40], ![78, 114, 294, 462, 486], 6544985/10^8, 186558215/10^8⟩
theorem cell10048_ok : cell10048.linearCheck = true ∨ cell10048.check = true :=
  Or.inl (by decide +kernel)

def cell10049 : QuadraticCell :=
  ⟨48, ![6, 9, 24, 39, 40], ![78, 114, 294, 474, 486], 6544985/10^8, 198306095/10^8⟩
theorem cell10049_ok : cell10049.linearCheck = true ∨ cell10049.check = true :=
  Or.inl (by decide +kernel)

def cell10050 : QuadraticCell :=
  ⟨48, ![6, 9, 25, 38, 40], ![78, 114, 306, 462, 486], 6544985/10^8, 189700728/10^8⟩
theorem cell10050_ok : cell10050.linearCheck = true ∨ cell10050.check = true :=
  Or.inl (by decide +kernel)

def cell10051 : QuadraticCell :=
  ⟨48, ![6, 9, 25, 39, 40], ![78, 114, 306, 474, 486], 6544985/10^8, 201045111/10^8⟩
theorem cell10051_ok : cell10051.linearCheck = true ∨ cell10051.check = true :=
  Or.inl (by decide +kernel)

def cell10052 : QuadraticCell :=
  ⟨48, ![6, 9, 26, 38, 38], ![78, 114, 318, 462, 462], 6544985/10^8, 175449146/10^8⟩
theorem cell10052_ok : cell10052.linearCheck = true ∨ cell10052.check = true :=
  Or.inl (by decide +kernel)

def cell10053 : QuadraticCell :=
  ⟨48, ![6, 9, 26, 38, 39], ![78, 114, 318, 462, 474], 6544985/10^8, 185712205/10^8⟩
theorem cell10053_ok : cell10053.linearCheck = true ∨ cell10053.check = true :=
  Or.inl (by decide +kernel)

def cell10054 : QuadraticCell :=
  ⟨48, ![6, 9, 26, 38, 40], ![78, 114, 318, 462, 486], 6544985/10^8, 195250124/10^8⟩
theorem cell10054_ok : cell10054.linearCheck = true ∨ cell10054.check = true :=
  Or.inl (by decide +kernel)

def cell10055 : QuadraticCell :=
  ⟨48, ![6, 9, 26, 39, 39], ![78, 114, 318, 474, 474], 6544985/10^8, 196310593/10^8⟩
theorem cell10055_ok : cell10055.linearCheck = true ∨ cell10055.check = true :=
  Or.inl (by decide +kernel)

def cell10056 : QuadraticCell :=
  ⟨48, ![6, 9, 26, 39, 40], ![78, 114, 318, 474, 486], 6544985/10^8, 206181266/10^8⟩
theorem cell10056_ok : cell10056.linearCheck = true ∨ cell10056.check = true :=
  Or.inl (by decide +kernel)

def cell10057 : QuadraticCell :=
  ⟨48, ![6, 9, 27, 38, 38], ![78, 114, 330, 462, 462], 6544985/10^8, 184066859/10^8⟩
theorem cell10057_ok : cell10057.linearCheck = true ∨ cell10057.check = true :=
  Or.inl (by decide +kernel)

def cell10058 : QuadraticCell :=
  ⟨48, ![6, 9, 27, 38, 39], ![78, 114, 330, 462, 474], 6544985/10^8, 193874261/10^8⟩
theorem cell10058_ok : cell10058.linearCheck = true ∨ cell10058.check = true :=
  Or.inl (by decide +kernel)

def cell10059 : QuadraticCell :=
  ⟨48, ![6, 9, 27, 38, 40], ![78, 114, 330, 462, 486], 6544985/10^8, 202919073/10^8⟩
theorem cell10059_ok : cell10059.linearCheck = true ∨ cell10059.check = true :=
  Or.inl (by decide +kernel)

def cell10060 : QuadraticCell :=
  ⟨48, ![6, 9, 27, 39, 39], ![78, 114, 330, 474, 474], 6544985/10^8, 204049148/10^8⟩
theorem cell10060_ok : cell10060.linearCheck = true ∨ cell10060.check = true :=
  Or.inl (by decide +kernel)

def cell10061 : QuadraticCell :=
  ⟨48, ![6, 9, 27, 39, 40], ![78, 114, 330, 474, 486], 6544985/10^8, 213457850/10^8⟩
theorem cell10061_ok : cell10061.linearCheck = true ∨ cell10061.check = true :=
  Or.inr (by decide +kernel)

def cell10062 : QuadraticCell :=
  ⟨48, ![6, 9, 28, 38, 38], ![78, 114, 342, 462, 462], 6544985/10^8, 194305245/10^8⟩
theorem cell10062_ok : cell10062.linearCheck = true ∨ cell10062.check = true :=
  Or.inl (by decide +kernel)

def cell10063 : QuadraticCell :=
  ⟨48, ![6, 9, 28, 38, 39], ![78, 114, 342, 462, 474], 6544985/10^8, 203729761/10^8⟩
theorem cell10063_ok : cell10063.linearCheck = true ∨ cell10063.check = true :=
  Or.inl (by decide +kernel)

def cell10064 : QuadraticCell :=
  ⟨48, ![6, 9, 28, 38, 40], ![78, 114, 342, 462, 486], 6544985/10^8, 212355213/10^8⟩
theorem cell10064_ok : cell10064.linearCheck = true ∨ cell10064.check = true :=
  Or.inr (by decide +kernel)

def cell10065 : QuadraticCell :=
  ⟨48, ![6, 9, 28, 39, 39], ![78, 114, 342, 474, 474], 6544985/10^8, 213539945/10^8⟩
theorem cell10065_ok : cell10065.linearCheck = true ∨ cell10065.check = true :=
  Or.inr (by decide +kernel)

def cell10066 : QuadraticCell :=
  ⟨48, ![6, 9, 29, 38, 38], ![78, 114, 354, 462, 462], 6544985/10^8, 205761702/10^8⟩
theorem cell10066_ok : cell10066.linearCheck = true ∨ cell10066.check = true :=
  Or.inl (by decide +kernel)

def cell10067 : QuadraticCell :=
  ⟨48, ![6, 9, 29, 38, 39], ![78, 114, 354, 462, 474], 6544985/10^8, 214890052/10^8⟩
theorem cell10067_ok : cell10067.linearCheck = true ∨ cell10067.check = true :=
  Or.inr (by decide +kernel)

def cell10068 : QuadraticCell :=
  ⟨48, ![6, 10, 14, 24, 27], ![78, 126, 174, 294, 330], 6544985/10^8, 220178175/10^8⟩
theorem cell10068_ok : cell10068.linearCheck = true ∨ cell10068.check = true :=
  Or.inr (by decide +kernel)

def cell10069 : QuadraticCell :=
  ⟨48, ![6, 10, 14, 25, 26], ![78, 126, 174, 306, 318], 6544985/10^8, 219874553/10^8⟩
theorem cell10069_ok : cell10069.linearCheck = true ∨ cell10069.check = true :=
  Or.inr (by decide +kernel)

def cell10070 : QuadraticCell :=
  ⟨48, ![6, 10, 14, 25, 27], ![78, 126, 174, 306, 330], 6544985/10^8, 207105653/10^8⟩
theorem cell10070_ok : cell10070.linearCheck = true ∨ cell10070.check = true :=
  Or.inl (by decide +kernel)

def cell10071 : QuadraticCell :=
  ⟨48, ![6, 10, 14, 26, 26], ![78, 126, 174, 318, 318], 6544985/10^8, 206839861/10^8⟩
theorem cell10071_ok : cell10071.linearCheck = true ∨ cell10071.check = true :=
  Or.inl (by decide +kernel)

def cell10072 : QuadraticCell :=
  ⟨48, ![6, 10, 14, 26, 27], ![78, 126, 174, 318, 330], 6544985/10^8, 194087450/10^8⟩
theorem cell10072_ok : cell10072.linearCheck = true ∨ cell10072.check = true :=
  Or.inl (by decide +kernel)

def cell10073 : QuadraticCell :=
  ⟨48, ![6, 10, 14, 27, 27], ![78, 126, 174, 330, 330], 6544985/10^8, 181381791/10^8⟩
theorem cell10073_ok : cell10073.linearCheck = true ∨ cell10073.check = true :=
  Or.inl (by decide +kernel)

def cell10074 : QuadraticCell :=
  ⟨48, ![6, 10, 15, 24, 27], ![78, 126, 186, 294, 330], 6544985/10^8, 217599363/10^8⟩
theorem cell10074_ok : cell10074.linearCheck = true ∨ cell10074.check = true :=
  Or.inr (by decide +kernel)

def cell10075 : QuadraticCell :=
  ⟨48, ![6, 10, 15, 25, 26], ![78, 126, 186, 306, 318], 6544985/10^8, 217495846/10^8⟩
theorem cell10075_ok : cell10075.linearCheck = true ∨ cell10075.check = true :=
  Or.inr (by decide +kernel)

def cell10076 : QuadraticCell :=
  ⟨48, ![6, 10, 15, 25, 27], ![78, 126, 186, 306, 330], 6544985/10^8, 204578530/10^8⟩
theorem cell10076_ok : cell10076.linearCheck = true ∨ cell10076.check = true :=
  Or.inl (by decide +kernel)

def cell10077 : QuadraticCell :=
  ⟨48, ![6, 10, 15, 26, 26], ![78, 126, 186, 318, 318], 6544985/10^8, 204418734/10^8⟩
theorem cell10077_ok : cell10077.linearCheck = true ∨ cell10077.check = true :=
  Or.inl (by decide +kernel)

def cell10078 : QuadraticCell :=
  ⟨48, ![6, 10, 15, 26, 27], ![78, 126, 186, 318, 330], 6544985/10^8, 191505167/10^8⟩
theorem cell10078_ok : cell10078.linearCheck = true ∨ cell10078.check = true :=
  Or.inl (by decide +kernel)

def cell10079 : QuadraticCell :=
  ⟨48, ![6, 10, 15, 27, 27], ![78, 126, 186, 330, 330], 6544985/10^8, 178615913/10^8⟩
theorem cell10079_ok : cell10079.linearCheck = true ∨ cell10079.check = true :=
  Or.inl (by decide +kernel)

def cell10080 : QuadraticCell :=
  ⟨48, ![6, 10, 16, 26, 26], ![78, 126, 198, 318, 318], 6544985/10^8, 201124049/10^8⟩
theorem cell10080_ok : cell10080.linearCheck = true ∨ cell10080.check = true :=
  Or.inl (by decide +kernel)

def cell10081 : QuadraticCell :=
  ⟨48, ![6, 10, 16, 26, 27], ![78, 126, 198, 318, 330], 6544985/10^8, 188103057/10^8⟩
theorem cell10081_ok : cell10081.linearCheck = true ∨ cell10081.check = true :=
  Or.inl (by decide +kernel)

def cell10082 : QuadraticCell :=
  ⟨48, ![6, 10, 16, 27, 27], ![78, 126, 198, 330, 330], 6544985/10^8, 175090954/10^8⟩
theorem cell10082_ok : cell10082.linearCheck = true ∨ cell10082.check = true :=
  Or.inl (by decide +kernel)

def cell10083 : QuadraticCell :=
  ⟨48, ![6, 10, 17, 26, 26], ![78, 126, 210, 318, 318], 6544985/10^8, 196970005/10^8⟩
theorem cell10083_ok : cell10083.linearCheck = true ∨ cell10083.check = true :=
  Or.inl (by decide +kernel)

def cell10084 : QuadraticCell :=
  ⟨48, ![6, 10, 17, 26, 27], ![78, 126, 210, 318, 330], 6544985/10^8, 183895702/10^8⟩
theorem cell10084_ok : cell10084.linearCheck = true ∨ cell10084.check = true :=
  Or.inl (by decide +kernel)

def cell10085 : QuadraticCell :=
  ⟨48, ![6, 10, 17, 27, 27], ![78, 126, 210, 330, 330], 6544985/10^8, 170822367/10^8⟩
theorem cell10085_ok : cell10085.linearCheck = true ∨ cell10085.check = true :=
  Or.inl (by decide +kernel)

def cell10086 : QuadraticCell :=
  ⟨48, ![6, 10, 26, 40, 40], ![78, 126, 318, 486, 486], 6544985/10^8, 203428451/10^8⟩
theorem cell10086_ok : cell10086.linearCheck = true ∨ cell10086.check = true :=
  Or.inl (by decide +kernel)

def cell10087 : QuadraticCell :=
  ⟨48, ![6, 10, 27, 40, 40], ![78, 126, 330, 486, 486], 6544985/10^8, 210199157/10^8⟩
theorem cell10087_ok : cell10087.linearCheck = true ∨ cell10087.check = true :=
  Or.inl (by decide +kernel)

def cell10088 : QuadraticCell :=
  ⟨48, ![6, 11, 14, 25, 27], ![78, 138, 174, 306, 330], 6544985/10^8, 211317687/10^8⟩
theorem cell10088_ok : cell10088.linearCheck = true ∨ cell10088.check = true :=
  Or.inl (by decide +kernel)

def cell10089 : QuadraticCell :=
  ⟨48, ![6, 11, 14, 26, 26], ![78, 138, 174, 318, 318], 6544985/10^8, 211152287/10^8⟩
theorem cell10089_ok : cell10089.linearCheck = true ∨ cell10089.check = true :=
  Or.inl (by decide +kernel)

def cell10090 : QuadraticCell :=
  ⟨48, ![6, 11, 14, 26, 27], ![78, 138, 174, 318, 330], 6544985/10^8, 198245796/10^8⟩
theorem cell10090_ok : cell10090.linearCheck = true ∨ cell10090.check = true :=
  Or.inl (by decide +kernel)

def cell10091 : QuadraticCell :=
  ⟨48, ![6, 11, 14, 27, 27], ![78, 138, 174, 330, 330], 6544985/10^8, 185363720/10^8⟩
theorem cell10091_ok : cell10091.linearCheck = true ∨ cell10091.check = true :=
  Or.inl (by decide +kernel)

def cell10092 : QuadraticCell :=
  ⟨48, ![6, 11, 15, 25, 27], ![78, 138, 186, 306, 330], 6544985/10^8, 209549868/10^8⟩
theorem cell10092_ok : cell10092.linearCheck = true ∨ cell10092.check = true :=
  Or.inl (by decide +kernel)

def cell10093 : QuadraticCell :=
  ⟨48, ![6, 11, 15, 26, 26], ![78, 138, 186, 318, 318], 6544985/10^8, 209489707/10^8⟩
theorem cell10093_ok : cell10093.linearCheck = true ∨ cell10093.check = true :=
  Or.inl (by decide +kernel)

def cell10094 : QuadraticCell :=
  ⟨48, ![6, 11, 15, 26, 27], ![78, 138, 186, 318, 330], 6544985/10^8, 196474031/10^8⟩
theorem cell10094_ok : cell10094.linearCheck = true ∨ cell10094.check = true :=
  Or.inl (by decide +kernel)

def cell10095 : QuadraticCell :=
  ⟨48, ![6, 11, 15, 27, 27], ![78, 138, 186, 330, 330], 6544985/10^8, 183467593/10^8⟩
theorem cell10095_ok : cell10095.linearCheck = true ∨ cell10095.check = true :=
  Or.inl (by decide +kernel)

def cell10096 : QuadraticCell :=
  ⟨48, ![6, 11, 16, 26, 26], ![78, 138, 198, 318, 318], 6544985/10^8, 206933061/10^8⟩
theorem cell10096_ok : cell10096.linearCheck = true ∨ cell10096.check = true :=
  Or.inl (by decide +kernel)

def cell10097 : QuadraticCell :=
  ⟨48, ![6, 11, 16, 26, 27], ![78, 138, 198, 318, 330], 6544985/10^8, 193860944/10^8⟩
theorem cell10097_ok : cell10097.linearCheck = true ∨ cell10097.check = true :=
  Or.inl (by decide +kernel)

def cell10098 : QuadraticCell :=
  ⟨48, ![6, 11, 16, 27, 27], ![78, 138, 198, 330, 330], 6544985/10^8, 180790059/10^8⟩
theorem cell10098_ok : cell10098.linearCheck = true ∨ cell10098.check = true :=
  Or.inl (by decide +kernel)

def cell10099 : QuadraticCell :=
  ⟨48, ![6, 11, 17, 26, 26], ![78, 138, 210, 318, 318], 6544985/10^8, 203493409/10^8⟩
theorem cell10099_ok : cell10099.linearCheck = true ∨ cell10099.check = true :=
  Or.inl (by decide +kernel)

def cell10100 : QuadraticCell :=
  ⟨48, ![6, 11, 17, 26, 27], ![78, 138, 210, 318, 330], 6544985/10^8, 190417727/10^8⟩
theorem cell10100_ok : cell10100.linearCheck = true ∨ cell10100.check = true :=
  Or.inl (by decide +kernel)

def cell10101 : QuadraticCell :=
  ⟨48, ![6, 11, 17, 27, 27], ![78, 138, 210, 330, 330], 6544985/10^8, 177342775/10^8⟩
theorem cell10101_ok : cell10101.linearCheck = true ∨ cell10101.check = true :=
  Or.inl (by decide +kernel)

def cell10102 : QuadraticCell :=
  ⟨48, ![6, 11, 26, 40, 40], ![78, 138, 318, 486, 486], 6544985/10^8, 190348151/10^8⟩
theorem cell10102_ok : cell10102.linearCheck = true ∨ cell10102.check = true :=
  Or.inl (by decide +kernel)

def cell10103 : QuadraticCell :=
  ⟨48, ![6, 11, 27, 40, 40], ![78, 138, 330, 486, 486], 6544985/10^8, 197134134/10^8⟩
theorem cell10103_ok : cell10103.linearCheck = true ∨ cell10103.check = true :=
  Or.inl (by decide +kernel)

def cell10104 : QuadraticCell :=
  ⟨48, ![6, 11, 28, 40, 40], ![78, 138, 342, 486, 486], 6544985/10^8, 205851457/10^8⟩
theorem cell10104_ok : cell10104.linearCheck = true ∨ cell10104.check = true :=
  Or.inl (by decide +kernel)

def cell10105 : QuadraticCell :=
  ⟨48, ![6, 11, 29, 40, 40], ![78, 138, 354, 486, 486], 6544985/10^8, 216127690/10^8⟩
theorem cell10105_ok : cell10105.linearCheck = true ∨ cell10105.check = true :=
  Or.inr (by decide +kernel)

def cell10106 : QuadraticCell :=
  ⟨48, ![6, 12, 16, 26, 26], ![78, 150, 198, 318, 318], 6544985/10^8, 211868478/10^8⟩
theorem cell10106_ok : cell10106.linearCheck = true ∨ cell10106.check = true :=
  Or.inl (by decide +kernel)

def cell10107 : QuadraticCell :=
  ⟨48, ![6, 12, 16, 26, 27], ![78, 150, 198, 318, 330], 6544985/10^8, 198791523/10^8⟩
theorem cell10107_ok : cell10107.linearCheck = true ∨ cell10107.check = true :=
  Or.inl (by decide +kernel)

def cell10108 : QuadraticCell :=
  ⟨48, ![6, 12, 16, 27, 27], ![78, 150, 198, 330, 330], 6544985/10^8, 185715086/10^8⟩
theorem cell10108_ok : cell10108.linearCheck = true ∨ cell10108.check = true :=
  Or.inl (by decide +kernel)

def cell10109 : QuadraticCell :=
  ⟨48, ![6, 12, 17, 26, 26], ![78, 150, 210, 318, 318], 6544985/10^8, 209160268/10^8⟩
theorem cell10109_ok : cell10109.linearCheck = true ∨ cell10109.check = true :=
  Or.inl (by decide +kernel)

def cell10110 : QuadraticCell :=
  ⟨48, ![6, 12, 17, 26, 27], ![78, 150, 210, 318, 330], 6544985/10^8, 196128542/10^8⟩
theorem cell10110_ok : cell10110.linearCheck = true ∨ cell10110.check = true :=
  Or.inl (by decide +kernel)

def cell10111 : QuadraticCell :=
  ⟨48, ![6, 12, 17, 27, 27], ![78, 150, 210, 330, 330], 6544985/10^8, 183103789/10^8⟩
theorem cell10111_ok : cell10111.linearCheck = true ∨ cell10111.check = true :=
  Or.inl (by decide +kernel)

def cell10112 : QuadraticCell :=
  ⟨48, ![6, 13, 16, 26, 26], ![78, 162, 198, 318, 318], 6544985/10^8, 215908309/10^8⟩
theorem cell10112_ok : cell10112.linearCheck = true ∨ cell10112.check = true :=
  Or.inr (by decide +kernel)

def cell10113 : QuadraticCell :=
  ⟨48, ![6, 13, 16, 26, 27], ![78, 162, 198, 318, 330], 6544985/10^8, 202873473/10^8⟩
theorem cell10113_ok : cell10113.linearCheck = true ∨ cell10113.check = true :=
  Or.inl (by decide +kernel)

def cell10114 : QuadraticCell :=
  ⟨48, ![6, 13, 16, 27, 27], ![78, 162, 198, 330, 330], 6544985/10^8, 189844937/10^8⟩
theorem cell10114_ok : cell10114.linearCheck = true ∨ cell10114.check = true :=
  Or.inl (by decide +kernel)

def cell10115 : QuadraticCell :=
  ⟨48, ![6, 13, 17, 26, 26], ![78, 162, 210, 318, 318], 6544985/10^8, 213945139/10^8⟩
theorem cell10115_ok : cell10115.linearCheck = true ∨ cell10115.check = true :=
  Or.inr (by decide +kernel)

def cell10116 : QuadraticCell :=
  ⟨48, ![6, 13, 17, 26, 27], ![78, 162, 210, 318, 330], 6544985/10^8, 201003334/10^8⟩
theorem cell10116_ok : cell10116.linearCheck = true ∨ cell10116.check = true :=
  Or.inl (by decide +kernel)

def cell10117 : QuadraticCell :=
  ⟨48, ![6, 13, 17, 27, 27], ![78, 162, 210, 330, 330], 6544985/10^8, 188080736/10^8⟩
theorem cell10117_ok : cell10117.linearCheck = true ∨ cell10117.check = true :=
  Or.inl (by decide +kernel)

def cell10118 : QuadraticCell :=
  ⟨48, ![7, 7, 7, 22, 22], ![90, 90, 90, 270, 270], 6544985/10^8, 296952505/10^8⟩
theorem cell10118_ok : cell10118.linearCheck = true ∨ cell10118.check = true :=
  Or.inl (by decide +kernel)

def cell10119 : QuadraticCell :=
  ⟨48, ![7, 7, 7, 22, 23], ![90, 90, 90, 270, 282], 6544985/10^8, 283952850/10^8⟩
theorem cell10119_ok : cell10119.linearCheck = true ∨ cell10119.check = true :=
  Or.inl (by decide +kernel)

def cell10120 : QuadraticCell :=
  ⟨48, ![7, 7, 7, 23, 23], ![90, 90, 90, 282, 282], 6544985/10^8, 270960988/10^8⟩
theorem cell10120_ok : cell10120.linearCheck = true ∨ cell10120.check = true :=
  Or.inr (by decide +kernel)

def cell10121 : QuadraticCell :=
  ⟨48, ![7, 7, 7, 25, 25], ![90, 90, 90, 306, 306], 6544985/10^8, 221923385/10^8⟩
theorem cell10121_ok : cell10121.linearCheck = true ∨ cell10121.check = true :=
  Or.inr (by decide +kernel)

def cell10122 : QuadraticCell :=
  ⟨48, ![7, 7, 8, 22, 22], ![90, 90, 102, 270, 270], 6544985/10^8, 300877931/10^8⟩
theorem cell10122_ok : cell10122.linearCheck = true ∨ cell10122.check = true :=
  Or.inl (by decide +kernel)

def cell10123 : QuadraticCell :=
  ⟨48, ![7, 7, 8, 22, 23], ![90, 90, 102, 270, 282], 6544985/10^8, 287828080/10^8⟩
theorem cell10123_ok : cell10123.linearCheck = true ∨ cell10123.check = true :=
  Or.inl (by decide +kernel)

def cell10124 : QuadraticCell :=
  ⟨48, ![7, 7, 8, 23, 23], ![90, 90, 102, 282, 282], 6544985/10^8, 274781155/10^8⟩
theorem cell10124_ok : cell10124.linearCheck = true ∨ cell10124.check = true :=
  Or.inr (by decide +kernel)

def cell10125 : QuadraticCell :=
  ⟨48, ![7, 7, 9, 22, 22], ![90, 90, 114, 270, 270], 6544985/10^8, 303679927/10^8⟩
theorem cell10125_ok : cell10125.linearCheck = true ∨ cell10125.check = true :=
  Or.inl (by decide +kernel)

def cell10126 : QuadraticCell :=
  ⟨48, ![7, 7, 9, 22, 23], ![90, 90, 114, 270, 282], 6544985/10^8, 290603515/10^8⟩
theorem cell10126_ok : cell10126.linearCheck = true ∨ cell10126.check = true :=
  Or.inl (by decide +kernel)

def cell10127 : QuadraticCell :=
  ⟨48, ![7, 7, 9, 23, 23], ![90, 90, 114, 282, 282], 6544985/10^8, 277527500/10^8⟩
theorem cell10127_ok : cell10127.linearCheck = true ∨ cell10127.check = true :=
  Or.inr (by decide +kernel)

def cell10128 : QuadraticCell :=
  ⟨48, ![7, 7, 10, 22, 22], ![90, 90, 126, 270, 270], 6544985/10^8, 305341957/10^8⟩
theorem cell10128_ok : cell10128.linearCheck = true ∨ cell10128.check = true :=
  Or.inl (by decide +kernel)

def cell10129 : QuadraticCell :=
  ⟨48, ![7, 7, 10, 22, 23], ![90, 90, 126, 270, 282], 6544985/10^8, 292263492/10^8⟩
theorem cell10129_ok : cell10129.linearCheck = true ∨ cell10129.check = true :=
  Or.inl (by decide +kernel)

def cell10130 : QuadraticCell :=
  ⟨48, ![7, 7, 10, 22, 24], ![90, 90, 126, 270, 294], 6544985/10^8, 279269143/10^8⟩
theorem cell10130_ok : cell10130.linearCheck = true ∨ cell10130.check = true :=
  Or.inl (by decide +kernel)

def cell10131 : QuadraticCell :=
  ⟨48, ![7, 7, 10, 23, 23], ![90, 90, 126, 282, 282], 6544985/10^8, 279185230/10^8⟩
theorem cell10131_ok : cell10131.linearCheck = true ∨ cell10131.check = true :=
  Or.inl (by decide +kernel)

def cell10132 : QuadraticCell :=
  ⟨48, ![7, 7, 11, 22, 22], ![90, 90, 138, 270, 270], 6544985/10^8, 305854295/10^8⟩
theorem cell10132_ok : cell10132.linearCheck = true ∨ cell10132.check = true :=
  Or.inl (by decide +kernel)

def cell10133 : QuadraticCell :=
  ⟨48, ![7, 7, 11, 22, 23], ![90, 90, 138, 270, 282], 6544985/10^8, 292798715/10^8⟩
theorem cell10133_ok : cell10133.linearCheck = true ∨ cell10133.check = true :=
  Or.inl (by decide +kernel)

def cell10134 : QuadraticCell :=
  ⟨48, ![7, 7, 11, 22, 24], ![90, 90, 138, 270, 294], 6544985/10^8, 279749398/10^8⟩
theorem cell10134_ok : cell10134.linearCheck = true ∨ cell10134.check = true :=
  Or.inl (by decide +kernel)

def cell10135 : QuadraticCell :=
  ⟨48, ![7, 7, 11, 23, 23], ![90, 90, 138, 282, 282], 6544985/10^8, 279745475/10^8⟩
theorem cell10135_ok : cell10135.linearCheck = true ∨ cell10135.check = true :=
  Or.inl (by decide +kernel)

def cell10136 : QuadraticCell :=
  ⟨48, ![7, 7, 12, 22, 22], ![90, 90, 150, 270, 270], 6544985/10^8, 305213951/10^8⟩
theorem cell10136_ok : cell10136.linearCheck = true ∨ cell10136.check = true :=
  Or.inl (by decide +kernel)

def cell10137 : QuadraticCell :=
  ⟨48, ![7, 7, 12, 22, 23], ![90, 90, 150, 270, 282], 6544985/10^8, 292206196/10^8⟩
theorem cell10137_ok : cell10137.linearCheck = true ∨ cell10137.check = true :=
  Or.inl (by decide +kernel)

def cell10138 : QuadraticCell :=
  ⟨48, ![7, 7, 12, 22, 24], ![90, 90, 150, 270, 294], 6544985/10^8, 279129180/10^8⟩
theorem cell10138_ok : cell10138.linearCheck = true ∨ cell10138.check = true :=
  Or.inl (by decide +kernel)

def cell10139 : QuadraticCell :=
  ⟨48, ![7, 7, 12, 23, 23], ![90, 90, 150, 282, 282], 6544985/10^8, 279205249/10^8⟩
theorem cell10139_ok : cell10139.linearCheck = true ∨ cell10139.check = true :=
  Or.inl (by decide +kernel)

def cell10140 : QuadraticCell :=
  ⟨48, ![7, 7, 13, 22, 22], ![90, 90, 162, 270, 270], 6544985/10^8, 303424662/10^8⟩
theorem cell10140_ok : cell10140.linearCheck = true ∨ cell10140.check = true :=
  Or.inl (by decide +kernel)

def cell10141 : QuadraticCell :=
  ⟨48, ![7, 7, 13, 22, 23], ![90, 90, 162, 270, 282], 6544985/10^8, 290489242/10^8⟩
theorem cell10141_ok : cell10141.linearCheck = true ∨ cell10141.check = true :=
  Or.inl (by decide +kernel)

def cell10142 : QuadraticCell :=
  ⟨48, ![7, 7, 13, 22, 24], ![90, 90, 162, 270, 294], 6544985/10^8, 277411796/10^8⟩
theorem cell10142_ok : cell10142.linearCheck = true ∨ cell10142.check = true :=
  Or.inr (by decide +kernel)

def cell10143 : QuadraticCell :=
  ⟨48, ![7, 7, 13, 23, 23], ![90, 90, 162, 282, 282], 6544985/10^8, 277567432/10^8⟩
theorem cell10143_ok : cell10143.linearCheck = true ∨ cell10143.check = true :=
  Or.inr (by decide +kernel)

def cell10144 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 34, 36], ![90, 90, 174, 414, 438], 6544985/10^8, 177597608/10^8⟩
theorem cell10144_ok : cell10144.linearCheck = true ∨ cell10144.check = true :=
  Or.inl (by decide +kernel)

def cell10145 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 34, 37], ![90, 90, 174, 414, 450], 6544985/10^8, 190350229/10^8⟩
theorem cell10145_ok : cell10145.linearCheck = true ∨ cell10145.check = true :=
  Or.inl (by decide +kernel)

def cell10146 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 34, 38], ![90, 90, 174, 414, 462], 6544985/10^8, 203385893/10^8⟩
theorem cell10146_ok : cell10146.linearCheck = true ∨ cell10146.check = true :=
  Or.inl (by decide +kernel)

def cell10147 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 34, 39], ![90, 90, 174, 414, 474], 6544985/10^8, 216450744/10^8⟩
theorem cell10147_ok : cell10147.linearCheck = true ∨ cell10147.check = true :=
  Or.inr (by decide +kernel)

def cell10148 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 35, 36], ![90, 90, 174, 426, 438], 6544985/10^8, 189214474/10^8⟩
theorem cell10148_ok : cell10148.linearCheck = true ∨ cell10148.check = true :=
  Or.inl (by decide +kernel)

def cell10149 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 35, 37], ![90, 90, 174, 426, 450], 6544985/10^8, 202051879/10^8⟩
theorem cell10149_ok : cell10149.linearCheck = true ∨ cell10149.check = true :=
  Or.inl (by decide +kernel)

def cell10150 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 35, 38], ![90, 90, 174, 426, 462], 6544985/10^8, 215113297/10^8⟩
theorem cell10150_ok : cell10150.linearCheck = true ∨ cell10150.check = true :=
  Or.inr (by decide +kernel)

def cell10151 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 36, 36], ![90, 90, 174, 438, 438], 6544985/10^8, 201631600/10^8⟩
theorem cell10151_ok : cell10151.linearCheck = true ∨ cell10151.check = true :=
  Or.inl (by decide +kernel)

def cell10152 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 36, 37], ![90, 90, 174, 438, 450], 6544985/10^8, 214516723/10^8⟩
theorem cell10152_ok : cell10152.linearCheck = true ∨ cell10152.check = true :=
  Or.inr (by decide +kernel)

def cell10153 : QuadraticCell :=
  ⟨48, ![7, 7, 14, 39, 39], ![90, 90, 174, 474, 474], 6544985/10^8, 279603702/10^8⟩
theorem cell10153_ok : cell10153.linearCheck = true ∨ cell10153.check = true :=
  Or.inl (by decide +kernel)

def cell10154 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 34, 36], ![90, 90, 186, 414, 438], 6544985/10^8, 164523056/10^8⟩
theorem cell10154_ok : cell10154.linearCheck = true ∨ cell10154.check = true :=
  Or.inl (by decide +kernel)

def cell10155 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 34, 37], ![90, 90, 186, 414, 450], 6544985/10^8, 177283925/10^8⟩
theorem cell10155_ok : cell10155.linearCheck = true ∨ cell10155.check = true :=
  Or.inl (by decide +kernel)

def cell10156 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 34, 38], ![90, 90, 186, 414, 462], 6544985/10^8, 190323210/10^8⟩
theorem cell10156_ok : cell10156.linearCheck = true ∨ cell10156.check = true :=
  Or.inl (by decide +kernel)

def cell10157 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 34, 39], ![90, 90, 186, 414, 474], 6544985/10^8, 203385893/10^8⟩
theorem cell10157_ok : cell10157.linearCheck = true ∨ cell10157.check = true :=
  Or.inl (by decide +kernel)

def cell10158 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 35, 36], ![90, 90, 186, 426, 438], 6544985/10^8, 176160961/10^8⟩
theorem cell10158_ok : cell10158.linearCheck = true ∨ cell10158.check = true :=
  Or.inl (by decide +kernel)

def cell10159 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 35, 37], ![90, 90, 186, 426, 450], 6544985/10^8, 189010539/10^8⟩
theorem cell10159_ok : cell10159.linearCheck = true ∨ cell10159.check = true :=
  Or.inl (by decide +kernel)

def cell10160 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 35, 38], ![90, 90, 186, 426, 462], 6544985/10^8, 202075418/10^8⟩
theorem cell10160_ok : cell10160.linearCheck = true ∨ cell10160.check = true :=
  Or.inl (by decide +kernel)

def cell10161 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 35, 39], ![90, 90, 186, 426, 474], 6544985/10^8, 215113297/10^8⟩
theorem cell10161_ok : cell10161.linearCheck = true ∨ cell10161.check = true :=
  Or.inr (by decide +kernel)

def cell10162 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 36, 36], ![90, 90, 186, 438, 438], 6544985/10^8, 188599343/10^8⟩
theorem cell10162_ok : cell10162.linearCheck = true ∨ cell10162.check = true :=
  Or.inl (by decide +kernel)

def cell10163 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 36, 37], ![90, 90, 186, 438, 450], 6544985/10^8, 201497617/10^8⟩
theorem cell10163_ok : cell10163.linearCheck = true ∨ cell10163.check = true :=
  Or.inl (by decide +kernel)

def cell10164 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 36, 38], ![90, 90, 186, 438, 462], 6544985/10^8, 214572425/10^8⟩
theorem cell10164_ok : cell10164.linearCheck = true ∨ cell10164.check = true :=
  Or.inr (by decide +kernel)

def cell10165 : QuadraticCell :=
  ⟨48, ![7, 7, 15, 37, 37], ![90, 90, 186, 450, 450], 6544985/10^8, 214417986/10^8⟩
theorem cell10165_ok : cell10165.linearCheck = true ∨ cell10165.check = true :=
  Or.inr (by decide +kernel)

def cell10166 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 34, 38], ![90, 90, 198, 414, 462], 6544985/10^8, 177482232/10^8⟩
theorem cell10166_ok : cell10166.linearCheck = true ∨ cell10166.check = true :=
  Or.inl (by decide +kernel)

def cell10167 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 34, 39], ![90, 90, 198, 414, 474], 6544985/10^8, 190534937/10^8⟩
theorem cell10167_ok : cell10167.linearCheck = true ∨ cell10167.check = true :=
  Or.inl (by decide +kernel)

def cell10168 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 35, 38], ![90, 90, 198, 426, 462], 6544985/10^8, 189314561/10^8⟩
theorem cell10168_ok : cell10168.linearCheck = true ∨ cell10168.check = true :=
  Or.inl (by decide +kernel)

def cell10169 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 35, 39], ![90, 90, 198, 426, 474], 6544985/10^8, 202336307/10^8⟩
theorem cell10169_ok : cell10169.linearCheck = true ∨ cell10169.check = true :=
  Or.inl (by decide +kernel)

def cell10170 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 36, 36], ![90, 90, 198, 438, 438], 6544985/10^8, 175856714/10^8⟩
theorem cell10170_ok : cell10170.linearCheck = true ∨ cell10170.check = true :=
  Or.inl (by decide +kernel)

def cell10171 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 36, 37], ![90, 90, 198, 438, 450], 6544985/10^8, 188788253/10^8⟩
theorem cell10171_ok : cell10171.linearCheck = true ∨ cell10171.check = true :=
  Or.inl (by decide +kernel)

def cell10172 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 36, 38], ![90, 90, 198, 438, 462], 6544985/10^8, 201867519/10^8⟩
theorem cell10172_ok : cell10172.linearCheck = true ∨ cell10172.check = true :=
  Or.inl (by decide +kernel)

def cell10173 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 36, 39], ![90, 90, 198, 438, 474], 6544985/10^8, 214864213/10^8⟩
theorem cell10173_ok : cell10173.linearCheck = true ∨ cell10173.check = true :=
  Or.inr (by decide +kernel)

def cell10174 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 37, 37], ![90, 90, 198, 450, 450], 6544985/10^8, 201739017/10^8⟩
theorem cell10174_ok : cell10174.linearCheck = true ∨ cell10174.check = true :=
  Or.inl (by decide +kernel)

def cell10175 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 37, 38], ![90, 90, 198, 450, 462], 6544985/10^8, 214819458/10^8⟩
theorem cell10175_ok : cell10175.linearCheck = true ∨ cell10175.check = true :=
  Or.inr (by decide +kernel)

def cell10176 : QuadraticCell :=
  ⟨48, ![7, 7, 16, 40, 40], ![90, 90, 198, 486, 486], 6544985/10^8, 279332913/10^8⟩
theorem cell10176_ok : cell10176.linearCheck = true ∨ cell10176.check = true :=
  Or.inl (by decide +kernel)

def cell10177 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 34, 38], ![90, 90, 210, 414, 462], 6544985/10^8, 165159584/10^8⟩
theorem cell10177_ok : cell10177.linearCheck = true ∨ cell10177.check = true :=
  Or.inl (by decide +kernel)

def cell10178 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 34, 39], ![90, 90, 210, 414, 474], 6544985/10^8, 178187436/10^8⟩
theorem cell10178_ok : cell10178.linearCheck = true ∨ cell10178.check = true :=
  Or.inl (by decide +kernel)

def cell10179 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 35, 38], ![90, 90, 210, 426, 462], 6544985/10^8, 177132077/10^8⟩
theorem cell10179_ok : cell10179.linearCheck = true ∨ cell10179.check = true :=
  Or.inl (by decide +kernel)

def cell10180 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 35, 39], ![90, 90, 210, 426, 474], 6544985/10^8, 190118925/10^8⟩
theorem cell10180_ok : cell10180.linearCheck = true ∨ cell10180.check = true :=
  Or.inl (by decide +kernel)

def cell10181 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 36, 36], ![90, 90, 210, 438, 438], 6544985/10^8, 163714321/10^8⟩
theorem cell10181_ok : cell10181.linearCheck = true ∨ cell10181.check = true :=
  Or.inl (by decide +kernel)

def cell10182 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 36, 37], ![90, 90, 210, 438, 450], 6544985/10^8, 176695900/10^8⟩
theorem cell10182_ok : cell10182.linearCheck = true ∨ cell10182.check = true :=
  Or.inl (by decide +kernel)

def cell10183 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 36, 38], ![90, 90, 210, 438, 462], 6544985/10^8, 189775591/10^8⟩
theorem cell10183_ok : cell10183.linearCheck = true ∨ cell10183.check = true :=
  Or.inl (by decide +kernel)

def cell10184 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 36, 39], ![90, 90, 210, 438, 474], 6544985/10^8, 202732249/10^8⟩
theorem cell10184_ok : cell10184.linearCheck = true ∨ cell10184.check = true :=
  Or.inl (by decide +kernel)

def cell10185 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 36, 40], ![90, 90, 210, 438, 486], 6544985/10^8, 215386153/10^8⟩
theorem cell10185_ok : cell10185.linearCheck = true ∨ cell10185.check = true :=
  Or.inr (by decide +kernel)

def cell10186 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 37, 37], ![90, 90, 210, 450, 450], 6544985/10^8, 189691088/10^8⟩
theorem cell10186_ok : cell10186.linearCheck = true ∨ cell10186.check = true :=
  Or.inl (by decide +kernel)

def cell10187 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 37, 38], ![90, 90, 210, 450, 462], 6544985/10^8, 202769131/10^8⟩
theorem cell10187_ok : cell10187.linearCheck = true ∨ cell10187.check = true :=
  Or.inl (by decide +kernel)

def cell10188 : QuadraticCell :=
  ⟨48, ![7, 7, 17, 37, 39], ![90, 90, 210, 450, 474], 6544985/10^8, 215711510/10^8⟩
theorem cell10188_ok : cell10188.linearCheck = true ∨ cell10188.check = true :=
  Or.inr (by decide +kernel)

def cell10189 : QuadraticCell :=
  ⟨48, ![7, 7, 18, 36, 38], ![90, 90, 222, 438, 462], 6544985/10^8, 178648243/10^8⟩
theorem cell10189_ok : cell10189.linearCheck = true ∨ cell10189.check = true :=
  Or.inl (by decide +kernel)

def cell10190 : QuadraticCell :=
  ⟨48, ![7, 7, 18, 36, 39], ![90, 90, 222, 438, 474], 6544985/10^8, 191532316/10^8⟩
theorem cell10190_ok : cell10190.linearCheck = true ∨ cell10190.check = true :=
  Or.inl (by decide +kernel)

def cell10191 : QuadraticCell :=
  ⟨48, ![7, 7, 18, 36, 40], ![90, 90, 222, 438, 486], 6544985/10^8, 204070853/10^8⟩
theorem cell10191_ok : cell10191.linearCheck = true ∨ cell10191.check = true :=
  Or.inl (by decide +kernel)

def cell10192 : QuadraticCell :=
  ⟨48, ![7, 7, 18, 37, 38], ![90, 90, 222, 450, 462], 6544985/10^8, 191687899/10^8⟩
theorem cell10192_ok : cell10192.linearCheck = true ∨ cell10192.check = true :=
  Or.inl (by decide +kernel)

def cell10193 : QuadraticCell :=
  ⟨48, ![7, 7, 18, 37, 39], ![90, 90, 222, 450, 474], 6544985/10^8, 204558619/10^8⟩
theorem cell10193_ok : cell10193.linearCheck = true ∨ cell10193.check = true :=
  Or.inl (by decide +kernel)

def cell10194 : QuadraticCell :=
  ⟨48, ![7, 7, 18, 38, 38], ![90, 90, 222, 462, 462], 6544985/10^8, 204750358/10^8⟩
theorem cell10194_ok : cell10194.linearCheck = true ∨ cell10194.check = true :=
  Or.inl (by decide +kernel)

def cell10195 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 36, 38], ![90, 90, 234, 438, 462], 6544985/10^8, 168884279/10^8⟩
theorem cell10195_ok : cell10195.linearCheck = true ∨ cell10195.check = true :=
  Or.inl (by decide +kernel)

def cell10196 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 36, 39], ![90, 90, 234, 438, 474], 6544985/10^8, 181645187/10^8⟩
theorem cell10196_ok : cell10196.linearCheck = true ∨ cell10196.check = true :=
  Or.inl (by decide +kernel)

def cell10197 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 36, 40], ![90, 90, 234, 438, 486], 6544985/10^8, 194007995/10^8⟩
theorem cell10197_ok : cell10197.linearCheck = true ∨ cell10197.check = true :=
  Or.inl (by decide +kernel)

def cell10198 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 37, 38], ![90, 90, 234, 450, 462], 6544985/10^8, 181958730/10^8⟩
theorem cell10198_ok : cell10198.linearCheck = true ∨ cell10198.check = true :=
  Or.inl (by decide +kernel)

def cell10199 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 37, 39], ![90, 90, 234, 450, 474], 6544985/10^8, 194711579/10^8⟩
theorem cell10199_ok : cell10199.linearCheck = true ∨ cell10199.check = true :=
  Or.inl (by decide +kernel)

def cell10200 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 37, 40], ![90, 90, 234, 450, 486], 6544985/10^8, 207057682/10^8⟩
theorem cell10200_ok : cell10200.linearCheck = true ∨ cell10200.check = true :=
  Or.inl (by decide +kernel)

def cell10201 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 38, 38], ![90, 90, 234, 462, 462], 6544985/10^8, 194976789/10^8⟩
theorem cell10201_ok : cell10201.linearCheck = true ∨ cell10201.check = true :=
  Or.inl (by decide +kernel)

def cell10202 : QuadraticCell :=
  ⟨48, ![7, 7, 19, 38, 39], ![90, 90, 234, 462, 474], 6544985/10^8, 207747071/10^8⟩
theorem cell10202_ok : cell10202.linearCheck = true ∨ cell10202.check = true :=
  Or.inl (by decide +kernel)

def cell10203 : QuadraticCell :=
  ⟨48, ![7, 7, 20, 36, 40], ![90, 90, 246, 438, 486], 6544985/10^8, 185586376/10^8⟩
theorem cell10203_ok : cell10203.linearCheck = true ∨ cell10203.check = true :=
  Or.inl (by decide +kernel)

def cell10204 : QuadraticCell :=
  ⟨48, ![7, 7, 20, 37, 40], ![90, 90, 246, 450, 486], 6544985/10^8, 198664952/10^8⟩
theorem cell10204_ok : cell10204.linearCheck = true ∨ cell10204.check = true :=
  Or.inl (by decide +kernel)

def cell10205 : QuadraticCell :=
  ⟨48, ![7, 7, 20, 38, 38], ![90, 90, 246, 462, 462], 6544985/10^8, 186913617/10^8⟩
theorem cell10205_ok : cell10205.linearCheck = true ∨ cell10205.check = true :=
  Or.inl (by decide +kernel)

def cell10206 : QuadraticCell :=
  ⟨48, ![7, 7, 20, 38, 39], ![90, 90, 246, 462, 474], 6544985/10^8, 199519693/10^8⟩
theorem cell10206_ok : cell10206.linearCheck = true ∨ cell10206.check = true :=
  Or.inl (by decide +kernel)

def cell10207 : QuadraticCell :=
  ⟨48, ![7, 7, 20, 39, 39], ![90, 90, 246, 474, 474], 6544985/10^8, 212183225/10^8⟩
theorem cell10207_ok : cell10207.linearCheck = true ∨ cell10207.check = true :=
  Or.inl (by decide +kernel)

def cell10208 : QuadraticCell :=
  ⟨48, ![7, 7, 21, 36, 40], ![90, 90, 258, 438, 486], 6544985/10^8, 179190440/10^8⟩
theorem cell10208_ok : cell10208.linearCheck = true ∨ cell10208.check = true :=
  Or.inl (by decide +kernel)

def cell10209 : QuadraticCell :=
  ⟨48, ![7, 7, 21, 37, 40], ![90, 90, 258, 450, 486], 6544985/10^8, 192259125/10^8⟩
theorem cell10209_ok : cell10209.linearCheck = true ∨ cell10209.check = true :=
  Or.inl (by decide +kernel)

def cell10210 : QuadraticCell :=
  ⟨48, ![7, 7, 21, 38, 38], ![90, 90, 258, 462, 462], 6544985/10^8, 180935492/10^8⟩
theorem cell10210_ok : cell10210.linearCheck = true ∨ cell10210.check = true :=
  Or.inl (by decide +kernel)

def cell10211 : QuadraticCell :=
  ⟨48, ![7, 7, 21, 38, 39], ![90, 90, 258, 462, 474], 6544985/10^8, 193305675/10^8⟩
theorem cell10211_ok : cell10211.linearCheck = true ∨ cell10211.check = true :=
  Or.inl (by decide +kernel)

def cell10212 : QuadraticCell :=
  ⟨48, ![7, 7, 21, 39, 39], ![90, 90, 258, 474, 474], 6544985/10^8, 205763751/10^8⟩
theorem cell10212_ok : cell10212.linearCheck = true ∨ cell10212.check = true :=
  Or.inl (by decide +kernel)

def cell10213 : QuadraticCell :=
  ⟨48, ![7, 7, 22, 38, 38], ![90, 90, 270, 462, 462], 6544985/10^8, 177359609/10^8⟩
theorem cell10213_ok : cell10213.linearCheck = true ∨ cell10213.check = true :=
  Or.inl (by decide +kernel)

def cell10214 : QuadraticCell :=
  ⟨48, ![7, 7, 22, 38, 39], ![90, 90, 270, 462, 474], 6544985/10^8, 189413677/10^8⟩
theorem cell10214_ok : cell10214.linearCheck = true ∨ cell10214.check = true :=
  Or.inl (by decide +kernel)

def cell10215 : QuadraticCell :=
  ⟨48, ![7, 7, 22, 39, 39], ![90, 90, 270, 474, 474], 6544985/10^8, 201595776/10^8⟩
theorem cell10215_ok : cell10215.linearCheck = true ∨ cell10215.check = true :=
  Or.inl (by decide +kernel)

def cell10216 : QuadraticCell :=
  ⟨48, ![7, 7, 23, 38, 38], ![90, 90, 282, 462, 462], 6544985/10^8, 176394326/10^8⟩
theorem cell10216_ok : cell10216.linearCheck = true ∨ cell10216.check = true :=
  Or.inl (by decide +kernel)

def cell10217 : QuadraticCell :=
  ⟨48, ![7, 7, 23, 38, 39], ![90, 90, 282, 462, 474], 6544985/10^8, 188055751/10^8⟩
theorem cell10217_ok : cell10217.linearCheck = true ∨ cell10217.check = true :=
  Or.inl (by decide +kernel)

def cell10218 : QuadraticCell :=
  ⟨48, ![7, 7, 23, 39, 39], ![90, 90, 282, 474, 474], 6544985/10^8, 199892918/10^8⟩
theorem cell10218_ok : cell10218.linearCheck = true ∨ cell10218.check = true :=
  Or.inl (by decide +kernel)

def cell10219 : QuadraticCell :=
  ⟨48, ![7, 7, 24, 38, 38], ![90, 90, 294, 462, 462], 6544985/10^8, 178098503/10^8⟩
theorem cell10219_ok : cell10219.linearCheck = true ∨ cell10219.check = true :=
  Or.inl (by decide +kernel)

def cell10220 : QuadraticCell :=
  ⟨48, ![7, 7, 24, 38, 39], ![90, 90, 294, 462, 474], 6544985/10^8, 189309608/10^8⟩
theorem cell10220_ok : cell10220.linearCheck = true ∨ cell10220.check = true :=
  Or.inl (by decide +kernel)

def cell10221 : QuadraticCell :=
  ⟨48, ![7, 7, 24, 39, 39], ![90, 90, 294, 474, 474], 6544985/10^8, 200747065/10^8⟩
theorem cell10221_ok : cell10221.linearCheck = true ∨ cell10221.check = true :=
  Or.inl (by decide +kernel)

def cell10222 : QuadraticCell :=
  ⟨48, ![7, 7, 25, 38, 38], ![90, 90, 306, 462, 462], 6544985/10^8, 182368992/10^8⟩
theorem cell10222_ok : cell10222.linearCheck = true ∨ cell10222.check = true :=
  Or.inl (by decide +kernel)

def cell10223 : QuadraticCell :=
  ⟨48, ![7, 7, 25, 38, 39], ![90, 90, 306, 462, 474], 6544985/10^8, 193103421/10^8⟩
theorem cell10223_ok : cell10223.linearCheck = true ∨ cell10223.check = true :=
  Or.inl (by decide +kernel)

def cell10224 : QuadraticCell :=
  ⟨48, ![7, 7, 25, 39, 39], ![90, 90, 306, 474, 474], 6544985/10^8, 204111779/10^8⟩
theorem cell10224_ok : cell10224.linearCheck = true ∨ cell10224.check = true :=
  Or.inl (by decide +kernel)

def cell10225 : QuadraticCell :=
  ⟨48, ![7, 7, 26, 38, 38], ![90, 90, 318, 462, 462], 6544985/10^8, 188962266/10^8⟩
theorem cell10225_ok : cell10225.linearCheck = true ∨ cell10225.check = true :=
  Or.inl (by decide +kernel)

def cell10226 : QuadraticCell :=
  ⟨48, ![7, 7, 26, 38, 39], ![90, 90, 318, 462, 474], 6544985/10^8, 199229899/10^8⟩
theorem cell10226_ok : cell10226.linearCheck = true ∨ cell10226.check = true :=
  Or.inl (by decide +kernel)

def cell10227 : QuadraticCell :=
  ⟨48, ![7, 7, 26, 38, 40], ![90, 90, 318, 462, 486], 6544985/10^8, 208745319/10^8⟩
theorem cell10227_ok : cell10227.linearCheck = true ∨ cell10227.check = true :=
  Or.inl (by decide +kernel)

def cell10228 : QuadraticCell :=
  ⟨48, ![7, 7, 26, 39, 39], ![90, 90, 318, 474, 474], 6544985/10^8, 209810803/10^8⟩
theorem cell10228_ok : cell10228.linearCheck = true ∨ cell10228.check = true :=
  Or.inl (by decide +kernel)

def cell10229 : QuadraticCell :=
  ⟨48, ![7, 7, 27, 38, 38], ![90, 90, 330, 462, 462], 6544985/10^8, 197539998/10^8⟩
theorem cell10229_ok : cell10229.linearCheck = true ∨ cell10229.check = true :=
  Or.inl (by decide +kernel)

def cell10230 : QuadraticCell :=
  ⟨48, ![7, 7, 27, 38, 39], ![90, 90, 330, 462, 474], 6544985/10^8, 207383378/10^8⟩
theorem cell10230_ok : cell10230.linearCheck = true ∨ cell10230.check = true :=
  Or.inl (by decide +kernel)

def cell10231 : QuadraticCell :=
  ⟨48, ![7, 7, 27, 38, 40], ![90, 90, 330, 462, 486], 6544985/10^8, 216437646/10^8⟩
theorem cell10231_ok : cell10231.linearCheck = true ∨ cell10231.check = true :=
  Or.inr (by decide +kernel)

def cell10232 : QuadraticCell :=
  ⟨48, ![7, 7, 28, 38, 38], ![90, 90, 342, 462, 462], 6544985/10^8, 207720154/10^8⟩
theorem cell10232_ok : cell10232.linearCheck = true ∨ cell10232.check = true :=
  Or.inl (by decide +kernel)

def cell10233 : QuadraticCell :=
  ⟨48, ![7, 8, 8, 22, 22], ![90, 102, 102, 270, 270], 6544985/10^8, 305313731/10^8⟩
theorem cell10233_ok : cell10233.linearCheck = true ∨ cell10233.check = true :=
  Or.inl (by decide +kernel)

def cell10234 : QuadraticCell :=
  ⟨48, ![7, 8, 8, 22, 23], ![90, 102, 102, 270, 282], 6544985/10^8, 292237903/10^8⟩
theorem cell10234_ok : cell10234.linearCheck = true ∨ cell10234.check = true :=
  Or.inl (by decide +kernel)

def cell10235 : QuadraticCell :=
  ⟨48, ![7, 8, 8, 22, 24], ![90, 102, 102, 270, 294], 6544985/10^8, 279329053/10^8⟩
theorem cell10235_ok : cell10235.linearCheck = true ∨ cell10235.check = true :=
  Or.inl (by decide +kernel)

def cell10236 : QuadraticCell :=
  ⟨48, ![7, 8, 8, 23, 23], ![90, 102, 102, 282, 282], 6544985/10^8, 279162525/10^8⟩
theorem cell10236_ok : cell10236.linearCheck = true ∨ cell10236.check = true :=
  Or.inl (by decide +kernel)

def cell10237 : QuadraticCell :=
  ⟨48, ![7, 8, 9, 22, 22], ![90, 102, 114, 270, 270], 6544985/10^8, 308625535/10^8⟩
theorem cell10237_ok : cell10237.linearCheck = true ∨ cell10237.check = true :=
  Or.inl (by decide +kernel)

def cell10238 : QuadraticCell :=
  ⟨48, ![7, 8, 9, 22, 23], ![90, 102, 114, 270, 282], 6544985/10^8, 295546391/10^8⟩
theorem cell10238_ok : cell10238.linearCheck = true ∨ cell10238.check = true :=
  Or.inl (by decide +kernel)

def cell10239 : QuadraticCell :=
  ⟨48, ![7, 8, 9, 22, 24], ![90, 102, 114, 270, 294], 6544985/10^8, 282556969/10^8⟩
theorem cell10239_ok : cell10239.linearCheck = true ∨ cell10239.check = true :=
  Or.inl (by decide +kernel)

def cell10240 : QuadraticCell :=
  ⟨48, ![7, 8, 9, 22, 25], ![90, 102, 114, 270, 306], 6544985/10^8, 269908356/10^8⟩
theorem cell10240_ok : cell10240.linearCheck = true ∨ cell10240.check = true :=
  Or.inr (by decide +kernel)

def cell10241 : QuadraticCell :=
  ⟨48, ![7, 8, 9, 23, 23], ![90, 102, 114, 282, 282], 6544985/10^8, 282467384/10^8⟩
theorem cell10241_ok : cell10241.linearCheck = true ∨ cell10241.check = true :=
  Or.inl (by decide +kernel)

def cell10242 : QuadraticCell :=
  ⟨48, ![7, 8, 9, 23, 24], ![90, 102, 114, 282, 294], 6544985/10^8, 269477035/10^8⟩
theorem cell10242_ok : cell10242.linearCheck = true ∨ cell10242.check = true :=
  Or.inr (by decide +kernel)

def cell10243 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 22, 22], ![90, 102, 126, 270, 270], 6544985/10^8, 310793306/10^8⟩
theorem cell10243_ok : cell10243.linearCheck = true ∨ cell10243.check = true :=
  Or.inl (by decide +kernel)

def cell10244 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 22, 23], ![90, 102, 126, 270, 282], 6544985/10^8, 297734379/10^8⟩
theorem cell10244_ok : cell10244.linearCheck = true ∨ cell10244.check = true :=
  Or.inl (by decide +kernel)

def cell10245 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 22, 24], ![90, 102, 126, 270, 294], 6544985/10^8, 284689239/10^8⟩
theorem cell10245_ok : cell10245.linearCheck = true ∨ cell10245.check = true :=
  Or.inl (by decide +kernel)

def cell10246 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 22, 25], ![90, 102, 126, 270, 306], 6544985/10^8, 271899037/10^8⟩
theorem cell10246_ok : cell10246.linearCheck = true ∨ cell10246.check = true :=
  Or.inr (by decide +kernel)

def cell10247 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 23, 23], ![90, 102, 126, 282, 282], 6544985/10^8, 284677445/10^8⟩
theorem cell10247_ok : cell10247.linearCheck = true ∨ cell10247.check = true :=
  Or.inl (by decide +kernel)

def cell10248 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 23, 24], ![90, 102, 126, 282, 294], 6544985/10^8, 271629762/10^8⟩
theorem cell10248_ok : cell10248.linearCheck = true ∨ cell10248.check = true :=
  Or.inr (by decide +kernel)

def cell10249 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 24, 27], ![90, 102, 126, 294, 330], 6544985/10^8, 222154302/10^8⟩
theorem cell10249_ok : cell10249.linearCheck = true ∨ cell10249.check = true :=
  Or.inr (by decide +kernel)

def cell10250 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 25, 26], ![90, 102, 126, 306, 318], 6544985/10^8, 220858196/10^8⟩
theorem cell10250_ok : cell10250.linearCheck = true ∨ cell10250.check = true :=
  Or.inr (by decide +kernel)

def cell10251 : QuadraticCell :=
  ⟨48, ![7, 8, 10, 25, 27], ![90, 102, 126, 306, 330], 6544985/10^8, 209560276/10^8⟩
theorem cell10251_ok : cell10251.linearCheck = true ∨ cell10251.check = true :=
  Or.inl (by decide +kernel)

def cell10252 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 22, 22], ![90, 102, 138, 270, 270], 6544985/10^8, 311804063/10^8⟩
theorem cell10252_ok : cell10252.linearCheck = true ∨ cell10252.check = true :=
  Or.inl (by decide +kernel)

def cell10253 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 22, 23], ![90, 102, 138, 270, 282], 6544985/10^8, 298789316/10^8⟩
theorem cell10253_ok : cell10253.linearCheck = true ∨ cell10253.check = true :=
  Or.inl (by decide +kernel)

def cell10254 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 22, 24], ![90, 102, 138, 270, 294], 6544985/10^8, 285714177/10^8⟩
theorem cell10254_ok : cell10254.linearCheck = true ∨ cell10254.check = true :=
  Or.inl (by decide +kernel)

def cell10255 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 22, 25], ![90, 102, 138, 270, 306], 6544985/10^8, 272809724/10^8⟩
theorem cell10255_ok : cell10255.linearCheck = true ∨ cell10255.check = true :=
  Or.inr (by decide +kernel)

def cell10256 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 23, 23], ![90, 102, 138, 282, 282], 6544985/10^8, 285780585/10^8⟩
theorem cell10256_ok : cell10256.linearCheck = true ∨ cell10256.check = true :=
  Or.inl (by decide +kernel)

def cell10257 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 23, 24], ![90, 102, 138, 282, 294], 6544985/10^8, 272703788/10^8⟩
theorem cell10257_ok : cell10257.linearCheck = true ∨ cell10257.check = true :=
  Or.inr (by decide +kernel)

def cell10258 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 24, 27], ![90, 102, 138, 294, 330], 6544985/10^8, 222490150/10^8⟩
theorem cell10258_ok : cell10258.linearCheck = true ∨ cell10258.check = true :=
  Or.inr (by decide +kernel)

def cell10259 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 25, 26], ![90, 102, 138, 306, 318], 6544985/10^8, 221382496/10^8⟩
theorem cell10259_ok : cell10259.linearCheck = true ∨ cell10259.check = true :=
  Or.inr (by decide +kernel)

def cell10260 : QuadraticCell :=
  ⟨48, ![7, 8, 11, 25, 27], ![90, 102, 138, 306, 330], 6544985/10^8, 209705205/10^8⟩
theorem cell10260_ok : cell10260.linearCheck = true ∨ cell10260.check = true :=
  Or.inl (by decide +kernel)

def cell10261 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 22, 22], ![90, 102, 150, 270, 270], 6544985/10^8, 311651791/10^8⟩
theorem cell10261_ok : cell10261.linearCheck = true ∨ cell10261.check = true :=
  Or.inl (by decide +kernel)

def cell10262 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 22, 23], ![90, 102, 150, 270, 282], 6544985/10^8, 298705185/10^8⟩
theorem cell10262_ok : cell10262.linearCheck = true ∨ cell10262.check = true :=
  Or.inl (by decide +kernel)

def cell10263 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 22, 24], ![90, 102, 150, 270, 294], 6544985/10^8, 285626194/10^8⟩
theorem cell10263_ok : cell10263.linearCheck = true ∨ cell10263.check = true :=
  Or.inl (by decide +kernel)

def cell10264 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 22, 25], ![90, 102, 150, 270, 306], 6544985/10^8, 272635674/10^8⟩
theorem cell10264_ok : cell10264.linearCheck = true ∨ cell10264.check = true :=
  Or.inr (by decide +kernel)

def cell10265 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 23, 23], ![90, 102, 150, 282, 282], 6544985/10^8, 285770785/10^8⟩
theorem cell10265_ok : cell10265.linearCheck = true ∨ cell10265.check = true :=
  Or.inl (by decide +kernel)

def cell10266 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 23, 24], ![90, 102, 150, 282, 294], 6544985/10^8, 272693518/10^8⟩
theorem cell10266_ok : cell10266.linearCheck = true ∨ cell10266.check = true :=
  Or.inr (by decide +kernel)

def cell10267 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 24, 27], ![90, 102, 150, 294, 330], 6544985/10^8, 221883017/10^8⟩
theorem cell10267_ok : cell10267.linearCheck = true ∨ cell10267.check = true :=
  Or.inr (by decide +kernel)

def cell10268 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 25, 26], ![90, 102, 150, 306, 318], 6544985/10^8, 220967657/10^8⟩
theorem cell10268_ok : cell10268.linearCheck = true ∨ cell10268.check = true :=
  Or.inr (by decide +kernel)

def cell10269 : QuadraticCell :=
  ⟨48, ![7, 8, 12, 25, 27], ![90, 102, 150, 306, 330], 6544985/10^8, 208954092/10^8⟩
theorem cell10269_ok : cell10269.linearCheck = true ∨ cell10269.check = true :=
  Or.inl (by decide +kernel)

def cell10270 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 22, 22], ![90, 102, 162, 270, 270], 6544985/10^8, 310337395/10^8⟩
theorem cell10270_ok : cell10270.linearCheck = true ∨ cell10270.check = true :=
  Or.inl (by decide +kernel)

def cell10271 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 22, 23], ![90, 102, 162, 270, 282], 6544985/10^8, 297482464/10^8⟩
theorem cell10271_ok : cell10271.linearCheck = true ∨ cell10271.check = true :=
  Or.inl (by decide +kernel)

def cell10272 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 22, 24], ![90, 102, 162, 270, 294], 6544985/10^8, 284425770/10^8⟩
theorem cell10272_ok : cell10272.linearCheck = true ∨ cell10272.check = true :=
  Or.inl (by decide +kernel)

def cell10273 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 22, 25], ![90, 102, 162, 270, 306], 6544985/10^8, 271377792/10^8⟩
theorem cell10273_ok : cell10273.linearCheck = true ∨ cell10273.check = true :=
  Or.inr (by decide +kernel)

def cell10274 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 23, 23], ![90, 102, 162, 282, 282], 6544985/10^8, 284648097/10^8⟩
theorem cell10274_ok : cell10274.linearCheck = true ∨ cell10274.check = true :=
  Or.inl (by decide +kernel)

def cell10275 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 23, 24], ![90, 102, 162, 282, 294], 6544985/10^8, 271599005/10^8⟩
theorem cell10275_ok : cell10275.linearCheck = true ∨ cell10275.check = true :=
  Or.inr (by decide +kernel)

def cell10276 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 24, 27], ![90, 102, 162, 294, 330], 6544985/10^8, 220335582/10^8⟩
theorem cell10276_ok : cell10276.linearCheck = true ∨ cell10276.check = true :=
  Or.inr (by decide +kernel)

def cell10277 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 25, 26], ![90, 102, 162, 306, 318], 6544985/10^8, 219615505/10^8⟩
theorem cell10277_ok : cell10277.linearCheck = true ∨ cell10277.check = true :=
  Or.inr (by decide +kernel)

def cell10278 : QuadraticCell :=
  ⟨48, ![7, 8, 13, 25, 27], ![90, 102, 162, 306, 330], 6544985/10^8, 207310173/10^8⟩
theorem cell10278_ok : cell10278.linearCheck = true ∨ cell10278.check = true :=
  Or.inl (by decide +kernel)

def cell10279 : QuadraticCell :=
  ⟨48, ![7, 8, 14, 22, 24], ![90, 102, 174, 270, 294], 6544985/10^8, 282119453/10^8⟩
theorem cell10279_ok : cell10279.linearCheck = true ∨ cell10279.check = true :=
  Or.inl (by decide +kernel)

def cell10280 : QuadraticCell :=
  ⟨48, ![7, 8, 14, 24, 27], ![90, 102, 174, 294, 330], 6544985/10^8, 217854680/10^8⟩
theorem cell10280_ok : cell10280.linearCheck = true ∨ cell10280.check = true :=
  Or.inr (by decide +kernel)

def cell10281 : QuadraticCell :=
  ⟨48, ![7, 8, 14, 25, 26], ![90, 102, 174, 306, 318], 6544985/10^8, 217331997/10^8⟩
theorem cell10281_ok : cell10281.linearCheck = true ∨ cell10281.check = true :=
  Or.inr (by decide +kernel)

def cell10282 : QuadraticCell :=
  ⟨48, ![7, 8, 14, 25, 27], ![90, 102, 174, 306, 330], 6544985/10^8, 204780536/10^8⟩
theorem cell10282_ok : cell10282.linearCheck = true ∨ cell10282.check = true :=
  Or.inl (by decide +kernel)

def cell10283 : QuadraticCell :=
  ⟨48, ![7, 8, 15, 22, 24], ![90, 102, 186, 270, 294], 6544985/10^8, 278719899/10^8⟩
theorem cell10283_ok : cell10283.linearCheck = true ∨ cell10283.check = true :=
  Or.inl (by decide +kernel)

def cell10284 : QuadraticCell :=
  ⟨48, ![7, 8, 15, 24, 27], ![90, 102, 186, 294, 330], 6544985/10^8, 214451283/10^8⟩
theorem cell10284_ok : cell10284.linearCheck = true ∨ cell10284.check = true :=
  Or.inr (by decide +kernel)

def cell10285 : QuadraticCell :=
  ⟨48, ![7, 8, 15, 25, 26], ![90, 102, 186, 306, 318], 6544985/10^8, 214127199/10^8⟩
theorem cell10285_ok : cell10285.linearCheck = true ∨ cell10285.check = true :=
  Or.inr (by decide +kernel)

def cell10286 : QuadraticCell :=
  ⟨48, ![7, 8, 15, 25, 27], ![90, 102, 186, 306, 330], 6544985/10^8, 201376087/10^8⟩
theorem cell10286_ok : cell10286.linearCheck = true ∨ cell10286.check = true :=
  Or.inl (by decide +kernel)

def cell10287 : QuadraticCell :=
  ⟨48, ![7, 8, 15, 36, 38], ![90, 102, 186, 438, 462], 6544985/10^8, 205814169/10^8⟩
theorem cell10287_ok : cell10287.linearCheck = true ∨ cell10287.check = true :=
  Or.inl (by decide +kernel)

def cell10288 : QuadraticCell :=
  ⟨48, ![7, 8, 16, 24, 27], ![90, 102, 198, 294, 330], 6544985/10^8, 210140470/10^8⟩
theorem cell10288_ok : cell10288.linearCheck = true ∨ cell10288.check = true :=
  Or.inl (by decide +kernel)

def cell10289 : QuadraticCell :=
  ⟨48, ![7, 8, 16, 25, 26], ![90, 102, 198, 306, 318], 6544985/10^8, 210015265/10^8⟩
theorem cell10289_ok : cell10289.linearCheck = true ∨ cell10289.check = true :=
  Or.inl (by decide +kernel)

def cell10290 : QuadraticCell :=
  ⟨48, ![7, 8, 16, 25, 27], ![90, 102, 198, 306, 330], 6544985/10^8, 197111515/10^8⟩
theorem cell10290_ok : cell10290.linearCheck = true ∨ cell10290.check = true :=
  Or.inl (by decide +kernel)

def cell10291 : QuadraticCell :=
  ⟨48, ![7, 8, 16, 36, 38], ![90, 102, 198, 438, 462], 6544985/10^8, 192976021/10^8⟩
theorem cell10291_ok : cell10291.linearCheck = true ∨ cell10291.check = true :=
  Or.inl (by decide +kernel)

def cell10292 : QuadraticCell :=
  ⟨48, ![7, 8, 16, 36, 39], ![90, 102, 198, 438, 474], 6544985/10^8, 206028052/10^8⟩
theorem cell10292_ok : cell10292.linearCheck = true ∨ cell10292.check = true :=
  Or.inl (by decide +kernel)

def cell10293 : QuadraticCell :=
  ⟨48, ![7, 8, 16, 37, 38], ![90, 102, 198, 450, 462], 6544985/10^8, 205827984/10^8⟩
theorem cell10293_ok : cell10293.linearCheck = true ∨ cell10293.check = true :=
  Or.inl (by decide +kernel)

def cell10294 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 24, 26], ![90, 102, 210, 294, 318], 6544985/10^8, 217936712/10^8⟩
theorem cell10294_ok : cell10294.linearCheck = true ∨ cell10294.check = true :=
  Or.inr (by decide +kernel)

def cell10295 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 24, 27], ![90, 102, 210, 294, 330], 6544985/10^8, 204941388/10^8⟩
theorem cell10295_ok : cell10295.linearCheck = true ∨ cell10295.check = true :=
  Or.inl (by decide +kernel)

def cell10296 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 25, 26], ![90, 102, 210, 306, 318], 6544985/10^8, 205014390/10^8⟩
theorem cell10296_ok : cell10296.linearCheck = true ∨ cell10296.check = true :=
  Or.inl (by decide +kernel)

def cell10297 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 25, 27], ![90, 102, 210, 306, 330], 6544985/10^8, 192005227/10^8⟩
theorem cell10297_ok : cell10297.linearCheck = true ∨ cell10297.check = true :=
  Or.inl (by decide +kernel)

def cell10298 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 36, 38], ![90, 102, 210, 438, 462], 6544985/10^8, 180651546/10^8⟩
theorem cell10298_ok : cell10298.linearCheck = true ∨ cell10298.check = true :=
  Or.inl (by decide +kernel)

def cell10299 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 36, 39], ![90, 102, 210, 438, 474], 6544985/10^8, 193680792/10^8⟩
theorem cell10299_ok : cell10299.linearCheck = true ∨ cell10299.check = true :=
  Or.inl (by decide +kernel)

def cell10300 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 37, 38], ![90, 102, 210, 450, 462], 6544985/10^8, 193556288/10^8⟩
theorem cell10300_ok : cell10300.linearCheck = true ∨ cell10300.check = true :=
  Or.inl (by decide +kernel)

def cell10301 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 37, 39], ![90, 102, 210, 450, 474], 6544985/10^8, 206571658/10^8⟩
theorem cell10301_ok : cell10301.linearCheck = true ∨ cell10301.check = true :=
  Or.inl (by decide +kernel)

def cell10302 : QuadraticCell :=
  ⟨48, ![7, 8, 17, 38, 38], ![90, 102, 210, 462, 462], 6544985/10^8, 206632229/10^8⟩
theorem cell10302_ok : cell10302.linearCheck = true ∨ cell10302.check = true :=
  Or.inl (by decide +kernel)

def cell10303 : QuadraticCell :=
  ⟨48, ![7, 8, 18, 38, 38], ![90, 102, 222, 462, 462], 6544985/10^8, 195238364/10^8⟩
theorem cell10303_ok : cell10303.linearCheck = true ∨ cell10303.check = true :=
  Or.inl (by decide +kernel)

def cell10304 : QuadraticCell :=
  ⟨48, ![7, 8, 18, 38, 39], ![90, 102, 222, 462, 474], 6544985/10^8, 208204115/10^8⟩
theorem cell10304_ok : cell10304.linearCheck = true ∨ cell10304.check = true :=
  Or.inl (by decide +kernel)

def cell10305 : QuadraticCell :=
  ⟨48, ![7, 8, 19, 38, 38], ![90, 102, 234, 462, 462], 6544985/10^8, 185083560/10^8⟩
theorem cell10305_ok : cell10305.linearCheck = true ∨ cell10305.check = true :=
  Or.inl (by decide +kernel)

def cell10306 : QuadraticCell :=
  ⟨48, ![7, 8, 19, 38, 39], ![90, 102, 234, 462, 474], 6544985/10^8, 197965907/10^8⟩
theorem cell10306_ok : cell10306.linearCheck = true ∨ cell10306.check = true :=
  Or.inl (by decide +kernel)

def cell10307 : QuadraticCell :=
  ⟨48, ![7, 8, 19, 38, 40], ![90, 102, 234, 462, 486], 6544985/10^8, 210499947/10^8⟩
theorem cell10307_ok : cell10307.linearCheck = true ∨ cell10307.check = true :=
  Or.inl (by decide +kernel)

def cell10308 : QuadraticCell :=
  ⟨48, ![7, 8, 19, 39, 39], ![90, 102, 234, 474, 474], 6544985/10^8, 210872667/10^8⟩
theorem cell10308_ok : cell10308.linearCheck = true ∨ cell10308.check = true :=
  Or.inl (by decide +kernel)

def cell10309 : QuadraticCell :=
  ⟨48, ![7, 8, 20, 38, 40], ![90, 102, 246, 462, 486], 6544985/10^8, 201651013/10^8⟩
theorem cell10309_ok : cell10309.linearCheck = true ∨ cell10309.check = true :=
  Or.inl (by decide +kernel)

def cell10310 : QuadraticCell :=
  ⟨48, ![7, 8, 20, 39, 40], ![90, 102, 246, 474, 486], 6544985/10^8, 214494057/10^8⟩
theorem cell10310_ok : cell10310.linearCheck = true ∨ cell10310.check = true :=
  Or.inr (by decide +kernel)

def cell10311 : QuadraticCell :=
  ⟨48, ![7, 8, 21, 38, 40], ![90, 102, 258, 462, 486], 6544985/10^8, 194694506/10^8⟩
theorem cell10311_ok : cell10311.linearCheck = true ∨ cell10311.check = true :=
  Or.inl (by decide +kernel)

def cell10312 : QuadraticCell :=
  ⟨48, ![7, 8, 21, 39, 40], ![90, 102, 258, 474, 486], 6544985/10^8, 207385015/10^8⟩
theorem cell10312_ok : cell10312.linearCheck = true ∨ cell10312.check = true :=
  Or.inl (by decide +kernel)

def cell10313 : QuadraticCell :=
  ⟨48, ![7, 8, 22, 38, 40], ![90, 102, 270, 462, 486], 6544985/10^8, 189962793/10^8⟩
theorem cell10313_ok : cell10313.linearCheck = true ∨ cell10313.check = true :=
  Or.inl (by decide +kernel)

def cell10314 : QuadraticCell :=
  ⟨48, ![7, 8, 22, 39, 40], ![90, 102, 270, 474, 486], 6544985/10^8, 202435508/10^8⟩
theorem cell10314_ok : cell10314.linearCheck = true ∨ cell10314.check = true :=
  Or.inl (by decide +kernel)

def cell10315 : QuadraticCell :=
  ⟨48, ![7, 8, 23, 38, 40], ![90, 102, 282, 462, 486], 6544985/10^8, 187707243/10^8⟩
theorem cell10315_ok : cell10315.linearCheck = true ∨ cell10315.check = true :=
  Or.inl (by decide +kernel)

def cell10316 : QuadraticCell :=
  ⟨48, ![7, 8, 23, 39, 40], ![90, 102, 282, 474, 486], 6544985/10^8, 199892918/10^8⟩
theorem cell10316_ok : cell10316.linearCheck = true ∨ cell10316.check = true :=
  Or.inl (by decide +kernel)

def cell10317 : QuadraticCell :=
  ⟨48, ![7, 8, 24, 38, 40], ![90, 102, 294, 462, 486], 6544985/10^8, 188055751/10^8⟩
theorem cell10317_ok : cell10317.linearCheck = true ∨ cell10317.check = true :=
  Or.inl (by decide +kernel)

def cell10318 : QuadraticCell :=
  ⟨48, ![7, 8, 25, 38, 40], ![90, 102, 306, 462, 486], 6544985/10^8, 190988196/10^8⟩
theorem cell10318_ok : cell10318.linearCheck = true ∨ cell10318.check = true :=
  Or.inl (by decide +kernel)

def cell10319 : QuadraticCell :=
  ⟨48, ![7, 8, 26, 38, 38], ![90, 102, 318, 462, 462], 6544985/10^8, 176241656/10^8⟩
theorem cell10319_ok : cell10319.linearCheck = true ∨ cell10319.check = true :=
  Or.inl (by decide +kernel)

def cell10320 : QuadraticCell :=
  ⟨48, ![7, 8, 26, 38, 39], ![90, 102, 318, 462, 474], 6544985/10^8, 186651051/10^8⟩
theorem cell10320_ok : cell10320.linearCheck = true ∨ cell10320.check = true :=
  Or.inl (by decide +kernel)

def cell10321 : QuadraticCell :=
  ⟨48, ![7, 8, 26, 38, 40], ![90, 102, 318, 462, 486], 6544985/10^8, 196340438/10^8⟩
theorem cell10321_ok : cell10321.linearCheck = true ∨ cell10321.check = true :=
  Or.inl (by decide +kernel)

def cell10322 : QuadraticCell :=
  ⟨48, ![7, 8, 26, 39, 39], ![90, 102, 318, 474, 474], 6544985/10^8, 197378604/10^8⟩
theorem cell10322_ok : cell10322.linearCheck = true ∨ cell10322.check = true :=
  Or.inl (by decide +kernel)

def cell10323 : QuadraticCell :=
  ⟨48, ![7, 8, 27, 38, 38], ![90, 102, 330, 462, 462], 6544985/10^8, 184675240/10^8⟩
theorem cell10323_ok : cell10323.linearCheck = true ∨ cell10323.check = true :=
  Or.inl (by decide +kernel)

def cell10324 : QuadraticCell :=
  ⟨48, ![7, 8, 27, 38, 39], ![90, 102, 330, 462, 474], 6544985/10^8, 194634112/10^8⟩
theorem cell10324_ok : cell10324.linearCheck = true ∨ cell10324.check = true :=
  Or.inl (by decide +kernel)

def cell10325 : QuadraticCell :=
  ⟨48, ![7, 8, 27, 38, 40], ![90, 102, 330, 462, 486], 6544985/10^8, 203835041/10^8⟩
theorem cell10325_ok : cell10325.linearCheck = true ∨ cell10325.check = true :=
  Or.inl (by decide +kernel)

def cell10326 : QuadraticCell :=
  ⟨48, ![7, 8, 27, 39, 39], ![90, 102, 330, 474, 474], 6544985/10^8, 204944228/10^8⟩
theorem cell10326_ok : cell10326.linearCheck = true ∨ cell10326.check = true :=
  Or.inl (by decide +kernel)

def cell10327 : QuadraticCell :=
  ⟨48, ![7, 8, 28, 38, 38], ![90, 102, 342, 462, 462], 6544985/10^8, 194767033/10^8⟩
theorem cell10327_ok : cell10327.linearCheck = true ∨ cell10327.check = true :=
  Or.inl (by decide +kernel)

def cell10328 : QuadraticCell :=
  ⟨48, ![7, 8, 28, 38, 39], ![90, 102, 342, 462, 474], 6544985/10^8, 204343724/10^8⟩
theorem cell10328_ok : cell10328.linearCheck = true ∨ cell10328.check = true :=
  Or.inl (by decide +kernel)

def cell10329 : QuadraticCell :=
  ⟨48, ![7, 8, 28, 38, 40], ![90, 102, 342, 462, 486], 6544985/10^8, 213125886/10^8⟩
theorem cell10329_ok : cell10329.linearCheck = true ∨ cell10329.check = true :=
  Or.inr (by decide +kernel)

def cell10330 : QuadraticCell :=
  ⟨48, ![7, 8, 28, 39, 39], ![90, 102, 342, 474, 474], 6544985/10^8, 214291211/10^8⟩
theorem cell10330_ok : cell10330.linearCheck = true ∨ cell10330.check = true :=
  Or.inr (by decide +kernel)

def cell10331 : QuadraticCell :=
  ⟨48, ![7, 8, 29, 38, 38], ![90, 102, 354, 462, 462], 6544985/10^8, 206114920/10^8⟩
theorem cell10331_ok : cell10331.linearCheck = true ∨ cell10331.check = true :=
  Or.inl (by decide +kernel)

def cell10332 : QuadraticCell :=
  ⟨48, ![7, 9, 9, 22, 22], ![90, 114, 114, 270, 270], 6544985/10^8, 312450272/10^8⟩
theorem cell10332_ok : cell10332.linearCheck = true ∨ cell10332.check = true :=
  Or.inl (by decide +kernel)

def cell10333 : QuadraticCell :=
  ⟨48, ![7, 9, 9, 22, 23], ![90, 114, 114, 270, 282], 6544985/10^8, 299390300/10^8⟩
theorem cell10333_ok : cell10333.linearCheck = true ∨ cell10333.check = true :=
  Or.inl (by decide +kernel)

def cell10334 : QuadraticCell :=
  ⟨48, ![7, 9, 9, 22, 24], ![90, 114, 114, 270, 294], 6544985/10^8, 286346585/10^8⟩
theorem cell10334_ok : cell10334.linearCheck = true ∨ cell10334.check = true :=
  Or.inl (by decide +kernel)

def cell10335 : QuadraticCell :=
  ⟨48, ![7, 9, 9, 22, 25], ![90, 114, 114, 270, 306], 6544985/10^8, 273560494/10^8⟩
theorem cell10335_ok : cell10335.linearCheck = true ∨ cell10335.check = true :=
  Or.inr (by decide +kernel)

def cell10336 : QuadraticCell :=
  ⟨48, ![7, 9, 9, 23, 23], ![90, 114, 114, 282, 282], 6544985/10^8, 286332213/10^8⟩
theorem cell10336_ok : cell10336.linearCheck = true ∨ cell10336.check = true :=
  Or.inl (by decide +kernel)

def cell10337 : QuadraticCell :=
  ⟨48, ![7, 9, 9, 23, 24], ![90, 114, 114, 282, 294], 6544985/10^8, 273285984/10^8⟩
theorem cell10337_ok : cell10337.linearCheck = true ∨ cell10337.check = true :=
  Or.inr (by decide +kernel)

def cell10338 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 22, 22], ![90, 114, 126, 270, 270], 6544985/10^8, 315130463/10^8⟩
theorem cell10338_ok : cell10338.linearCheck = true ∨ cell10338.check = true :=
  Or.inl (by decide +kernel)

def cell10339 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 22, 23], ![90, 114, 126, 270, 282], 6544985/10^8, 302112431/10^8⟩
theorem cell10339_ok : cell10339.linearCheck = true ∨ cell10339.check = true :=
  Or.inl (by decide +kernel)

def cell10340 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 22, 24], ![90, 114, 126, 270, 294], 6544985/10^8, 289038348/10^8⟩
theorem cell10340_ok : cell10340.linearCheck = true ∨ cell10340.check = true :=
  Or.inl (by decide +kernel)

def cell10341 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 22, 25], ![90, 114, 126, 270, 306], 6544985/10^8, 276139797/10^8⟩
theorem cell10341_ok : cell10341.linearCheck = true ∨ cell10341.check = true :=
  Or.inr (by decide +kernel)

def cell10342 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 23, 23], ![90, 114, 126, 282, 282], 6544985/10^8, 289100050/10^8⟩
theorem cell10342_ok : cell10342.linearCheck = true ∨ cell10342.check = true :=
  Or.inl (by decide +kernel)

def cell10343 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 23, 24], ![90, 114, 126, 282, 294], 6544985/10^8, 276024206/10^8⟩
theorem cell10343_ok : cell10343.linearCheck = true ∨ cell10343.check = true :=
  Or.inr (by decide +kernel)

def cell10344 : QuadraticCell :=
  ⟨48, ![7, 9, 10, 25, 27], ![90, 114, 126, 306, 330], 6544985/10^8, 213069671/10^8⟩
theorem cell10344_ok : cell10344.linearCheck = true ∨ cell10344.check = true :=
  Or.inr (by decide +kernel)

def cell10345 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 22, 22], ![90, 114, 138, 270, 270], 6544985/10^8, 316649726/10^8⟩
theorem cell10345_ok : cell10345.linearCheck = true ∨ cell10345.check = true :=
  Or.inl (by decide +kernel)

def cell10346 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 22, 23], ![90, 114, 138, 270, 282], 6544985/10^8, 303696824/10^8⟩
theorem cell10346_ok : cell10346.linearCheck = true ∨ cell10346.check = true :=
  Or.inl (by decide +kernel)

def cell10347 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 22, 24], ![90, 114, 138, 270, 294], 6544985/10^8, 290617171/10^8⟩
theorem cell10347_ok : cell10347.linearCheck = true ∨ cell10347.check = true :=
  Or.inl (by decide +kernel)

def cell10348 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 22, 25], ![90, 114, 138, 270, 306], 6544985/10^8, 277632476/10^8⟩
theorem cell10348_ok : cell10348.linearCheck = true ∨ cell10348.check = true :=
  Or.inr (by decide +kernel)

def cell10349 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 23, 23], ![90, 114, 138, 282, 282], 6544985/10^8, 290755359/10^8⟩
theorem cell10349_ok : cell10349.linearCheck = true ∨ cell10349.check = true :=
  Or.inl (by decide +kernel)

def cell10350 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 23, 24], ![90, 114, 138, 282, 294], 6544985/10^8, 277677035/10^8⟩
theorem cell10350_ok : cell10350.linearCheck = true ∨ cell10350.check = true :=
  Or.inl (by decide +kernel)

def cell10351 : QuadraticCell :=
  ⟨48, ![7, 9, 11, 25, 27], ![90, 114, 138, 306, 330], 6544985/10^8, 213985966/10^8⟩
theorem cell10351_ok : cell10351.linearCheck = true ∨ cell10351.check = true :=
  Or.inr (by decide +kernel)

def cell10352 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 22, 22], ![90, 114, 150, 270, 270], 6544985/10^8, 316998850/10^8⟩
theorem cell10352_ok : cell10352.linearCheck = true ∨ cell10352.check = true :=
  Or.inl (by decide +kernel)

def cell10353 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 22, 23], ![90, 114, 150, 270, 282], 6544985/10^8, 304134263/10^8⟩
theorem cell10353_ok : cell10353.linearCheck = true ∨ cell10353.check = true :=
  Or.inl (by decide +kernel)

def cell10354 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 22, 24], ![90, 114, 150, 270, 294], 6544985/10^8, 291074267/10^8⟩
theorem cell10354_ok : cell10354.linearCheck = true ∨ cell10354.check = true :=
  Or.inl (by decide +kernel)

def cell10355 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 22, 25], ![90, 114, 150, 270, 306], 6544985/10^8, 278030599/10^8⟩
theorem cell10355_ok : cell10355.linearCheck = true ∨ cell10355.check = true :=
  Or.inl (by decide +kernel)

def cell10356 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 23, 23], ![90, 114, 150, 282, 282], 6544985/10^8, 291288919/10^8⟩
theorem cell10356_ok : cell10356.linearCheck = true ∨ cell10356.check = true :=
  Or.inl (by decide +kernel)

def cell10357 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 23, 24], ![90, 114, 150, 282, 294], 6544985/10^8, 278235676/10^8⟩
theorem cell10357_ok : cell10357.linearCheck = true ∨ cell10357.check = true :=
  Or.inl (by decide +kernel)

def cell10358 : QuadraticCell :=
  ⟨48, ![7, 9, 12, 25, 27], ![90, 114, 150, 306, 330], 6544985/10^8, 213989929/10^8⟩
theorem cell10358_ok : cell10358.linearCheck = true ∨ cell10358.check = true :=
  Or.inr (by decide +kernel)

def cell10359 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 22, 22], ![90, 114, 162, 270, 270], 6544985/10^8, 316175724/10^8⟩
theorem cell10359_ok : cell10359.linearCheck = true ∨ cell10359.check = true :=
  Or.inl (by decide +kernel)

def cell10360 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 22, 23], ![90, 114, 162, 270, 282], 6544985/10^8, 303422209/10^8⟩
theorem cell10360_ok : cell10360.linearCheck = true ∨ cell10360.check = true :=
  Or.inl (by decide +kernel)

def cell10361 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 22, 24], ![90, 114, 162, 270, 294], 6544985/10^8, 290407099/10^8⟩
theorem cell10361_ok : cell10361.linearCheck = true ∨ cell10361.check = true :=
  Or.inl (by decide +kernel)

def cell10362 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 22, 25], ![90, 114, 162, 270, 306], 6544985/10^8, 277332053/10^8⟩
theorem cell10362_ok : cell10362.linearCheck = true ∨ cell10362.check = true :=
  Or.inr (by decide +kernel)

def cell10363 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 23, 23], ![90, 114, 162, 282, 282], 6544985/10^8, 290697766/10^8⟩
theorem cell10363_ok : cell10363.linearCheck = true ∨ cell10363.check = true :=
  Or.inl (by decide +kernel)

def cell10364 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 23, 24], ![90, 114, 162, 282, 294], 6544985/10^8, 277697164/10^8⟩
theorem cell10364_ok : cell10364.linearCheck = true ∨ cell10364.check = true :=
  Or.inl (by decide +kernel)

def cell10365 : QuadraticCell :=
  ⟨48, ![7, 9, 13, 25, 27], ![90, 114, 162, 306, 330], 6544985/10^8, 213081543/10^8⟩
theorem cell10365_ok : cell10365.linearCheck = true ∨ cell10365.check = true :=
  Or.inr (by decide +kernel)

def cell10366 : QuadraticCell :=
  ⟨48, ![7, 9, 14, 22, 24], ![90, 114, 174, 270, 294], 6544985/10^8, 288619369/10^8⟩
theorem cell10366_ok : cell10366.linearCheck = true ∨ cell10366.check = true :=
  Or.inl (by decide +kernel)

def cell10367 : QuadraticCell :=
  ⟨48, ![7, 9, 14, 22, 25], ![90, 114, 174, 270, 306], 6544985/10^8, 275540545/10^8⟩
theorem cell10367_ok : cell10367.linearCheck = true ∨ cell10367.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell9984, cell9985, cell9986, cell9987, cell9988, cell9989, cell9990, cell9991, cell9992, cell9993, cell9994, cell9995]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9984_ok
  · exact cell9985_ok
  · exact cell9986_ok
  · exact cell9987_ok
  · exact cell9988_ok
  · exact cell9989_ok
  · exact cell9990_ok
  · exact cell9991_ok
  · exact cell9992_ok
  · exact cell9993_ok
  · exact cell9994_ok
  · exact cell9995_ok

def part1 : List QuadraticCell := [cell9996, cell9997, cell9998, cell9999, cell10000, cell10001, cell10002, cell10003, cell10004, cell10005, cell10006, cell10007]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9996_ok
  · exact cell9997_ok
  · exact cell9998_ok
  · exact cell9999_ok
  · exact cell10000_ok
  · exact cell10001_ok
  · exact cell10002_ok
  · exact cell10003_ok
  · exact cell10004_ok
  · exact cell10005_ok
  · exact cell10006_ok
  · exact cell10007_ok

def part2 : List QuadraticCell := [cell10008, cell10009, cell10010, cell10011, cell10012, cell10013, cell10014, cell10015, cell10016, cell10017, cell10018, cell10019]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10008_ok
  · exact cell10009_ok
  · exact cell10010_ok
  · exact cell10011_ok
  · exact cell10012_ok
  · exact cell10013_ok
  · exact cell10014_ok
  · exact cell10015_ok
  · exact cell10016_ok
  · exact cell10017_ok
  · exact cell10018_ok
  · exact cell10019_ok

def part3 : List QuadraticCell := [cell10020, cell10021, cell10022, cell10023, cell10024, cell10025, cell10026, cell10027, cell10028, cell10029, cell10030, cell10031]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10020_ok
  · exact cell10021_ok
  · exact cell10022_ok
  · exact cell10023_ok
  · exact cell10024_ok
  · exact cell10025_ok
  · exact cell10026_ok
  · exact cell10027_ok
  · exact cell10028_ok
  · exact cell10029_ok
  · exact cell10030_ok
  · exact cell10031_ok

def part4 : List QuadraticCell := [cell10032, cell10033, cell10034, cell10035, cell10036, cell10037, cell10038, cell10039, cell10040, cell10041, cell10042, cell10043]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10032_ok
  · exact cell10033_ok
  · exact cell10034_ok
  · exact cell10035_ok
  · exact cell10036_ok
  · exact cell10037_ok
  · exact cell10038_ok
  · exact cell10039_ok
  · exact cell10040_ok
  · exact cell10041_ok
  · exact cell10042_ok
  · exact cell10043_ok

def part5 : List QuadraticCell := [cell10044, cell10045, cell10046, cell10047, cell10048, cell10049, cell10050, cell10051, cell10052, cell10053, cell10054, cell10055]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10044_ok
  · exact cell10045_ok
  · exact cell10046_ok
  · exact cell10047_ok
  · exact cell10048_ok
  · exact cell10049_ok
  · exact cell10050_ok
  · exact cell10051_ok
  · exact cell10052_ok
  · exact cell10053_ok
  · exact cell10054_ok
  · exact cell10055_ok

def part6 : List QuadraticCell := [cell10056, cell10057, cell10058, cell10059, cell10060, cell10061, cell10062, cell10063, cell10064, cell10065, cell10066, cell10067]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10056_ok
  · exact cell10057_ok
  · exact cell10058_ok
  · exact cell10059_ok
  · exact cell10060_ok
  · exact cell10061_ok
  · exact cell10062_ok
  · exact cell10063_ok
  · exact cell10064_ok
  · exact cell10065_ok
  · exact cell10066_ok
  · exact cell10067_ok

def part7 : List QuadraticCell := [cell10068, cell10069, cell10070, cell10071, cell10072, cell10073, cell10074, cell10075, cell10076, cell10077, cell10078, cell10079]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10068_ok
  · exact cell10069_ok
  · exact cell10070_ok
  · exact cell10071_ok
  · exact cell10072_ok
  · exact cell10073_ok
  · exact cell10074_ok
  · exact cell10075_ok
  · exact cell10076_ok
  · exact cell10077_ok
  · exact cell10078_ok
  · exact cell10079_ok

def part8 : List QuadraticCell := [cell10080, cell10081, cell10082, cell10083, cell10084, cell10085, cell10086, cell10087, cell10088, cell10089, cell10090, cell10091]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10080_ok
  · exact cell10081_ok
  · exact cell10082_ok
  · exact cell10083_ok
  · exact cell10084_ok
  · exact cell10085_ok
  · exact cell10086_ok
  · exact cell10087_ok
  · exact cell10088_ok
  · exact cell10089_ok
  · exact cell10090_ok
  · exact cell10091_ok

def part9 : List QuadraticCell := [cell10092, cell10093, cell10094, cell10095, cell10096, cell10097, cell10098, cell10099, cell10100, cell10101, cell10102, cell10103]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10092_ok
  · exact cell10093_ok
  · exact cell10094_ok
  · exact cell10095_ok
  · exact cell10096_ok
  · exact cell10097_ok
  · exact cell10098_ok
  · exact cell10099_ok
  · exact cell10100_ok
  · exact cell10101_ok
  · exact cell10102_ok
  · exact cell10103_ok

def part10 : List QuadraticCell := [cell10104, cell10105, cell10106, cell10107, cell10108, cell10109, cell10110, cell10111, cell10112, cell10113, cell10114, cell10115]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10104_ok
  · exact cell10105_ok
  · exact cell10106_ok
  · exact cell10107_ok
  · exact cell10108_ok
  · exact cell10109_ok
  · exact cell10110_ok
  · exact cell10111_ok
  · exact cell10112_ok
  · exact cell10113_ok
  · exact cell10114_ok
  · exact cell10115_ok

def part11 : List QuadraticCell := [cell10116, cell10117, cell10118, cell10119, cell10120, cell10121, cell10122, cell10123, cell10124, cell10125, cell10126, cell10127]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10116_ok
  · exact cell10117_ok
  · exact cell10118_ok
  · exact cell10119_ok
  · exact cell10120_ok
  · exact cell10121_ok
  · exact cell10122_ok
  · exact cell10123_ok
  · exact cell10124_ok
  · exact cell10125_ok
  · exact cell10126_ok
  · exact cell10127_ok

def part12 : List QuadraticCell := [cell10128, cell10129, cell10130, cell10131, cell10132, cell10133, cell10134, cell10135, cell10136, cell10137, cell10138, cell10139]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10128_ok
  · exact cell10129_ok
  · exact cell10130_ok
  · exact cell10131_ok
  · exact cell10132_ok
  · exact cell10133_ok
  · exact cell10134_ok
  · exact cell10135_ok
  · exact cell10136_ok
  · exact cell10137_ok
  · exact cell10138_ok
  · exact cell10139_ok

def part13 : List QuadraticCell := [cell10140, cell10141, cell10142, cell10143, cell10144, cell10145, cell10146, cell10147, cell10148, cell10149, cell10150, cell10151]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10140_ok
  · exact cell10141_ok
  · exact cell10142_ok
  · exact cell10143_ok
  · exact cell10144_ok
  · exact cell10145_ok
  · exact cell10146_ok
  · exact cell10147_ok
  · exact cell10148_ok
  · exact cell10149_ok
  · exact cell10150_ok
  · exact cell10151_ok

def part14 : List QuadraticCell := [cell10152, cell10153, cell10154, cell10155, cell10156, cell10157, cell10158, cell10159, cell10160, cell10161, cell10162, cell10163]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10152_ok
  · exact cell10153_ok
  · exact cell10154_ok
  · exact cell10155_ok
  · exact cell10156_ok
  · exact cell10157_ok
  · exact cell10158_ok
  · exact cell10159_ok
  · exact cell10160_ok
  · exact cell10161_ok
  · exact cell10162_ok
  · exact cell10163_ok

def part15 : List QuadraticCell := [cell10164, cell10165, cell10166, cell10167, cell10168, cell10169, cell10170, cell10171, cell10172, cell10173, cell10174, cell10175]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10164_ok
  · exact cell10165_ok
  · exact cell10166_ok
  · exact cell10167_ok
  · exact cell10168_ok
  · exact cell10169_ok
  · exact cell10170_ok
  · exact cell10171_ok
  · exact cell10172_ok
  · exact cell10173_ok
  · exact cell10174_ok
  · exact cell10175_ok

def part16 : List QuadraticCell := [cell10176, cell10177, cell10178, cell10179, cell10180, cell10181, cell10182, cell10183, cell10184, cell10185, cell10186, cell10187]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10176_ok
  · exact cell10177_ok
  · exact cell10178_ok
  · exact cell10179_ok
  · exact cell10180_ok
  · exact cell10181_ok
  · exact cell10182_ok
  · exact cell10183_ok
  · exact cell10184_ok
  · exact cell10185_ok
  · exact cell10186_ok
  · exact cell10187_ok

def part17 : List QuadraticCell := [cell10188, cell10189, cell10190, cell10191, cell10192, cell10193, cell10194, cell10195, cell10196, cell10197, cell10198, cell10199]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10188_ok
  · exact cell10189_ok
  · exact cell10190_ok
  · exact cell10191_ok
  · exact cell10192_ok
  · exact cell10193_ok
  · exact cell10194_ok
  · exact cell10195_ok
  · exact cell10196_ok
  · exact cell10197_ok
  · exact cell10198_ok
  · exact cell10199_ok

def part18 : List QuadraticCell := [cell10200, cell10201, cell10202, cell10203, cell10204, cell10205, cell10206, cell10207, cell10208, cell10209, cell10210, cell10211]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10200_ok
  · exact cell10201_ok
  · exact cell10202_ok
  · exact cell10203_ok
  · exact cell10204_ok
  · exact cell10205_ok
  · exact cell10206_ok
  · exact cell10207_ok
  · exact cell10208_ok
  · exact cell10209_ok
  · exact cell10210_ok
  · exact cell10211_ok

def part19 : List QuadraticCell := [cell10212, cell10213, cell10214, cell10215, cell10216, cell10217, cell10218, cell10219, cell10220, cell10221, cell10222, cell10223]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10212_ok
  · exact cell10213_ok
  · exact cell10214_ok
  · exact cell10215_ok
  · exact cell10216_ok
  · exact cell10217_ok
  · exact cell10218_ok
  · exact cell10219_ok
  · exact cell10220_ok
  · exact cell10221_ok
  · exact cell10222_ok
  · exact cell10223_ok

def part20 : List QuadraticCell := [cell10224, cell10225, cell10226, cell10227, cell10228, cell10229, cell10230, cell10231, cell10232, cell10233, cell10234, cell10235]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10224_ok
  · exact cell10225_ok
  · exact cell10226_ok
  · exact cell10227_ok
  · exact cell10228_ok
  · exact cell10229_ok
  · exact cell10230_ok
  · exact cell10231_ok
  · exact cell10232_ok
  · exact cell10233_ok
  · exact cell10234_ok
  · exact cell10235_ok

def part21 : List QuadraticCell := [cell10236, cell10237, cell10238, cell10239, cell10240, cell10241, cell10242, cell10243, cell10244, cell10245, cell10246, cell10247]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10236_ok
  · exact cell10237_ok
  · exact cell10238_ok
  · exact cell10239_ok
  · exact cell10240_ok
  · exact cell10241_ok
  · exact cell10242_ok
  · exact cell10243_ok
  · exact cell10244_ok
  · exact cell10245_ok
  · exact cell10246_ok
  · exact cell10247_ok

def part22 : List QuadraticCell := [cell10248, cell10249, cell10250, cell10251, cell10252, cell10253, cell10254, cell10255, cell10256, cell10257, cell10258, cell10259]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10248_ok
  · exact cell10249_ok
  · exact cell10250_ok
  · exact cell10251_ok
  · exact cell10252_ok
  · exact cell10253_ok
  · exact cell10254_ok
  · exact cell10255_ok
  · exact cell10256_ok
  · exact cell10257_ok
  · exact cell10258_ok
  · exact cell10259_ok

def part23 : List QuadraticCell := [cell10260, cell10261, cell10262, cell10263, cell10264, cell10265, cell10266, cell10267, cell10268, cell10269, cell10270, cell10271]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10260_ok
  · exact cell10261_ok
  · exact cell10262_ok
  · exact cell10263_ok
  · exact cell10264_ok
  · exact cell10265_ok
  · exact cell10266_ok
  · exact cell10267_ok
  · exact cell10268_ok
  · exact cell10269_ok
  · exact cell10270_ok
  · exact cell10271_ok

def part24 : List QuadraticCell := [cell10272, cell10273, cell10274, cell10275, cell10276, cell10277, cell10278, cell10279, cell10280, cell10281, cell10282, cell10283]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10272_ok
  · exact cell10273_ok
  · exact cell10274_ok
  · exact cell10275_ok
  · exact cell10276_ok
  · exact cell10277_ok
  · exact cell10278_ok
  · exact cell10279_ok
  · exact cell10280_ok
  · exact cell10281_ok
  · exact cell10282_ok
  · exact cell10283_ok

def part25 : List QuadraticCell := [cell10284, cell10285, cell10286, cell10287, cell10288, cell10289, cell10290, cell10291, cell10292, cell10293, cell10294, cell10295]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10284_ok
  · exact cell10285_ok
  · exact cell10286_ok
  · exact cell10287_ok
  · exact cell10288_ok
  · exact cell10289_ok
  · exact cell10290_ok
  · exact cell10291_ok
  · exact cell10292_ok
  · exact cell10293_ok
  · exact cell10294_ok
  · exact cell10295_ok

def part26 : List QuadraticCell := [cell10296, cell10297, cell10298, cell10299, cell10300, cell10301, cell10302, cell10303, cell10304, cell10305, cell10306, cell10307]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10296_ok
  · exact cell10297_ok
  · exact cell10298_ok
  · exact cell10299_ok
  · exact cell10300_ok
  · exact cell10301_ok
  · exact cell10302_ok
  · exact cell10303_ok
  · exact cell10304_ok
  · exact cell10305_ok
  · exact cell10306_ok
  · exact cell10307_ok

def part27 : List QuadraticCell := [cell10308, cell10309, cell10310, cell10311, cell10312, cell10313, cell10314, cell10315, cell10316, cell10317, cell10318, cell10319]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10308_ok
  · exact cell10309_ok
  · exact cell10310_ok
  · exact cell10311_ok
  · exact cell10312_ok
  · exact cell10313_ok
  · exact cell10314_ok
  · exact cell10315_ok
  · exact cell10316_ok
  · exact cell10317_ok
  · exact cell10318_ok
  · exact cell10319_ok

def part28 : List QuadraticCell := [cell10320, cell10321, cell10322, cell10323, cell10324, cell10325, cell10326, cell10327, cell10328, cell10329, cell10330, cell10331]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10320_ok
  · exact cell10321_ok
  · exact cell10322_ok
  · exact cell10323_ok
  · exact cell10324_ok
  · exact cell10325_ok
  · exact cell10326_ok
  · exact cell10327_ok
  · exact cell10328_ok
  · exact cell10329_ok
  · exact cell10330_ok
  · exact cell10331_ok

def part29 : List QuadraticCell := [cell10332, cell10333, cell10334, cell10335, cell10336, cell10337, cell10338, cell10339, cell10340, cell10341, cell10342, cell10343]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10332_ok
  · exact cell10333_ok
  · exact cell10334_ok
  · exact cell10335_ok
  · exact cell10336_ok
  · exact cell10337_ok
  · exact cell10338_ok
  · exact cell10339_ok
  · exact cell10340_ok
  · exact cell10341_ok
  · exact cell10342_ok
  · exact cell10343_ok

def part30 : List QuadraticCell := [cell10344, cell10345, cell10346, cell10347, cell10348, cell10349, cell10350, cell10351, cell10352, cell10353, cell10354, cell10355]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10344_ok
  · exact cell10345_ok
  · exact cell10346_ok
  · exact cell10347_ok
  · exact cell10348_ok
  · exact cell10349_ok
  · exact cell10350_ok
  · exact cell10351_ok
  · exact cell10352_ok
  · exact cell10353_ok
  · exact cell10354_ok
  · exact cell10355_ok

def part31 : List QuadraticCell := [cell10356, cell10357, cell10358, cell10359, cell10360, cell10361, cell10362, cell10363, cell10364, cell10365, cell10366, cell10367]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell10356_ok
  · exact cell10357_ok
  · exact cell10358_ok
  · exact cell10359_ok
  · exact cell10360_ok
  · exact cell10361_ok
  · exact cell10362_ok
  · exact cell10363_ok
  · exact cell10364_ok
  · exact cell10365_ok
  · exact cell10366_ok
  · exact cell10367_ok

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
end Profiles48_9984_10368
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_9984_10368.all_physical
