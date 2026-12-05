module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_6912_7296

def cell6912 : QuadraticCell :=
  ⟨48, ![2, 12, 32, 32, 43], ![30, 150, 390, 390, 522], 6544985/10^8, 209858347/10^8⟩
theorem cell6912_ok : cell6912.linearCheck = true ∨ cell6912.check = true :=
  Or.inl (by decide +kernel)

def cell6913 : QuadraticCell :=
  ⟨48, ![2, 12, 32, 33, 40], ![30, 150, 390, 402, 486], 6544985/10^8, 215379428/10^8⟩
theorem cell6913_ok : cell6913.linearCheck = true ∨ cell6913.check = true :=
  Or.inr (by decide +kernel)

def cell6914 : QuadraticCell :=
  ⟨48, ![2, 12, 34, 35, 43], ![30, 150, 414, 426, 522], 6544985/10^8, 273693127/10^8⟩
theorem cell6914_ok : cell6914.linearCheck = true ∨ cell6914.check = true :=
  Or.inr (by decide +kernel)

def cell6915 : QuadraticCell :=
  ⟨48, ![2, 12, 34, 35, 44], ![30, 150, 414, 426, 534], 6544985/10^8, 274835418/10^8⟩
theorem cell6915_ok : cell6915.linearCheck = true ∨ cell6915.check = true :=
  Or.inr (by decide +kernel)

def cell6916 : QuadraticCell :=
  ⟨48, ![2, 12, 35, 35, 42], ![30, 150, 426, 426, 510], 6544985/10^8, 283673724/10^8⟩
theorem cell6916_ok : cell6916.linearCheck = true ∨ cell6916.check = true :=
  Or.inl (by decide +kernel)

def cell6917 : QuadraticCell :=
  ⟨48, ![2, 12, 35, 35, 43], ![30, 150, 426, 426, 522], 6544985/10^8, 286103226/10^8⟩
theorem cell6917_ok : cell6917.linearCheck = true ∨ cell6917.check = true :=
  Or.inl (by decide +kernel)

def cell6918 : QuadraticCell :=
  ⟨48, ![2, 12, 35, 35, 44], ![30, 150, 426, 426, 534], 6544985/10^8, 287424062/10^8⟩
theorem cell6918_ok : cell6918.linearCheck = true ∨ cell6918.check = true :=
  Or.inl (by decide +kernel)

def cell6919 : QuadraticCell :=
  ⟨48, ![2, 13, 13, 37, 44], ![30, 162, 162, 450, 534], 6544985/10^8, 278481027/10^8⟩
theorem cell6919_ok : cell6919.linearCheck = true ∨ cell6919.check = true :=
  Or.inl (by decide +kernel)

def cell6920 : QuadraticCell :=
  ⟨48, ![2, 13, 14, 16, 24], ![30, 162, 174, 198, 294], 6544985/10^8, 301773027/10^8⟩
theorem cell6920_ok : cell6920.linearCheck = true ∨ cell6920.check = true :=
  Or.inl (by decide +kernel)

def cell6921 : QuadraticCell :=
  ⟨48, ![2, 13, 14, 16, 25], ![30, 162, 174, 198, 306], 6544985/10^8, 288747883/10^8⟩
theorem cell6921_ok : cell6921.linearCheck = true ∨ cell6921.check = true :=
  Or.inl (by decide +kernel)

def cell6922 : QuadraticCell :=
  ⟨48, ![2, 13, 14, 17, 24], ![30, 162, 174, 210, 294], 6544985/10^8, 294434001/10^8⟩
theorem cell6922_ok : cell6922.linearCheck = true ∨ cell6922.check = true :=
  Or.inl (by decide +kernel)

def cell6923 : QuadraticCell :=
  ⟨48, ![2, 13, 14, 17, 25], ![30, 162, 174, 210, 306], 6544985/10^8, 281373175/10^8⟩
theorem cell6923_ok : cell6923.linearCheck = true ∨ cell6923.check = true :=
  Or.inl (by decide +kernel)

def cell6924 : QuadraticCell :=
  ⟨48, ![2, 13, 15, 16, 24], ![30, 162, 186, 198, 294], 6544985/10^8, 297517628/10^8⟩
theorem cell6924_ok : cell6924.linearCheck = true ∨ cell6924.check = true :=
  Or.inl (by decide +kernel)

def cell6925 : QuadraticCell :=
  ⟨48, ![2, 13, 15, 16, 25], ![30, 162, 186, 198, 306], 6544985/10^8, 284453315/10^8⟩
theorem cell6925_ok : cell6925.linearCheck = true ∨ cell6925.check = true :=
  Or.inl (by decide +kernel)

def cell6926 : QuadraticCell :=
  ⟨48, ![2, 13, 15, 17, 24], ![30, 162, 186, 210, 294], 6544985/10^8, 290640164/10^8⟩
theorem cell6926_ok : cell6926.linearCheck = true ∨ cell6926.check = true :=
  Or.inl (by decide +kernel)

def cell6927 : QuadraticCell :=
  ⟨48, ![2, 13, 15, 17, 25], ![30, 162, 186, 210, 306], 6544985/10^8, 277560367/10^8⟩
theorem cell6927_ok : cell6927.linearCheck = true ∨ cell6927.check = true :=
  Or.inr (by decide +kernel)

def cell6928 : QuadraticCell :=
  ⟨48, ![2, 13, 18, 18, 28], ![30, 162, 222, 222, 342], 6544985/10^8, 214613715/10^8⟩
theorem cell6928_ok : cell6928.linearCheck = true ∨ cell6928.check = true :=
  Or.inr (by decide +kernel)

def cell6929 : QuadraticCell :=
  ⟨48, ![2, 13, 18, 18, 29], ![30, 162, 222, 222, 354], 6544985/10^8, 202520426/10^8⟩
theorem cell6929_ok : cell6929.linearCheck = true ∨ cell6929.check = true :=
  Or.inl (by decide +kernel)

def cell6930 : QuadraticCell :=
  ⟨48, ![2, 13, 18, 19, 27], ![30, 162, 222, 234, 330], 6544985/10^8, 219897564/10^8⟩
theorem cell6930_ok : cell6930.linearCheck = true ∨ cell6930.check = true :=
  Or.inr (by decide +kernel)

def cell6931 : QuadraticCell :=
  ⟨48, ![2, 13, 18, 19, 28], ![30, 162, 222, 234, 342], 6544985/10^8, 207056696/10^8⟩
theorem cell6931_ok : cell6931.linearCheck = true ∨ cell6931.check = true :=
  Or.inl (by decide +kernel)

def cell6932 : QuadraticCell :=
  ⟨48, ![2, 13, 18, 19, 29], ![30, 162, 222, 234, 354], 6544985/10^8, 194721650/10^8⟩
theorem cell6932_ok : cell6932.linearCheck = true ∨ cell6932.check = true :=
  Or.inl (by decide +kernel)

def cell6933 : QuadraticCell :=
  ⟨48, ![2, 13, 19, 19, 27], ![30, 162, 234, 234, 330], 6544985/10^8, 213024920/10^8⟩
theorem cell6933_ok : cell6933.linearCheck = true ∨ cell6933.check = true :=
  Or.inr (by decide +kernel)

def cell6934 : QuadraticCell :=
  ⟨48, ![2, 13, 19, 19, 28], ![30, 162, 234, 234, 342], 6544985/10^8, 200070262/10^8⟩
theorem cell6934_ok : cell6934.linearCheck = true ∨ cell6934.check = true :=
  Or.inl (by decide +kernel)

def cell6935 : QuadraticCell :=
  ⟨48, ![2, 13, 19, 19, 29], ![30, 162, 234, 234, 354], 6544985/10^8, 187511932/10^8⟩
theorem cell6935_ok : cell6935.linearCheck = true ∨ cell6935.check = true :=
  Or.inl (by decide +kernel)

def cell6936 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 32, 40], ![30, 162, 390, 390, 486], 6544985/10^8, 194287319/10^8⟩
theorem cell6936_ok : cell6936.linearCheck = true ∨ cell6936.check = true :=
  Or.inl (by decide +kernel)

def cell6937 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 32, 41], ![30, 162, 390, 390, 498], 6544985/10^8, 196887740/10^8⟩
theorem cell6937_ok : cell6937.linearCheck = true ∨ cell6937.check = true :=
  Or.inl (by decide +kernel)

def cell6938 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 32, 42], ![30, 162, 390, 390, 510], 6544985/10^8, 198645058/10^8⟩
theorem cell6938_ok : cell6938.linearCheck = true ∨ cell6938.check = true :=
  Or.inl (by decide +kernel)

def cell6939 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 32, 43], ![30, 162, 390, 390, 522], 6544985/10^8, 199551749/10^8⟩
theorem cell6939_ok : cell6939.linearCheck = true ∨ cell6939.check = true :=
  Or.inl (by decide +kernel)

def cell6940 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 33, 40], ![30, 162, 390, 402, 486], 6544985/10^8, 206596559/10^8⟩
theorem cell6940_ok : cell6940.linearCheck = true ∨ cell6940.check = true :=
  Or.inl (by decide +kernel)

def cell6941 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 33, 41], ![30, 162, 390, 402, 498], 6544985/10^8, 209452765/10^8⟩
theorem cell6941_ok : cell6941.linearCheck = true ∨ cell6941.check = true :=
  Or.inl (by decide +kernel)

def cell6942 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 33, 42], ![30, 162, 390, 402, 510], 6544985/10^8, 211415454/10^8⟩
theorem cell6942_ok : cell6942.linearCheck = true ∨ cell6942.check = true :=
  Or.inl (by decide +kernel)

def cell6943 : QuadraticCell :=
  ⟨48, ![2, 13, 32, 33, 43], ![30, 162, 390, 402, 522], 6544985/10^8, 212476128/10^8⟩
theorem cell6943_ok : cell6943.linearCheck = true ∨ cell6943.check = true :=
  Or.inr (by decide +kernel)

def cell6944 : QuadraticCell :=
  ⟨48, ![2, 13, 33, 33, 40], ![30, 162, 402, 402, 486], 6544985/10^8, 218995251/10^8⟩
theorem cell6944_ok : cell6944.linearCheck = true ∨ cell6944.check = true :=
  Or.inr (by decide +kernel)

def cell6945 : QuadraticCell :=
  ⟨48, ![2, 13, 35, 35, 42], ![30, 162, 426, 426, 510], 6544985/10^8, 273142840/10^8⟩
theorem cell6945_ok : cell6945.linearCheck = true ∨ cell6945.check = true :=
  Or.inr (by decide +kernel)

def cell6946 : QuadraticCell :=
  ⟨48, ![2, 13, 35, 35, 43], ![30, 162, 426, 426, 522], 6544985/10^8, 275225925/10^8⟩
theorem cell6946_ok : cell6946.linearCheck = true ∨ cell6946.check = true :=
  Or.inr (by decide +kernel)

def cell6947 : QuadraticCell :=
  ⟨48, ![2, 13, 35, 35, 44], ![30, 162, 426, 426, 534], 6544985/10^8, 276221874/10^8⟩
theorem cell6947_ok : cell6947.linearCheck = true ∨ cell6947.check = true :=
  Or.inr (by decide +kernel)

def cell6948 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 20, 22], ![30, 174, 174, 246, 270], 6544985/10^8, 290977676/10^8⟩
theorem cell6948_ok : cell6948.linearCheck = true ∨ cell6948.check = true :=
  Or.inl (by decide +kernel)

def cell6949 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 20, 23], ![30, 174, 174, 246, 282], 6544985/10^8, 278632131/10^8⟩
theorem cell6949_ok : cell6949.linearCheck = true ∨ cell6949.check = true :=
  Or.inl (by decide +kernel)

def cell6950 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 21, 22], ![30, 174, 174, 258, 270], 6544985/10^8, 280211520/10^8⟩
theorem cell6950_ok : cell6950.linearCheck = true ∨ cell6950.check = true :=
  Or.inl (by decide +kernel)

def cell6951 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 40, 43], ![30, 174, 174, 486, 522], 6544985/10^8, 281566784/10^8⟩
theorem cell6951_ok : cell6951.linearCheck = true ∨ cell6951.check = true :=
  Or.inl (by decide +kernel)

def cell6952 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 41, 42], ![30, 174, 174, 498, 510], 6544985/10^8, 283180340/10^8⟩
theorem cell6952_ok : cell6952.linearCheck = true ∨ cell6952.check = true :=
  Or.inl (by decide +kernel)

def cell6953 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 41, 43], ![30, 174, 174, 498, 522], 6544985/10^8, 293862947/10^8⟩
theorem cell6953_ok : cell6953.linearCheck = true ∨ cell6953.check = true :=
  Or.inl (by decide +kernel)

def cell6954 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 42, 42], ![30, 174, 174, 510, 510], 6544985/10^8, 294741555/10^8⟩
theorem cell6954_ok : cell6954.linearCheck = true ∨ cell6954.check = true :=
  Or.inl (by decide +kernel)

def cell6955 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 42, 43], ![30, 174, 174, 510, 522], 6544985/10^8, 305575176/10^8⟩
theorem cell6955_ok : cell6955.linearCheck = true ∨ cell6955.check = true :=
  Or.inl (by decide +kernel)

def cell6956 : QuadraticCell :=
  ⟨48, ![2, 14, 14, 43, 43], ![30, 174, 174, 522, 522], 6544985/10^8, 316578581/10^8⟩
theorem cell6956_ok : cell6956.linearCheck = true ∨ cell6956.check = true :=
  Or.inl (by decide +kernel)

def cell6957 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 20, 22], ![30, 174, 186, 246, 270], 6544985/10^8, 288737868/10^8⟩
theorem cell6957_ok : cell6957.linearCheck = true ∨ cell6957.check = true :=
  Or.inl (by decide +kernel)

def cell6958 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 20, 23], ![30, 174, 186, 246, 282], 6544985/10^8, 276601727/10^8⟩
theorem cell6958_ok : cell6958.linearCheck = true ∨ cell6958.check = true :=
  Or.inr (by decide +kernel)

def cell6959 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 21, 22], ![30, 174, 186, 258, 270], 6544985/10^8, 278319997/10^8⟩
theorem cell6959_ok : cell6959.linearCheck = true ∨ cell6959.check = true :=
  Or.inl (by decide +kernel)

def cell6960 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 41, 43], ![30, 174, 186, 498, 522], 6544985/10^8, 280824595/10^8⟩
theorem cell6960_ok : cell6960.linearCheck = true ∨ cell6960.check = true :=
  Or.inl (by decide +kernel)

def cell6961 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 42, 42], ![30, 174, 186, 510, 510], 6544985/10^8, 281708729/10^8⟩
theorem cell6961_ok : cell6961.linearCheck = true ∨ cell6961.check = true :=
  Or.inl (by decide +kernel)

def cell6962 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 42, 43], ![30, 174, 186, 510, 522], 6544985/10^8, 292518467/10^8⟩
theorem cell6962_ok : cell6962.linearCheck = true ∨ cell6962.check = true :=
  Or.inl (by decide +kernel)

def cell6963 : QuadraticCell :=
  ⟨48, ![2, 14, 15, 43, 43], ![30, 174, 186, 522, 522], 6544985/10^8, 303507009/10^8⟩
theorem cell6963_ok : cell6963.linearCheck = true ∨ cell6963.check = true :=
  Or.inl (by decide +kernel)

def cell6964 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 18, 22], ![30, 174, 198, 222, 270], 6544985/10^8, 302769225/10^8⟩
theorem cell6964_ok : cell6964.linearCheck = true ∨ cell6964.check = true :=
  Or.inl (by decide +kernel)

def cell6965 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 18, 23], ![30, 174, 198, 222, 282], 6544985/10^8, 290523611/10^8⟩
theorem cell6965_ok : cell6965.linearCheck = true ∨ cell6965.check = true :=
  Or.inl (by decide +kernel)

def cell6966 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 19, 22], ![30, 174, 198, 234, 270], 6544985/10^8, 294557454/10^8⟩
theorem cell6966_ok : cell6966.linearCheck = true ∨ cell6966.check = true :=
  Or.inl (by decide +kernel)

def cell6967 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 19, 23], ![30, 174, 198, 234, 282], 6544985/10^8, 282480472/10^8⟩
theorem cell6967_ok : cell6967.linearCheck = true ∨ cell6967.check = true :=
  Or.inl (by decide +kernel)

def cell6968 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 20, 22], ![30, 174, 198, 246, 270], 6544985/10^8, 285391023/10^8⟩
theorem cell6968_ok : cell6968.linearCheck = true ∨ cell6968.check = true :=
  Or.inl (by decide +kernel)

def cell6969 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 20, 23], ![30, 174, 198, 246, 282], 6544985/10^8, 273487324/10^8⟩
theorem cell6969_ok : cell6969.linearCheck = true ∨ cell6969.check = true :=
  Or.inr (by decide +kernel)

def cell6970 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 21, 22], ![30, 174, 198, 258, 270], 6544985/10^8, 275339772/10^8⟩
theorem cell6970_ok : cell6970.linearCheck = true ∨ cell6970.check = true :=
  Or.inr (by decide +kernel)

def cell6971 : QuadraticCell :=
  ⟨48, ![2, 14, 16, 23, 25], ![30, 174, 198, 282, 306], 6544985/10^8, 216962621/10^8⟩
theorem cell6971_ok : cell6971.linearCheck = true ∨ cell6971.check = true :=
  Or.inr (by decide +kernel)

def cell6972 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 18, 22], ![30, 174, 210, 222, 270], 6544985/10^8, 297507631/10^8⟩
theorem cell6972_ok : cell6972.linearCheck = true ∨ cell6972.check = true :=
  Or.inl (by decide +kernel)

def cell6973 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 18, 23], ![30, 174, 210, 222, 282], 6544985/10^8, 285460210/10^8⟩
theorem cell6973_ok : cell6973.linearCheck = true ∨ cell6973.check = true :=
  Or.inl (by decide +kernel)

def cell6974 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 19, 22], ![30, 174, 210, 234, 270], 6544985/10^8, 289717493/10^8⟩
theorem cell6974_ok : cell6974.linearCheck = true ∨ cell6974.check = true :=
  Or.inl (by decide +kernel)

def cell6975 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 19, 23], ![30, 174, 210, 234, 282], 6544985/10^8, 277865661/10^8⟩
theorem cell6975_ok : cell6975.linearCheck = true ∨ cell6975.check = true :=
  Or.inl (by decide +kernel)

def cell6976 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 20, 22], ![30, 174, 210, 246, 270], 6544985/10^8, 280956091/10^8⟩
theorem cell6976_ok : cell6976.linearCheck = true ∨ cell6976.check = true :=
  Or.inl (by decide +kernel)

def cell6977 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 20, 23], ![30, 174, 210, 246, 282], 6544985/10^8, 269305740/10^8⟩
theorem cell6977_ok : cell6977.linearCheck = true ∨ cell6977.check = true :=
  Or.inr (by decide +kernel)

def cell6978 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 21, 22], ![30, 174, 210, 258, 270], 6544985/10^8, 271287002/10^8⟩
theorem cell6978_ok : cell6978.linearCheck = true ∨ cell6978.check = true :=
  Or.inr (by decide +kernel)

def cell6979 : QuadraticCell :=
  ⟨48, ![2, 14, 17, 23, 25], ![30, 174, 210, 282, 306], 6544985/10^8, 214458137/10^8⟩
theorem cell6979_ok : cell6979.linearCheck = true ∨ cell6979.check = true :=
  Or.inr (by decide +kernel)

def cell6980 : QuadraticCell :=
  ⟨48, ![2, 14, 32, 32, 42], ![30, 174, 390, 390, 510], 6544985/10^8, 190574849/10^8⟩
theorem cell6980_ok : cell6980.linearCheck = true ∨ cell6980.check = true :=
  Or.inl (by decide +kernel)

def cell6981 : QuadraticCell :=
  ⟨48, ![2, 14, 32, 32, 43], ![30, 174, 390, 390, 522], 6544985/10^8, 190809656/10^8⟩
theorem cell6981_ok : cell6981.linearCheck = true ∨ cell6981.check = true :=
  Or.inl (by decide +kernel)

def cell6982 : QuadraticCell :=
  ⟨48, ![2, 14, 32, 33, 42], ![30, 174, 390, 402, 510], 6544985/10^8, 203184444/10^8⟩
theorem cell6982_ok : cell6982.linearCheck = true ∨ cell6982.check = true :=
  Or.inl (by decide +kernel)

def cell6983 : QuadraticCell :=
  ⟨48, ![2, 14, 32, 33, 43], ![30, 174, 390, 402, 522], 6544985/10^8, 203622295/10^8⟩
theorem cell6983_ok : cell6983.linearCheck = true ∨ cell6983.check = true :=
  Or.inl (by decide +kernel)

def cell6984 : QuadraticCell :=
  ⟨48, ![2, 14, 32, 34, 42], ![30, 174, 390, 414, 510], 6544985/10^8, 215333786/10^8⟩
theorem cell6984_ok : cell6984.linearCheck = true ∨ cell6984.check = true :=
  Or.inr (by decide +kernel)

def cell6985 : QuadraticCell :=
  ⟨48, ![2, 14, 32, 34, 43], ![30, 174, 390, 414, 522], 6544985/10^8, 216050264/10^8⟩
theorem cell6985_ok : cell6985.linearCheck = true ∨ cell6985.check = true :=
  Or.inr (by decide +kernel)

def cell6986 : QuadraticCell :=
  ⟨48, ![2, 14, 33, 33, 42], ![30, 174, 402, 402, 510], 6544985/10^8, 215850108/10^8⟩
theorem cell6986_ok : cell6986.linearCheck = true ∨ cell6986.check = true :=
  Or.inr (by decide +kernel)

def cell6987 : QuadraticCell :=
  ⟨48, ![2, 14, 33, 33, 43], ![30, 174, 402, 402, 522], 6544985/10^8, 216466993/10^8⟩
theorem cell6987_ok : cell6987.linearCheck = true ∨ cell6987.check = true :=
  Or.inr (by decide +kernel)

def cell6988 : QuadraticCell :=
  ⟨48, ![2, 15, 15, 20, 22], ![30, 186, 186, 246, 270], 6544985/10^8, 287077186/10^8⟩
theorem cell6988_ok : cell6988.linearCheck = true ∨ cell6988.check = true :=
  Or.inl (by decide +kernel)

def cell6989 : QuadraticCell :=
  ⟨48, ![2, 15, 15, 20, 23], ![30, 186, 186, 246, 282], 6544985/10^8, 275178801/10^8⟩
theorem cell6989_ok : cell6989.linearCheck = true ∨ cell6989.check = true :=
  Or.inr (by decide +kernel)

def cell6990 : QuadraticCell :=
  ⟨48, ![2, 15, 15, 21, 22], ![30, 186, 186, 258, 270], 6544985/10^8, 277033843/10^8⟩
theorem cell6990_ok : cell6990.linearCheck = true ∨ cell6990.check = true :=
  Or.inr (by decide +kernel)

def cell6991 : QuadraticCell :=
  ⟨48, ![2, 15, 15, 42, 43], ![30, 186, 186, 510, 522], 6544985/10^8, 279463995/10^8⟩
theorem cell6991_ok : cell6991.linearCheck = true ∨ cell6991.check = true :=
  Or.inl (by decide +kernel)

def cell6992 : QuadraticCell :=
  ⟨48, ![2, 15, 15, 43, 43], ![30, 186, 186, 522, 522], 6544985/10^8, 290436253/10^8⟩
theorem cell6992_ok : cell6992.linearCheck = true ∨ cell6992.check = true :=
  Or.inl (by decide +kernel)

def cell6993 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 18, 22], ![30, 186, 198, 222, 270], 6544985/10^8, 300806228/10^8⟩
theorem cell6993_ok : cell6993.linearCheck = true ∨ cell6993.check = true :=
  Or.inl (by decide +kernel)

def cell6994 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 18, 23], ![30, 186, 198, 222, 282], 6544985/10^8, 288773708/10^8⟩
theorem cell6994_ok : cell6994.linearCheck = true ∨ cell6994.check = true :=
  Or.inl (by decide +kernel)

def cell6995 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 19, 22], ![30, 186, 198, 234, 270], 6544985/10^8, 293045450/10^8⟩
theorem cell6995_ok : cell6995.linearCheck = true ∨ cell6995.check = true :=
  Or.inl (by decide +kernel)

def cell6996 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 19, 23], ![30, 186, 198, 234, 282], 6544985/10^8, 281207863/10^8⟩
theorem cell6996_ok : cell6996.linearCheck = true ∨ cell6996.check = true :=
  Or.inl (by decide +kernel)

def cell6997 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 20, 22], ![30, 186, 198, 246, 270], 6544985/10^8, 284308052/10^8⟩
theorem cell6997_ok : cell6997.linearCheck = true ∨ cell6997.check = true :=
  Or.inl (by decide +kernel)

def cell6998 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 20, 23], ![30, 186, 198, 246, 282], 6544985/10^8, 272670958/10^8⟩
theorem cell6998_ok : cell6998.linearCheck = true ∨ cell6998.check = true :=
  Or.inr (by decide +kernel)

def cell6999 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 21, 22], ![30, 186, 198, 258, 270], 6544985/10^8, 274657965/10^8⟩
theorem cell6999_ok : cell6999.linearCheck = true ∨ cell6999.check = true :=
  Or.inr (by decide +kernel)

def cell7000 : QuadraticCell :=
  ⟨48, ![2, 15, 16, 23, 25], ![30, 186, 198, 282, 306], 6544985/10^8, 217871153/10^8⟩
theorem cell7000_ok : cell7000.linearCheck = true ∨ cell7000.check = true :=
  Or.inr (by decide +kernel)

def cell7001 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 18, 22], ![30, 186, 210, 222, 270], 6544985/10^8, 296068436/10^8⟩
theorem cell7001_ok : cell7001.linearCheck = true ∨ cell7001.check = true :=
  Or.inl (by decide +kernel)

def cell7002 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 18, 23], ![30, 186, 210, 222, 282], 6544985/10^8, 284261082/10^8⟩
theorem cell7002_ok : cell7002.linearCheck = true ∨ cell7002.check = true :=
  Or.inl (by decide +kernel)

def cell7003 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 19, 22], ![30, 186, 210, 234, 270], 6544985/10^8, 288753031/10^8⟩
theorem cell7003_ok : cell7003.linearCheck = true ∨ cell7003.check = true :=
  Or.inl (by decide +kernel)

def cell7004 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 19, 23], ![30, 186, 210, 234, 282], 6544985/10^8, 277168749/10^8⟩
theorem cell7004_ok : cell7004.linearCheck = true ∨ cell7004.check = true :=
  Or.inr (by decide +kernel)

def cell7005 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 20, 22], ![30, 186, 210, 246, 270], 6544985/10^8, 280445899/10^8⟩
theorem cell7005_ok : cell7005.linearCheck = true ∨ cell7005.check = true :=
  Or.inl (by decide +kernel)

def cell7006 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 20, 23], ![30, 186, 210, 246, 282], 6544985/10^8, 269091548/10^8⟩
theorem cell7006_ok : cell7006.linearCheck = true ∨ cell7006.check = true :=
  Or.inr (by decide +kernel)

def cell7007 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 21, 22], ![30, 186, 210, 258, 270], 6544985/10^8, 271205071/10^8⟩
theorem cell7007_ok : cell7007.linearCheck = true ∨ cell7007.check = true :=
  Or.inr (by decide +kernel)

def cell7008 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 23, 25], ![30, 186, 210, 282, 306], 6544985/10^8, 216143235/10^8⟩
theorem cell7008_ok : cell7008.linearCheck = true ∨ cell7008.check = true :=
  Or.inr (by decide +kernel)

def cell7009 : QuadraticCell :=
  ⟨48, ![2, 15, 17, 38, 44], ![30, 186, 210, 462, 534], 6544985/10^8, 214381918/10^8⟩
theorem cell7009_ok : cell7009.linearCheck = true ∨ cell7009.check = true :=
  Or.inr (by decide +kernel)

def cell7010 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 32, 42], ![30, 186, 390, 390, 510], 6544985/10^8, 184575178/10^8⟩
theorem cell7010_ok : cell7010.linearCheck = true ∨ cell7010.check = true :=
  Or.inl (by decide +kernel)

def cell7011 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 32, 43], ![30, 186, 390, 390, 522], 6544985/10^8, 184014101/10^8⟩
theorem cell7011_ok : cell7011.linearCheck = true ∨ cell7011.check = true :=
  Or.inl (by decide +kernel)

def cell7012 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 33, 42], ![30, 186, 390, 402, 510], 6544985/10^8, 196954731/10^8⟩
theorem cell7012_ok : cell7012.linearCheck = true ∨ cell7012.check = true :=
  Or.inl (by decide +kernel)

def cell7013 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 33, 43], ![30, 186, 390, 402, 522], 6544985/10^8, 196654336/10^8⟩
theorem cell7013_ok : cell7013.linearCheck = true ∨ cell7013.check = true :=
  Or.inl (by decide +kernel)

def cell7014 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 34, 42], ![30, 186, 390, 414, 510], 6544985/10^8, 208816659/10^8⟩
theorem cell7014_ok : cell7014.linearCheck = true ∨ cell7014.check = true :=
  Or.inl (by decide +kernel)

def cell7015 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 34, 43], ![30, 186, 390, 414, 522], 6544985/10^8, 208847110/10^8⟩
theorem cell7015_ok : cell7015.linearCheck = true ∨ cell7015.check = true :=
  Or.inl (by decide +kernel)

def cell7016 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 35, 42], ![30, 186, 390, 426, 510], 6544985/10^8, 220057569/10^8⟩
theorem cell7016_ok : cell7016.linearCheck = true ∨ cell7016.check = true :=
  Or.inr (by decide +kernel)

def cell7017 : QuadraticCell :=
  ⟨48, ![2, 15, 32, 35, 43], ![30, 186, 390, 426, 522], 6544985/10^8, 220474839/10^8⟩
theorem cell7017_ok : cell7017.linearCheck = true ∨ cell7017.check = true :=
  Or.inr (by decide +kernel)

def cell7018 : QuadraticCell :=
  ⟨48, ![2, 15, 33, 33, 42], ![30, 186, 402, 402, 510], 6544985/10^8, 209419533/10^8⟩
theorem cell7018_ok : cell7018.linearCheck = true ∨ cell7018.check = true :=
  Or.inl (by decide +kernel)

def cell7019 : QuadraticCell :=
  ⟨48, ![2, 15, 33, 33, 43], ![30, 186, 402, 402, 522], 6544985/10^8, 209348686/10^8⟩
theorem cell7019_ok : cell7019.linearCheck = true ∨ cell7019.check = true :=
  Or.inl (by decide +kernel)

def cell7020 : QuadraticCell :=
  ⟨48, ![2, 15, 33, 34, 42], ![30, 186, 402, 414, 510], 6544985/10^8, 221379877/10^8⟩
theorem cell7020_ok : cell7020.linearCheck = true ∨ cell7020.check = true :=
  Or.inr (by decide +kernel)

def cell7021 : QuadraticCell :=
  ⟨48, ![2, 15, 33, 34, 43], ![30, 186, 402, 414, 522], 6544985/10^8, 221608523/10^8⟩
theorem cell7021_ok : cell7021.linearCheck = true ∨ cell7021.check = true :=
  Or.inr (by decide +kernel)

def cell7022 : QuadraticCell :=
  ⟨48, ![2, 16, 16, 23, 25], ![30, 198, 198, 282, 306], 6544985/10^8, 217853094/10^8⟩
theorem cell7022_ok : cell7022.linearCheck = true ∨ cell7022.check = true :=
  Or.inr (by decide +kernel)

def cell7023 : QuadraticCell :=
  ⟨48, ![2, 16, 16, 24, 24], ![30, 198, 198, 294, 294], 6544985/10^8, 218658733/10^8⟩
theorem cell7023_ok : cell7023.linearCheck = true ∨ cell7023.check = true :=
  Or.inr (by decide +kernel)

def cell7024 : QuadraticCell :=
  ⟨48, ![2, 16, 16, 24, 25], ![30, 198, 198, 294, 306], 6544985/10^8, 206830772/10^8⟩
theorem cell7024_ok : cell7024.linearCheck = true ∨ cell7024.check = true :=
  Or.inl (by decide +kernel)

def cell7025 : QuadraticCell :=
  ⟨48, ![2, 16, 16, 25, 25], ![30, 198, 198, 306, 306], 6544985/10^8, 195162754/10^8⟩
theorem cell7025_ok : cell7025.linearCheck = true ∨ cell7025.check = true :=
  Or.inl (by decide +kernel)

def cell7026 : QuadraticCell :=
  ⟨48, ![2, 16, 17, 23, 25], ![30, 198, 210, 282, 306], 6544985/10^8, 216908523/10^8⟩
theorem cell7026_ok : cell7026.linearCheck = true ∨ cell7026.check = true :=
  Or.inr (by decide +kernel)

def cell7027 : QuadraticCell :=
  ⟨48, ![2, 16, 17, 24, 24], ![30, 198, 210, 294, 294], 6544985/10^8, 217803115/10^8⟩
theorem cell7027_ok : cell7027.linearCheck = true ∨ cell7027.check = true :=
  Or.inr (by decide +kernel)

def cell7028 : QuadraticCell :=
  ⟨48, ![2, 16, 17, 24, 25], ![30, 198, 210, 294, 306], 6544985/10^8, 206341044/10^8⟩
theorem cell7028_ok : cell7028.linearCheck = true ∨ cell7028.check = true :=
  Or.inl (by decide +kernel)

def cell7029 : QuadraticCell :=
  ⟨48, ![2, 16, 17, 25, 25], ![30, 198, 210, 306, 306], 6544985/10^8, 195082704/10^8⟩
theorem cell7029_ok : cell7029.linearCheck = true ∨ cell7029.check = true :=
  Or.inl (by decide +kernel)

def cell7030 : QuadraticCell :=
  ⟨48, ![2, 16, 17, 40, 42], ![30, 198, 210, 486, 510], 6544985/10^8, 208100737/10^8⟩
theorem cell7030_ok : cell7030.linearCheck = true ∨ cell7030.check = true :=
  Or.inl (by decide +kernel)

def cell7031 : QuadraticCell :=
  ⟨48, ![2, 16, 17, 40, 43], ![30, 198, 210, 486, 522], 6544985/10^8, 218137851/10^8⟩
theorem cell7031_ok : cell7031.linearCheck = true ∨ cell7031.check = true :=
  Or.inr (by decide +kernel)

def cell7032 : QuadraticCell :=
  ⟨48, ![2, 16, 18, 40, 42], ![30, 198, 222, 486, 510], 6544985/10^8, 197328667/10^8⟩
theorem cell7032_ok : cell7032.linearCheck = true ∨ cell7032.check = true :=
  Or.inl (by decide +kernel)

def cell7033 : QuadraticCell :=
  ⟨48, ![2, 16, 18, 40, 43], ![30, 198, 222, 486, 522], 6544985/10^8, 207068902/10^8⟩
theorem cell7033_ok : cell7033.linearCheck = true ∨ cell7033.check = true :=
  Or.inl (by decide +kernel)

def cell7034 : QuadraticCell :=
  ⟨48, ![2, 16, 18, 41, 42], ![30, 198, 222, 498, 510], 6544985/10^8, 208955750/10^8⟩
theorem cell7034_ok : cell7034.linearCheck = true ∨ cell7034.check = true :=
  Or.inl (by decide +kernel)

def cell7035 : QuadraticCell :=
  ⟨48, ![2, 16, 18, 41, 43], ![30, 198, 222, 498, 522], 6544985/10^8, 218933729/10^8⟩
theorem cell7035_ok : cell7035.linearCheck = true ∨ cell7035.check = true :=
  Or.inr (by decide +kernel)

def cell7036 : QuadraticCell :=
  ⟨48, ![2, 16, 18, 42, 42], ![30, 198, 222, 510, 510], 6544985/10^8, 219929755/10^8⟩
theorem cell7036_ok : cell7036.linearCheck = true ∨ cell7036.check = true :=
  Or.inr (by decide +kernel)

def cell7037 : QuadraticCell :=
  ⟨48, ![2, 16, 19, 40, 42], ![30, 198, 234, 486, 510], 6544985/10^8, 187994364/10^8⟩
theorem cell7037_ok : cell7037.linearCheck = true ∨ cell7037.check = true :=
  Or.inl (by decide +kernel)

def cell7038 : QuadraticCell :=
  ⟨48, ![2, 16, 19, 40, 43], ![30, 198, 234, 486, 522], 6544985/10^8, 197328667/10^8⟩
theorem cell7038_ok : cell7038.linearCheck = true ∨ cell7038.check = true :=
  Or.inl (by decide +kernel)

def cell7039 : QuadraticCell :=
  ⟨48, ![2, 16, 19, 41, 42], ![30, 198, 234, 498, 510], 6544985/10^8, 199336997/10^8⟩
theorem cell7039_ok : cell7039.linearCheck = true ∨ cell7039.check = true :=
  Or.inl (by decide +kernel)

def cell7040 : QuadraticCell :=
  ⟨48, ![2, 16, 19, 41, 43], ![30, 198, 234, 498, 522], 6544985/10^8, 208955750/10^8⟩
theorem cell7040_ok : cell7040.linearCheck = true ∨ cell7040.check = true :=
  Or.inl (by decide +kernel)

def cell7041 : QuadraticCell :=
  ⟨48, ![2, 16, 19, 42, 42], ![30, 198, 234, 510, 510], 6544985/10^8, 210006077/10^8⟩
theorem cell7041_ok : cell7041.linearCheck = true ∨ cell7041.check = true :=
  Or.inl (by decide +kernel)

def cell7042 : QuadraticCell :=
  ⟨48, ![2, 16, 19, 42, 43], ![30, 198, 234, 510, 522], 6544985/10^8, 219929755/10^8⟩
theorem cell7042_ok : cell7042.linearCheck = true ∨ cell7042.check = true :=
  Or.inr (by decide +kernel)

def cell7043 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 23, 25], ![30, 210, 210, 282, 306], 6544985/10^8, 216750662/10^8⟩
theorem cell7043_ok : cell7043.linearCheck = true ∨ cell7043.check = true :=
  Or.inr (by decide +kernel)

def cell7044 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 24, 24], ![30, 210, 210, 294, 294], 6544985/10^8, 217731389/10^8⟩
theorem cell7044_ok : cell7044.linearCheck = true ∨ cell7044.check = true :=
  Or.inr (by decide +kernel)

def cell7045 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 24, 25], ![30, 210, 210, 294, 306], 6544985/10^8, 206679680/10^8⟩
theorem cell7045_ok : cell7045.linearCheck = true ∨ cell7045.check = true :=
  Or.inl (by decide +kernel)

def cell7046 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 25, 25], ![30, 210, 210, 306, 306], 6544985/10^8, 195878094/10^8⟩
theorem cell7046_ok : cell7046.linearCheck = true ∨ cell7046.check = true :=
  Or.inl (by decide +kernel)

def cell7047 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 40, 42], ![30, 210, 210, 486, 510], 6544985/10^8, 196430501/10^8⟩
theorem cell7047_ok : cell7047.linearCheck = true ∨ cell7047.check = true :=
  Or.inl (by decide +kernel)

def cell7048 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 40, 43], ![30, 210, 210, 486, 522], 6544985/10^8, 206234338/10^8⟩
theorem cell7048_ok : cell7048.linearCheck = true ∨ cell7048.check = true :=
  Or.inl (by decide +kernel)

def cell7049 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 41, 42], ![30, 210, 210, 498, 510], 6544985/10^8, 208100737/10^8⟩
theorem cell7049_ok : cell7049.linearCheck = true ∨ cell7049.check = true :=
  Or.inl (by decide +kernel)

def cell7050 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 41, 43], ![30, 210, 210, 498, 522], 6544985/10^8, 218137851/10^8⟩
theorem cell7050_ok : cell7050.linearCheck = true ∨ cell7050.check = true :=
  Or.inr (by decide +kernel)

def cell7051 : QuadraticCell :=
  ⟨48, ![2, 17, 17, 42, 42], ![30, 210, 210, 510, 510], 6544985/10^8, 219124248/10^8⟩
theorem cell7051_ok : cell7051.linearCheck = true ∨ cell7051.check = true :=
  Or.inr (by decide +kernel)

def cell7052 : QuadraticCell :=
  ⟨48, ![2, 17, 18, 40, 42], ![30, 210, 222, 486, 510], 6544985/10^8, 185894879/10^8⟩
theorem cell7052_ok : cell7052.linearCheck = true ∨ cell7052.check = true :=
  Or.inl (by decide +kernel)

def cell7053 : QuadraticCell :=
  ⟨48, ![2, 17, 18, 40, 43], ![30, 210, 222, 486, 522], 6544985/10^8, 195359382/10^8⟩
theorem cell7053_ok : cell7053.linearCheck = true ∨ cell7053.check = true :=
  Or.inl (by decide +kernel)

def cell7054 : QuadraticCell :=
  ⟨48, ![2, 17, 18, 41, 42], ![30, 210, 222, 498, 510], 6544985/10^8, 197328667/10^8⟩
theorem cell7054_ok : cell7054.linearCheck = true ∨ cell7054.check = true :=
  Or.inl (by decide +kernel)

def cell7055 : QuadraticCell :=
  ⟨48, ![2, 17, 18, 41, 43], ![30, 210, 222, 498, 522], 6544985/10^8, 207068902/10^8⟩
theorem cell7055_ok : cell7055.linearCheck = true ∨ cell7055.check = true :=
  Or.inl (by decide +kernel)

def cell7056 : QuadraticCell :=
  ⟨48, ![2, 17, 18, 42, 42], ![30, 210, 222, 510, 510], 6544985/10^8, 208100737/10^8⟩
theorem cell7056_ok : cell7056.linearCheck = true ∨ cell7056.check = true :=
  Or.inl (by decide +kernel)

def cell7057 : QuadraticCell :=
  ⟨48, ![2, 17, 18, 42, 43], ![30, 210, 222, 510, 522], 6544985/10^8, 218137851/10^8⟩
theorem cell7057_ok : cell7057.linearCheck = true ∨ cell7057.check = true :=
  Or.inr (by decide +kernel)

def cell7058 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 40, 42], ![30, 210, 234, 486, 510], 6544985/10^8, 176891858/10^8⟩
theorem cell7058_ok : cell7058.linearCheck = true ∨ cell7058.check = true :=
  Or.inl (by decide +kernel)

def cell7059 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 40, 43], ![30, 210, 234, 486, 522], 6544985/10^8, 185894879/10^8⟩
theorem cell7059_ok : cell7059.linearCheck = true ∨ cell7059.check = true :=
  Or.inl (by decide +kernel)

def cell7060 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 41, 42], ![30, 210, 234, 498, 510], 6544985/10^8, 187994364/10^8⟩
theorem cell7060_ok : cell7060.linearCheck = true ∨ cell7060.check = true :=
  Or.inl (by decide +kernel)

def cell7061 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 41, 43], ![30, 210, 234, 498, 522], 6544985/10^8, 197328667/10^8⟩
theorem cell7061_ok : cell7061.linearCheck = true ∨ cell7061.check = true :=
  Or.inl (by decide +kernel)

def cell7062 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 42, 42], ![30, 210, 234, 510, 510], 6544985/10^8, 198418540/10^8⟩
theorem cell7062_ok : cell7062.linearCheck = true ∨ cell7062.check = true :=
  Or.inl (by decide +kernel)

def cell7063 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 42, 43], ![30, 210, 234, 510, 522], 6544985/10^8, 208100737/10^8⟩
theorem cell7063_ok : cell7063.linearCheck = true ∨ cell7063.check = true :=
  Or.inl (by decide +kernel)

def cell7064 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 42, 44], ![30, 210, 234, 510, 534], 6544985/10^8, 216985102/10^8⟩
theorem cell7064_ok : cell7064.linearCheck = true ∨ cell7064.check = true :=
  Or.inr (by decide +kernel)

def cell7065 : QuadraticCell :=
  ⟨48, ![2, 17, 19, 43, 43], ![30, 210, 234, 522, 522], 6544985/10^8, 218137851/10^8⟩
theorem cell7065_ok : cell7065.linearCheck = true ∨ cell7065.check = true :=
  Or.inr (by decide +kernel)

def cell7066 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 22, 25], ![30, 222, 222, 270, 306], 6544985/10^8, 223502256/10^8⟩
theorem cell7066_ok : cell7066.linearCheck = true ∨ cell7066.check = true :=
  Or.inr (by decide +kernel)

def cell7067 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 23, 25], ![30, 222, 222, 282, 306], 6544985/10^8, 215380469/10^8⟩
theorem cell7067_ok : cell7067.linearCheck = true ∨ cell7067.check = true :=
  Or.inr (by decide +kernel)

def cell7068 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 24, 24], ![30, 222, 222, 294, 294], 6544985/10^8, 216522893/10^8⟩
theorem cell7068_ok : cell7068.linearCheck = true ∨ cell7068.check = true :=
  Or.inr (by decide +kernel)

def cell7069 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 24, 25], ![30, 222, 222, 294, 306], 6544985/10^8, 206417874/10^8⟩
theorem cell7069_ok : cell7069.linearCheck = true ∨ cell7069.check = true :=
  Or.inl (by decide +kernel)

def cell7070 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 25, 25], ![30, 222, 222, 306, 306], 6544985/10^8, 196663977/10^8⟩
theorem cell7070_ok : cell7070.linearCheck = true ∨ cell7070.check = true :=
  Or.inl (by decide +kernel)

def cell7071 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 42, 42], ![30, 222, 222, 510, 510], 6544985/10^8, 197328667/10^8⟩
theorem cell7071_ok : cell7071.linearCheck = true ∨ cell7071.check = true :=
  Or.inl (by decide +kernel)

def cell7072 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 42, 43], ![30, 222, 222, 510, 522], 6544985/10^8, 207068902/10^8⟩
theorem cell7072_ok : cell7072.linearCheck = true ∨ cell7072.check = true :=
  Or.inl (by decide +kernel)

def cell7073 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 42, 44], ![30, 222, 222, 510, 534], 6544985/10^8, 216015927/10^8⟩
theorem cell7073_ok : cell7073.linearCheck = true ∨ cell7073.check = true :=
  Or.inr (by decide +kernel)

def cell7074 : QuadraticCell :=
  ⟨48, ![2, 18, 18, 43, 43], ![30, 222, 222, 522, 522], 6544985/10^8, 217160455/10^8⟩
theorem cell7074_ok : cell7074.linearCheck = true ∨ cell7074.check = true :=
  Or.inr (by decide +kernel)

def cell7075 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 22, 25], ![30, 222, 234, 270, 306], 6544985/10^8, 221671650/10^8⟩
theorem cell7075_ok : cell7075.linearCheck = true ∨ cell7075.check = true :=
  Or.inr (by decide +kernel)

def cell7076 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 23, 24], ![30, 222, 234, 282, 294], 6544985/10^8, 224145697/10^8⟩
theorem cell7076_ok : cell7076.linearCheck = true ∨ cell7076.check = true :=
  Or.inr (by decide +kernel)

def cell7077 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 23, 25], ![30, 222, 234, 282, 306], 6544985/10^8, 214173217/10^8⟩
theorem cell7077_ok : cell7077.linearCheck = true ∨ cell7077.check = true :=
  Or.inr (by decide +kernel)

def cell7078 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 24, 24], ![30, 222, 234, 294, 294], 6544985/10^8, 215390570/10^8⟩
theorem cell7078_ok : cell7078.linearCheck = true ∨ cell7078.check = true :=
  Or.inr (by decide +kernel)

def cell7079 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 24, 25], ![30, 222, 234, 294, 306], 6544985/10^8, 205818486/10^8⟩
theorem cell7079_ok : cell7079.linearCheck = true ∨ cell7079.check = true :=
  Or.inl (by decide +kernel)

def cell7080 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 25, 25], ![30, 222, 234, 306, 306], 6544985/10^8, 196650975/10^8⟩
theorem cell7080_ok : cell7080.linearCheck = true ∨ cell7080.check = true :=
  Or.inl (by decide +kernel)

def cell7081 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 42, 42], ![30, 222, 234, 510, 510], 6544985/10^8, 187994364/10^8⟩
theorem cell7081_ok : cell7081.linearCheck = true ∨ cell7081.check = true :=
  Or.inl (by decide +kernel)

def cell7082 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 42, 43], ![30, 222, 234, 510, 522], 6544985/10^8, 197328667/10^8⟩
theorem cell7082_ok : cell7082.linearCheck = true ∨ cell7082.check = true :=
  Or.inl (by decide +kernel)

def cell7083 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 42, 44], ![30, 222, 234, 510, 534], 6544985/10^8, 205875388/10^8⟩
theorem cell7083_ok : cell7083.linearCheck = true ∨ cell7083.check = true :=
  Or.inl (by decide +kernel)

def cell7084 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 43, 43], ![30, 222, 234, 522, 522], 6544985/10^8, 207068902/10^8⟩
theorem cell7084_ok : cell7084.linearCheck = true ∨ cell7084.check = true :=
  Or.inl (by decide +kernel)

def cell7085 : QuadraticCell :=
  ⟨48, ![2, 18, 19, 43, 44], ![30, 222, 234, 522, 534], 6544985/10^8, 216015927/10^8⟩
theorem cell7085_ok : cell7085.linearCheck = true ∨ cell7085.check = true :=
  Or.inr (by decide +kernel)

def cell7086 : QuadraticCell :=
  ⟨48, ![2, 18, 20, 22, 25], ![30, 222, 246, 270, 306], 6544985/10^8, 218903694/10^8⟩
theorem cell7086_ok : cell7086.linearCheck = true ∨ cell7086.check = true :=
  Or.inr (by decide +kernel)

def cell7087 : QuadraticCell :=
  ⟨48, ![2, 18, 20, 23, 24], ![30, 222, 246, 282, 294], 6544985/10^8, 221509519/10^8⟩
theorem cell7087_ok : cell7087.linearCheck = true ∨ cell7087.check = true :=
  Or.inr (by decide +kernel)

def cell7088 : QuadraticCell :=
  ⟨48, ![2, 18, 20, 23, 25], ![30, 222, 246, 282, 306], 6544985/10^8, 212053838/10^8⟩
theorem cell7088_ok : cell7088.linearCheck = true ∨ cell7088.check = true :=
  Or.inl (by decide +kernel)

def cell7089 : QuadraticCell :=
  ⟨48, ![2, 18, 20, 24, 24], ![30, 222, 246, 294, 294], 6544985/10^8, 213341581/10^8⟩
theorem cell7089_ok : cell7089.linearCheck = true ∨ cell7089.check = true :=
  Or.inr (by decide +kernel)

def cell7090 : QuadraticCell :=
  ⟨48, ![2, 18, 20, 24, 25], ![30, 222, 246, 294, 306], 6544985/10^8, 204338619/10^8⟩
theorem cell7090_ok : cell7090.linearCheck = true ∨ cell7090.check = true :=
  Or.inl (by decide +kernel)

def cell7091 : QuadraticCell :=
  ⟨48, ![2, 18, 20, 25, 25], ![30, 222, 246, 306, 306], 6544985/10^8, 195796114/10^8⟩
theorem cell7091_ok : cell7091.linearCheck = true ∨ cell7091.check = true :=
  Or.inl (by decide +kernel)

def cell7092 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 22, 24], ![30, 222, 258, 270, 294], 6544985/10^8, 224609589/10^8⟩
theorem cell7092_ok : cell7092.linearCheck = true ∨ cell7092.check = true :=
  Or.inr (by decide +kernel)

def cell7093 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 22, 25], ![30, 222, 258, 270, 306], 6544985/10^8, 215210698/10^8⟩
theorem cell7093_ok : cell7093.linearCheck = true ∨ cell7093.check = true :=
  Or.inr (by decide +kernel)

def cell7094 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 23, 24], ![30, 222, 258, 282, 294], 6544985/10^8, 217939145/10^8⟩
theorem cell7094_ok : cell7094.linearCheck = true ∨ cell7094.check = true :=
  Or.inr (by decide +kernel)

def cell7095 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 23, 25], ![30, 222, 258, 282, 306], 6544985/10^8, 209031559/10^8⟩
theorem cell7095_ok : cell7095.linearCheck = true ∨ cell7095.check = true :=
  Or.inl (by decide +kernel)

def cell7096 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 24, 24], ![30, 222, 258, 294, 294], 6544985/10^8, 210384863/10^8⟩
theorem cell7096_ok : cell7096.linearCheck = true ∨ cell7096.check = true :=
  Or.inl (by decide +kernel)

def cell7097 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 24, 25], ![30, 222, 258, 294, 306], 6544985/10^8, 201984629/10^8⟩
theorem cell7097_ok : cell7097.linearCheck = true ∨ cell7097.check = true :=
  Or.inl (by decide +kernel)

def cell7098 : QuadraticCell :=
  ⟨48, ![2, 18, 21, 25, 25], ![30, 222, 258, 306, 306], 6544985/10^8, 194103055/10^8⟩
theorem cell7098_ok : cell7098.linearCheck = true ∨ cell7098.check = true :=
  Or.inl (by decide +kernel)

def cell7099 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 22, 25], ![30, 234, 234, 270, 306], 6544985/10^8, 220602782/10^8⟩
theorem cell7099_ok : cell7099.linearCheck = true ∨ cell7099.check = true :=
  Or.inr (by decide +kernel)

def cell7100 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 23, 24], ![30, 234, 234, 282, 294], 6544985/10^8, 223210537/10^8⟩
theorem cell7100_ok : cell7100.linearCheck = true ∨ cell7100.check = true :=
  Or.inr (by decide +kernel)

def cell7101 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 23, 25], ![30, 234, 234, 282, 306], 6544985/10^8, 213761065/10^8⟩
theorem cell7101_ok : cell7101.linearCheck = true ∨ cell7101.check = true :=
  Or.inr (by decide +kernel)

def cell7102 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 24, 24], ![30, 234, 234, 294, 294], 6544985/10^8, 215049385/10^8⟩
theorem cell7102_ok : cell7102.linearCheck = true ∨ cell7102.check = true :=
  Or.inr (by decide +kernel)

def cell7103 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 24, 25], ![30, 234, 234, 294, 306], 6544985/10^8, 206049424/10^8⟩
theorem cell7103_ok : cell7103.linearCheck = true ∨ cell7103.check = true :=
  Or.inl (by decide +kernel)

def cell7104 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 25, 25], ![30, 234, 234, 306, 306], 6544985/10^8, 197506197/10^8⟩
theorem cell7104_ok : cell7104.linearCheck = true ∨ cell7104.check = true :=
  Or.inl (by decide +kernel)

def cell7105 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 42, 42], ![30, 234, 234, 510, 510], 6544985/10^8, 179129464/10^8⟩
theorem cell7105_ok : cell7105.linearCheck = true ∨ cell7105.check = true :=
  Or.inl (by decide +kernel)

def cell7106 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 42, 43], ![30, 234, 234, 510, 522], 6544985/10^8, 187994364/10^8⟩
theorem cell7106_ok : cell7106.linearCheck = true ∨ cell7106.check = true :=
  Or.inl (by decide +kernel)

def cell7107 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 42, 44], ![30, 234, 234, 510, 534], 6544985/10^8, 196083338/10^8⟩
theorem cell7107_ok : cell7107.linearCheck = true ∨ cell7107.check = true :=
  Or.inl (by decide +kernel)

def cell7108 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 43, 43], ![30, 234, 234, 522, 522], 6544985/10^8, 197328667/10^8⟩
theorem cell7108_ok : cell7108.linearCheck = true ∨ cell7108.check = true :=
  Or.inl (by decide +kernel)

def cell7109 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 43, 44], ![30, 234, 234, 522, 534], 6544985/10^8, 205875388/10^8⟩
theorem cell7109_ok : cell7109.linearCheck = true ∨ cell7109.check = true :=
  Or.inl (by decide +kernel)

def cell7110 : QuadraticCell :=
  ⟨48, ![2, 19, 19, 44, 44], ![30, 234, 234, 534, 534], 6544985/10^8, 214878927/10^8⟩
theorem cell7110_ok : cell7110.linearCheck = true ∨ cell7110.check = true :=
  Or.inr (by decide +kernel)

def cell7111 : QuadraticCell :=
  ⟨48, ![2, 19, 20, 22, 25], ![30, 234, 246, 270, 306], 6544985/10^8, 218598656/10^8⟩
theorem cell7111_ok : cell7111.linearCheck = true ∨ cell7111.check = true :=
  Or.inr (by decide +kernel)

def cell7112 : QuadraticCell :=
  ⟨48, ![2, 19, 20, 23, 24], ![30, 234, 246, 282, 294], 6544985/10^8, 221330963/10^8⟩
theorem cell7112_ok : cell7112.linearCheck = true ∨ cell7112.check = true :=
  Or.inr (by decide +kernel)

def cell7113 : QuadraticCell :=
  ⟨48, ![2, 19, 20, 23, 25], ![30, 234, 246, 282, 306], 6544985/10^8, 212437601/10^8⟩
theorem cell7113_ok : cell7113.linearCheck = true ∨ cell7113.check = true :=
  Or.inr (by decide +kernel)

def cell7114 : QuadraticCell :=
  ⟨48, ![2, 19, 20, 24, 24], ![30, 234, 246, 294, 294], 6544985/10^8, 213792068/10^8⟩
theorem cell7114_ok : cell7114.linearCheck = true ∨ cell7114.check = true :=
  Or.inr (by decide +kernel)

def cell7115 : QuadraticCell :=
  ⟨48, ![2, 19, 20, 24, 25], ![30, 234, 246, 294, 306], 6544985/10^8, 205398796/10^8⟩
theorem cell7115_ok : cell7115.linearCheck = true ∨ cell7115.check = true :=
  Or.inl (by decide +kernel)

def cell7116 : QuadraticCell :=
  ⟨48, ![2, 19, 20, 25, 25], ![30, 234, 246, 306, 306], 6544985/10^8, 197515791/10^8⟩
theorem cell7116_ok : cell7116.linearCheck = true ∨ cell7116.check = true :=
  Or.inl (by decide +kernel)

def cell7117 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 22, 24], ![30, 234, 258, 270, 294], 6544985/10^8, 224509648/10^8⟩
theorem cell7117_ok : cell7117.linearCheck = true ∨ cell7117.check = true :=
  Or.inr (by decide +kernel)

def cell7118 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 22, 25], ![30, 234, 258, 270, 306], 6544985/10^8, 215668113/10^8⟩
theorem cell7118_ok : cell7118.linearCheck = true ∨ cell7118.check = true :=
  Or.inr (by decide +kernel)

def cell7119 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 23, 24], ![30, 234, 258, 282, 294], 6544985/10^8, 218515318/10^8⟩
theorem cell7119_ok : cell7119.linearCheck = true ∨ cell7119.check = true :=
  Or.inr (by decide +kernel)

def cell7120 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 23, 25], ![30, 234, 258, 282, 306], 6544985/10^8, 210208568/10^8⟩
theorem cell7120_ok : cell7120.linearCheck = true ∨ cell7120.check = true :=
  Or.inl (by decide +kernel)

def cell7121 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 24, 24], ![30, 234, 258, 294, 294], 6544985/10^8, 211624086/10^8⟩
theorem cell7121_ok : cell7121.linearCheck = true ∨ cell7121.check = true :=
  Or.inl (by decide +kernel)

def cell7122 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 24, 25], ![30, 234, 258, 294, 306], 6544985/10^8, 203869393/10^8⟩
theorem cell7122_ok : cell7122.linearCheck = true ∨ cell7122.check = true :=
  Or.inl (by decide +kernel)

def cell7123 : QuadraticCell :=
  ⟨48, ![2, 19, 21, 25, 25], ![30, 234, 258, 306, 306], 6544985/10^8, 196679716/10^8⟩
theorem cell7123_ok : cell7123.linearCheck = true ∨ cell7123.check = true :=
  Or.inl (by decide +kernel)

def cell7124 : QuadraticCell :=
  ⟨48, ![2, 20, 20, 24, 24], ![30, 246, 246, 294, 294], 6544985/10^8, 213330879/10^8⟩
theorem cell7124_ok : cell7124.linearCheck = true ∨ cell7124.check = true :=
  Or.inr (by decide +kernel)

def cell7125 : QuadraticCell :=
  ⟨48, ![2, 20, 20, 24, 25], ![30, 246, 246, 294, 306], 6544985/10^8, 205580084/10^8⟩
theorem cell7125_ok : cell7125.linearCheck = true ∨ cell7125.check = true :=
  Or.inl (by decide +kernel)

def cell7126 : QuadraticCell :=
  ⟨48, ![2, 20, 20, 25, 25], ![30, 246, 246, 306, 306], 6544985/10^8, 198389726/10^8⟩
theorem cell7126_ok : cell7126.linearCheck = true ∨ cell7126.check = true :=
  Or.inl (by decide +kernel)

def cell7127 : QuadraticCell :=
  ⟨48, ![2, 20, 21, 24, 24], ![30, 246, 258, 294, 294], 6544985/10^8, 211960014/10^8⟩
theorem cell7127_ok : cell7127.linearCheck = true ∨ cell7127.check = true :=
  Or.inl (by decide +kernel)

def cell7128 : QuadraticCell :=
  ⟨48, ![2, 20, 21, 24, 25], ![30, 246, 258, 294, 306], 6544985/10^8, 204881705/10^8⟩
theorem cell7128_ok : cell7128.linearCheck = true ∨ cell7128.check = true :=
  Or.inl (by decide +kernel)

def cell7129 : QuadraticCell :=
  ⟨48, ![2, 20, 21, 25, 25], ![30, 246, 258, 306, 306], 6544985/10^8, 198414174/10^8⟩
theorem cell7129_ok : cell7129.linearCheck = true ∨ cell7129.check = true :=
  Or.inl (by decide +kernel)

def cell7130 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 32, 38], ![30, 246, 390, 390, 462], 6544985/10^8, 203602844/10^8⟩
theorem cell7130_ok : cell7130.linearCheck = true ∨ cell7130.check = true :=
  Or.inl (by decide +kernel)

def cell7131 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 32, 39], ![30, 246, 390, 390, 474], 6544985/10^8, 202046730/10^8⟩
theorem cell7131_ok : cell7131.linearCheck = true ∨ cell7131.check = true :=
  Or.inl (by decide +kernel)

def cell7132 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 32, 40], ![30, 246, 390, 390, 486], 6544985/10^8, 199625826/10^8⟩
theorem cell7132_ok : cell7132.linearCheck = true ∨ cell7132.check = true :=
  Or.inl (by decide +kernel)

def cell7133 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 32, 41], ![30, 246, 390, 390, 498], 6544985/10^8, 196350516/10^8⟩
theorem cell7133_ok : cell7133.linearCheck = true ∨ cell7133.check = true :=
  Or.inl (by decide +kernel)

def cell7134 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 33, 38], ![30, 246, 390, 402, 462], 6544985/10^8, 211615960/10^8⟩
theorem cell7134_ok : cell7134.linearCheck = true ∨ cell7134.check = true :=
  Or.inl (by decide +kernel)

def cell7135 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 33, 39], ![30, 246, 390, 402, 474], 6544985/10^8, 210694217/10^8⟩
theorem cell7135_ok : cell7135.linearCheck = true ∨ cell7135.check = true :=
  Or.inl (by decide +kernel)

def cell7136 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 33, 40], ![30, 246, 390, 402, 486], 6544985/10^8, 208873081/10^8⟩
theorem cell7136_ok : cell7136.linearCheck = true ∨ cell7136.check = true :=
  Or.inl (by decide +kernel)

def cell7137 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 33, 41], ![30, 246, 390, 402, 498], 6544985/10^8, 206160426/10^8⟩
theorem cell7137_ok : cell7137.linearCheck = true ∨ cell7137.check = true :=
  Or.inl (by decide +kernel)

def cell7138 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 34, 40], ![30, 246, 390, 414, 486], 6544985/10^8, 217303578/10^8⟩
theorem cell7138_ok : cell7138.linearCheck = true ∨ cell7138.check = true :=
  Or.inr (by decide +kernel)

def cell7139 : QuadraticCell :=
  ⟨48, ![2, 20, 32, 34, 41], ![30, 246, 390, 414, 498], 6544985/10^8, 215182071/10^8⟩
theorem cell7139_ok : cell7139.linearCheck = true ∨ cell7139.check = true :=
  Or.inr (by decide +kernel)

def cell7140 : QuadraticCell :=
  ⟨48, ![2, 20, 33, 33, 38], ![30, 246, 402, 402, 462], 6544985/10^8, 220115234/10^8⟩
theorem cell7140_ok : cell7140.linearCheck = true ∨ cell7140.check = true :=
  Or.inr (by decide +kernel)

def cell7141 : QuadraticCell :=
  ⟨48, ![2, 20, 33, 33, 39], ![30, 246, 402, 402, 474], 6544985/10^8, 219780415/10^8⟩
theorem cell7141_ok : cell7141.linearCheck = true ∨ cell7141.check = true :=
  Or.inr (by decide +kernel)

def cell7142 : QuadraticCell :=
  ⟨48, ![2, 20, 33, 33, 40], ![30, 246, 402, 402, 486], 6544985/10^8, 218512387/10^8⟩
theorem cell7142_ok : cell7142.linearCheck = true ∨ cell7142.check = true :=
  Or.inr (by decide +kernel)

def cell7143 : QuadraticCell :=
  ⟨48, ![2, 20, 33, 33, 41], ![30, 246, 402, 402, 498], 6544985/10^8, 216316719/10^8⟩
theorem cell7143_ok : cell7143.linearCheck = true ∨ cell7143.check = true :=
  Or.inr (by decide +kernel)

def cell7144 : QuadraticCell :=
  ⟨48, ![2, 21, 21, 24, 24], ![30, 258, 258, 294, 294], 6544985/10^8, 211391193/10^8⟩
theorem cell7144_ok : cell7144.linearCheck = true ∨ cell7144.check = true :=
  Or.inl (by decide +kernel)

def cell7145 : QuadraticCell :=
  ⟨48, ![2, 21, 21, 24, 25], ![30, 258, 258, 294, 306], 6544985/10^8, 205017221/10^8⟩
theorem cell7145_ok : cell7145.linearCheck = true ∨ cell7145.check = true :=
  Or.inl (by decide +kernel)

def cell7146 : QuadraticCell :=
  ⟨48, ![2, 21, 21, 25, 25], ![30, 258, 258, 306, 306], 6544985/10^8, 199298999/10^8⟩
theorem cell7146_ok : cell7146.linearCheck = true ∨ cell7146.check = true :=
  Or.inl (by decide +kernel)

def cell7147 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 32, 38], ![30, 258, 390, 390, 462], 6544985/10^8, 214280176/10^8⟩
theorem cell7147_ok : cell7147.linearCheck = true ∨ cell7147.check = true :=
  Or.inr (by decide +kernel)

def cell7148 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 32, 39], ![30, 258, 390, 390, 474], 6544985/10^8, 212232846/10^8⟩
theorem cell7148_ok : cell7148.linearCheck = true ∨ cell7148.check = true :=
  Or.inr (by decide +kernel)

def cell7149 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 32, 40], ![30, 258, 390, 390, 486], 6544985/10^8, 209281820/10^8⟩
theorem cell7149_ok : cell7149.linearCheck = true ∨ cell7149.check = true :=
  Or.inl (by decide +kernel)

def cell7150 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 32, 41], ![30, 258, 390, 390, 498], 6544985/10^8, 205439957/10^8⟩
theorem cell7150_ok : cell7150.linearCheck = true ∨ cell7150.check = true :=
  Or.inl (by decide +kernel)

def cell7151 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 33, 38], ![30, 258, 390, 402, 462], 6544985/10^8, 221908066/10^8⟩
theorem cell7151_ok : cell7151.linearCheck = true ∨ cell7151.check = true :=
  Or.inr (by decide +kernel)

def cell7152 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 33, 39], ![30, 258, 390, 402, 474], 6544985/10^8, 220481185/10^8⟩
theorem cell7152_ok : cell7152.linearCheck = true ∨ cell7152.check = true :=
  Or.inr (by decide +kernel)

def cell7153 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 33, 40], ![30, 258, 390, 402, 486], 6544985/10^8, 218120090/10^8⟩
theorem cell7153_ok : cell7153.linearCheck = true ∨ cell7153.check = true :=
  Or.inr (by decide +kernel)

def cell7154 : QuadraticCell :=
  ⟨48, ![2, 21, 32, 33, 41], ![30, 258, 390, 402, 498], 6544985/10^8, 214835221/10^8⟩
theorem cell7154_ok : cell7154.linearCheck = true ∨ cell7154.check = true :=
  Or.inr (by decide +kernel)

def cell7155 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 30, 36], ![30, 270, 366, 366, 438], 6544985/10^8, 200566977/10^8⟩
theorem cell7155_ok : cell7155.linearCheck = true ∨ cell7155.check = true :=
  Or.inl (by decide +kernel)

def cell7156 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 30, 37], ![30, 270, 366, 366, 450], 6544985/10^8, 197422419/10^8⟩
theorem cell7156_ok : cell7156.linearCheck = true ∨ cell7156.check = true :=
  Or.inl (by decide +kernel)

def cell7157 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 30, 38], ![30, 270, 366, 366, 462], 6544985/10^8, 193433011/10^8⟩
theorem cell7157_ok : cell7157.linearCheck = true ∨ cell7157.check = true :=
  Or.inl (by decide +kernel)

def cell7158 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 30, 39], ![30, 270, 366, 366, 474], 6544985/10^8, 188615871/10^8⟩
theorem cell7158_ok : cell7158.linearCheck = true ∨ cell7158.check = true :=
  Or.inl (by decide +kernel)

def cell7159 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 31, 36], ![30, 270, 366, 378, 438], 6544985/10^8, 207276535/10^8⟩
theorem cell7159_ok : cell7159.linearCheck = true ∨ cell7159.check = true :=
  Or.inl (by decide +kernel)

def cell7160 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 31, 37], ![30, 270, 366, 378, 450], 6544985/10^8, 204826847/10^8⟩
theorem cell7160_ok : cell7160.linearCheck = true ∨ cell7160.check = true :=
  Or.inl (by decide +kernel)

def cell7161 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 31, 38], ![30, 270, 366, 378, 462], 6544985/10^8, 201502052/10^8⟩
theorem cell7161_ok : cell7161.linearCheck = true ∨ cell7161.check = true :=
  Or.inl (by decide +kernel)

def cell7162 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 31, 39], ![30, 270, 366, 378, 474], 6544985/10^8, 197316489/10^8⟩
theorem cell7162_ok : cell7162.linearCheck = true ∨ cell7162.check = true :=
  Or.inl (by decide +kernel)

def cell7163 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 32, 36], ![30, 270, 366, 390, 438], 6544985/10^8, 213119443/10^8⟩
theorem cell7163_ok : cell7163.linearCheck = true ∨ cell7163.check = true :=
  Or.inr (by decide +kernel)

def cell7164 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 32, 37], ![30, 270, 366, 390, 450], 6544985/10^8, 211380846/10^8⟩
theorem cell7164_ok : cell7164.linearCheck = true ∨ cell7164.check = true :=
  Or.inl (by decide +kernel)

def cell7165 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 32, 38], ![30, 270, 366, 390, 462], 6544985/10^8, 208741174/10^8⟩
theorem cell7165_ok : cell7165.linearCheck = true ∨ cell7165.check = true :=
  Or.inl (by decide +kernel)

def cell7166 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 32, 39], ![30, 270, 366, 390, 474], 6544985/10^8, 205211888/10^8⟩
theorem cell7166_ok : cell7166.linearCheck = true ∨ cell7166.check = true :=
  Or.inl (by decide +kernel)

def cell7167 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 33, 36], ![30, 270, 366, 402, 438], 6544985/10^8, 218068999/10^8⟩
theorem cell7167_ok : cell7167.linearCheck = true ∨ cell7167.check = true :=
  Or.inr (by decide +kernel)

def cell7168 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 33, 37], ![30, 270, 366, 402, 450], 6544985/10^8, 217053938/10^8⟩
theorem cell7168_ok : cell7168.linearCheck = true ∨ cell7168.check = true :=
  Or.inr (by decide +kernel)

def cell7169 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 33, 38], ![30, 270, 366, 402, 462], 6544985/10^8, 215116056/10^8⟩
theorem cell7169_ok : cell7169.linearCheck = true ∨ cell7169.check = true :=
  Or.inr (by decide +kernel)

def cell7170 : QuadraticCell :=
  ⟨48, ![2, 22, 30, 33, 39], ![30, 270, 366, 402, 474], 6544985/10^8, 212263832/10^8⟩
theorem cell7170_ok : cell7170.linearCheck = true ∨ cell7170.check = true :=
  Or.inr (by decide +kernel)

def cell7171 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 31, 36], ![30, 270, 378, 378, 438], 6544985/10^8, 214574503/10^8⟩
theorem cell7171_ok : cell7171.linearCheck = true ∨ cell7171.check = true :=
  Or.inr (by decide +kernel)

def cell7172 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 31, 37], ![30, 270, 378, 378, 450], 6544985/10^8, 212778449/10^8⟩
theorem cell7172_ok : cell7172.linearCheck = true ∨ cell7172.check = true :=
  Or.inr (by decide +kernel)

def cell7173 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 31, 38], ![30, 270, 378, 378, 462], 6544985/10^8, 210076247/10^8⟩
theorem cell7173_ok : cell7173.linearCheck = true ∨ cell7173.check = true :=
  Or.inl (by decide +kernel)

def cell7174 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 31, 39], ![30, 270, 378, 378, 474], 6544985/10^8, 206479665/10^8⟩
theorem cell7174_ok : cell7174.linearCheck = true ∨ cell7174.check = true :=
  Or.inl (by decide +kernel)

def cell7175 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 32, 36], ![30, 270, 378, 390, 438], 6544985/10^8, 220992828/10^8⟩
theorem cell7175_ok : cell7175.linearCheck = true ∨ cell7175.check = true :=
  Or.inr (by decide +kernel)

def cell7176 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 32, 37], ![30, 270, 378, 390, 450], 6544985/10^8, 219867622/10^8⟩
theorem cell7176_ok : cell7176.linearCheck = true ∨ cell7176.check = true :=
  Or.inr (by decide +kernel)

def cell7177 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 32, 38], ![30, 270, 378, 390, 462], 6544985/10^8, 217809798/10^8⟩
theorem cell7177_ok : cell7177.linearCheck = true ∨ cell7177.check = true :=
  Or.inr (by decide +kernel)

def cell7178 : QuadraticCell :=
  ⟨48, ![2, 22, 31, 32, 39], ![30, 270, 378, 390, 474], 6544985/10^8, 214828425/10^8⟩
theorem cell7178_ok : cell7178.linearCheck = true ∨ cell7178.check = true :=
  Or.inr (by decide +kernel)

def cell7179 : QuadraticCell :=
  ⟨48, ![2, 22, 32, 32, 41], ![30, 270, 390, 390, 498], 6544985/10^8, 216009693/10^8⟩
theorem cell7179_ok : cell7179.linearCheck = true ∨ cell7179.check = true :=
  Or.inr (by decide +kernel)

def cell7180 : QuadraticCell :=
  ⟨48, ![2, 22, 35, 35, 38], ![30, 270, 426, 426, 462], 6544985/10^8, 268778439/10^8⟩
theorem cell7180_ok : cell7180.linearCheck = true ∨ cell7180.check = true :=
  Or.inr (by decide +kernel)

def cell7181 : QuadraticCell :=
  ⟨48, ![2, 22, 35, 35, 39], ![30, 270, 426, 426, 474], 6544985/10^8, 269777619/10^8⟩
theorem cell7181_ok : cell7181.linearCheck = true ∨ cell7181.check = true :=
  Or.inr (by decide +kernel)

def cell7182 : QuadraticCell :=
  ⟨48, ![2, 22, 35, 35, 40], ![30, 270, 426, 426, 486], 6544985/10^8, 269699206/10^8⟩
theorem cell7182_ok : cell7182.linearCheck = true ∨ cell7182.check = true :=
  Or.inr (by decide +kernel)

def cell7183 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 30, 36], ![30, 282, 366, 366, 438], 6544985/10^8, 213646603/10^8⟩
theorem cell7183_ok : cell7183.linearCheck = true ∨ cell7183.check = true :=
  Or.inr (by decide +kernel)

def cell7184 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 30, 37], ![30, 282, 366, 366, 450], 6544985/10^8, 210487056/10^8⟩
theorem cell7184_ok : cell7184.linearCheck = true ∨ cell7184.check = true :=
  Or.inl (by decide +kernel)

def cell7185 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 30, 38], ![30, 282, 366, 366, 462], 6544985/10^8, 206432950/10^8⟩
theorem cell7185_ok : cell7185.linearCheck = true ∨ cell7185.check = true :=
  Or.inl (by decide +kernel)

def cell7186 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 30, 39], ![30, 282, 366, 366, 474], 6544985/10^8, 201502052/10^8⟩
theorem cell7186_ok : cell7186.linearCheck = true ∨ cell7186.check = true :=
  Or.inl (by decide +kernel)

def cell7187 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 31, 36], ![30, 282, 366, 378, 438], 6544985/10^8, 220346145/10^8⟩
theorem cell7187_ok : cell7187.linearCheck = true ∨ cell7187.check = true :=
  Or.inr (by decide +kernel)

def cell7188 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 31, 37], ![30, 282, 366, 378, 450], 6544985/10^8, 217840146/10^8⟩
theorem cell7188_ok : cell7188.linearCheck = true ∨ cell7188.check = true :=
  Or.inr (by decide +kernel)

def cell7189 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 31, 38], ![30, 282, 366, 378, 462], 6544985/10^8, 214411783/10^8⟩
theorem cell7189_ok : cell7189.linearCheck = true ∨ cell7189.check = true :=
  Or.inr (by decide +kernel)

def cell7190 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 31, 39], ![30, 282, 366, 378, 474], 6544985/10^8, 210076247/10^8⟩
theorem cell7190_ok : cell7190.linearCheck = true ∨ cell7190.check = true :=
  Or.inl (by decide +kernel)

def cell7191 : QuadraticCell :=
  ⟨48, ![2, 23, 30, 32, 39], ![30, 282, 366, 390, 474], 6544985/10^8, 217809798/10^8⟩
theorem cell7191_ok : cell7191.linearCheck = true ∨ cell7191.check = true :=
  Or.inr (by decide +kernel)

def cell7192 : QuadraticCell :=
  ⟨48, ![2, 23, 31, 31, 39], ![30, 282, 378, 378, 474], 6544985/10^8, 219096298/10^8⟩
theorem cell7192_ok : cell7192.linearCheck = true ∨ cell7192.check = true :=
  Or.inr (by decide +kernel)

def cell7193 : QuadraticCell :=
  ⟨48, ![2, 23, 34, 35, 38], ![30, 282, 414, 426, 462], 6544985/10^8, 273226895/10^8⟩
theorem cell7193_ok : cell7193.linearCheck = true ∨ cell7193.check = true :=
  Or.inr (by decide +kernel)

def cell7194 : QuadraticCell :=
  ⟨48, ![2, 23, 34, 35, 39], ![30, 282, 414, 426, 474], 6544985/10^8, 273356158/10^8⟩
theorem cell7194_ok : cell7194.linearCheck = true ∨ cell7194.check = true :=
  Or.inr (by decide +kernel)

def cell7195 : QuadraticCell :=
  ⟨48, ![2, 23, 34, 35, 40], ![30, 282, 414, 426, 486], 6544985/10^8, 272399479/10^8⟩
theorem cell7195_ok : cell7195.linearCheck = true ∨ cell7195.check = true :=
  Or.inr (by decide +kernel)

def cell7196 : QuadraticCell :=
  ⟨48, ![2, 23, 34, 35, 41], ![30, 282, 414, 426, 498], 6544985/10^8, 270361851/10^8⟩
theorem cell7196_ok : cell7196.linearCheck = true ∨ cell7196.check = true :=
  Or.inr (by decide +kernel)

def cell7197 : QuadraticCell :=
  ⟨48, ![2, 23, 35, 35, 38], ![30, 282, 426, 426, 462], 6544985/10^8, 279840442/10^8⟩
theorem cell7197_ok : cell7197.linearCheck = true ∨ cell7197.check = true :=
  Or.inl (by decide +kernel)

def cell7198 : QuadraticCell :=
  ⟨48, ![2, 23, 35, 35, 39], ![30, 282, 426, 426, 474], 6544985/10^8, 280495427/10^8⟩
theorem cell7198_ok : cell7198.linearCheck = true ∨ cell7198.check = true :=
  Or.inl (by decide +kernel)

def cell7199 : QuadraticCell :=
  ⟨48, ![2, 23, 35, 35, 40], ![30, 282, 426, 426, 486], 6544985/10^8, 280048319/10^8⟩
theorem cell7199_ok : cell7199.linearCheck = true ∨ cell7199.check = true :=
  Or.inl (by decide +kernel)

def cell7200 : QuadraticCell :=
  ⟨48, ![2, 23, 35, 35, 41], ![30, 282, 426, 426, 498], 6544985/10^8, 278501511/10^8⟩
theorem cell7200_ok : cell7200.linearCheck = true ∨ cell7200.check = true :=
  Or.inl (by decide +kernel)

def cell7201 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 30, 30], ![30, 294, 318, 366, 366], 6544985/10^8, 204824951/10^8⟩
theorem cell7201_ok : cell7201.linearCheck = true ∨ cell7201.check = true :=
  Or.inl (by decide +kernel)

def cell7202 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 30, 31], ![30, 294, 318, 366, 378], 6544985/10^8, 204672329/10^8⟩
theorem cell7202_ok : cell7202.linearCheck = true ∨ cell7202.check = true :=
  Or.inl (by decide +kernel)

def cell7203 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 31, 31], ![30, 294, 318, 378, 378], 6544985/10^8, 205354497/10^8⟩
theorem cell7203_ok : cell7203.linearCheck = true ∨ cell7203.check = true :=
  Or.inl (by decide +kernel)

def cell7204 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 32, 32], ![30, 294, 318, 390, 390], 6544985/10^8, 205794252/10^8⟩
theorem cell7204_ok : cell7204.linearCheck = true ∨ cell7204.check = true :=
  Or.inl (by decide +kernel)

def cell7205 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 32, 33], ![30, 294, 318, 390, 402], 6544985/10^8, 205550054/10^8⟩
theorem cell7205_ok : cell7205.linearCheck = true ∨ cell7205.check = true :=
  Or.inl (by decide +kernel)

def cell7206 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 32, 34], ![30, 294, 318, 390, 414], 6544985/10^8, 204426365/10^8⟩
theorem cell7206_ok : cell7206.linearCheck = true ∨ cell7206.check = true :=
  Or.inl (by decide +kernel)

def cell7207 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 32, 35], ![30, 294, 318, 390, 426], 6544985/10^8, 202428011/10^8⟩
theorem cell7207_ok : cell7207.linearCheck = true ∨ cell7207.check = true :=
  Or.inl (by decide +kernel)

def cell7208 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 33, 33], ![30, 294, 318, 402, 402], 6544985/10^8, 206137286/10^8⟩
theorem cell7208_ok : cell7208.linearCheck = true ∨ cell7208.check = true :=
  Or.inl (by decide +kernel)

def cell7209 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 33, 34], ![30, 294, 318, 402, 414], 6544985/10^8, 205842592/10^8⟩
theorem cell7209_ok : cell7209.linearCheck = true ∨ cell7209.check = true :=
  Or.inl (by decide +kernel)

def cell7210 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 33, 35], ![30, 294, 318, 402, 426], 6544985/10^8, 204667239/10^8⟩
theorem cell7210_ok : cell7210.linearCheck = true ∨ cell7210.check = true :=
  Or.inl (by decide +kernel)

def cell7211 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 40, 42], ![30, 294, 318, 486, 510], 6544985/10^8, 203389783/10^8⟩
theorem cell7211_ok : cell7211.linearCheck = true ∨ cell7211.check = true :=
  Or.inl (by decide +kernel)

def cell7212 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 40, 43], ![30, 294, 318, 486, 522], 6544985/10^8, 200982940/10^8⟩
theorem cell7212_ok : cell7212.linearCheck = true ∨ cell7212.check = true :=
  Or.inl (by decide +kernel)

def cell7213 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 41, 42], ![30, 294, 318, 498, 510], 6544985/10^8, 204396839/10^8⟩
theorem cell7213_ok : cell7213.linearCheck = true ∨ cell7213.check = true :=
  Or.inl (by decide +kernel)

def cell7214 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 41, 43], ![30, 294, 318, 498, 522], 6544985/10^8, 202818519/10^8⟩
theorem cell7214_ok : cell7214.linearCheck = true ∨ cell7214.check = true :=
  Or.inl (by decide +kernel)

def cell7215 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 42, 42], ![30, 294, 318, 510, 510], 6544985/10^8, 204529077/10^8⟩
theorem cell7215_ok : cell7215.linearCheck = true ∨ cell7215.check = true :=
  Or.inl (by decide +kernel)

def cell7216 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 42, 43], ![30, 294, 318, 510, 522], 6544985/10^8, 203785930/10^8⟩
theorem cell7216_ok : cell7216.linearCheck = true ∨ cell7216.check = true :=
  Or.inl (by decide +kernel)

def cell7217 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 42, 44], ![30, 294, 318, 510, 534], 6544985/10^8, 202170586/10^8⟩
theorem cell7217_ok : cell7217.linearCheck = true ∨ cell7217.check = true :=
  Or.inl (by decide +kernel)

def cell7218 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 43, 43], ![30, 294, 318, 522, 522], 6544985/10^8, 203881025/10^8⟩
theorem cell7218_ok : cell7218.linearCheck = true ∨ cell7218.check = true :=
  Or.inl (by decide +kernel)

def cell7219 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 43, 44], ![30, 294, 318, 522, 534], 6544985/10^8, 203103400/10^8⟩
theorem cell7219_ok : cell7219.linearCheck = true ∨ cell7219.check = true :=
  Or.inl (by decide +kernel)

def cell7220 : QuadraticCell :=
  ⟨48, ![2, 24, 26, 44, 44], ![30, 294, 318, 534, 534], 6544985/10^8, 203166718/10^8⟩
theorem cell7220_ok : cell7220.linearCheck = true ∨ cell7220.check = true :=
  Or.inl (by decide +kernel)

def cell7221 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 30, 30], ![30, 294, 330, 366, 366], 6544985/10^8, 211184162/10^8⟩
theorem cell7221_ok : cell7221.linearCheck = true ∨ cell7221.check = true :=
  Or.inl (by decide +kernel)

def cell7222 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 30, 31], ![30, 294, 330, 366, 378], 6544985/10^8, 211737126/10^8⟩
theorem cell7222_ok : cell7222.linearCheck = true ∨ cell7222.check = true :=
  Or.inl (by decide +kernel)

def cell7223 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 31, 31], ![30, 294, 330, 378, 378], 6544985/10^8, 213093116/10^8⟩
theorem cell7223_ok : cell7223.linearCheck = true ∨ cell7223.check = true :=
  Or.inr (by decide +kernel)

def cell7224 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 32, 32], ![30, 294, 330, 390, 390], 6544985/10^8, 214784685/10^8⟩
theorem cell7224_ok : cell7224.linearCheck = true ∨ cell7224.check = true :=
  Or.inr (by decide +kernel)

def cell7225 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 32, 33], ![30, 294, 330, 390, 402], 6544985/10^8, 215113893/10^8⟩
theorem cell7225_ok : cell7225.linearCheck = true ∨ cell7225.check = true :=
  Or.inr (by decide +kernel)

def cell7226 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 32, 34], ![30, 294, 330, 390, 414], 6544985/10^8, 214526509/10^8⟩
theorem cell7226_ok : cell7226.linearCheck = true ∨ cell7226.check = true :=
  Or.inr (by decide +kernel)

def cell7227 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 32, 35], ![30, 294, 330, 390, 426], 6544985/10^8, 213025085/10^8⟩
theorem cell7227_ok : cell7227.linearCheck = true ∨ cell7227.check = true :=
  Or.inr (by decide +kernel)

def cell7228 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 33, 33], ![30, 294, 330, 402, 402], 6544985/10^8, 216235333/10^8⟩
theorem cell7228_ok : cell7228.linearCheck = true ∨ cell7228.check = true :=
  Or.inr (by decide +kernel)

def cell7229 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 33, 34], ![30, 294, 330, 402, 414], 6544985/10^8, 216436210/10^8⟩
theorem cell7229_ok : cell7229.linearCheck = true ∨ cell7229.check = true :=
  Or.inr (by decide +kernel)

def cell7230 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 33, 35], ![30, 294, 330, 402, 426], 6544985/10^8, 215715650/10^8⟩
theorem cell7230_ok : cell7230.linearCheck = true ∨ cell7230.check = true :=
  Or.inr (by decide +kernel)

def cell7231 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 40, 42], ![30, 294, 330, 486, 510], 6544985/10^8, 215895615/10^8⟩
theorem cell7231_ok : cell7231.linearCheck = true ∨ cell7231.check = true :=
  Or.inr (by decide +kernel)

def cell7232 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 40, 43], ![30, 294, 330, 486, 522], 6544985/10^8, 213228874/10^8⟩
theorem cell7232_ok : cell7232.linearCheck = true ∨ cell7232.check = true :=
  Or.inr (by decide +kernel)

def cell7233 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 41, 42], ![30, 294, 330, 498, 510], 6544985/10^8, 216640281/10^8⟩
theorem cell7233_ok : cell7233.linearCheck = true ∨ cell7233.check = true :=
  Or.inr (by decide +kernel)

def cell7234 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 41, 43], ![30, 294, 330, 498, 522], 6544985/10^8, 214753795/10^8⟩
theorem cell7234_ok : cell7234.linearCheck = true ∨ cell7234.check = true :=
  Or.inr (by decide +kernel)

def cell7235 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 42, 42], ![30, 294, 330, 510, 510], 6544985/10^8, 216462770/10^8⟩
theorem cell7235_ok : cell7235.linearCheck = true ∨ cell7235.check = true :=
  Or.inr (by decide +kernel)

def cell7236 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 42, 43], ![30, 294, 330, 510, 522], 6544985/10^8, 215363854/10^8⟩
theorem cell7236_ok : cell7236.linearCheck = true ∨ cell7236.check = true :=
  Or.inr (by decide +kernel)

def cell7237 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 42, 44], ![30, 294, 330, 510, 534], 6544985/10^8, 213348327/10^8⟩
theorem cell7237_ok : cell7237.linearCheck = true ∨ cell7237.check = true :=
  Or.inr (by decide +kernel)

def cell7238 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 43, 43], ![30, 294, 330, 522, 522], 6544985/10^8, 215056398/10^8⟩
theorem cell7238_ok : cell7238.linearCheck = true ∨ cell7238.check = true :=
  Or.inr (by decide +kernel)

def cell7239 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 43, 44], ![30, 294, 330, 522, 534], 6544985/10^8, 213832765/10^8⟩
theorem cell7239_ok : cell7239.linearCheck = true ∨ cell7239.check = true :=
  Or.inr (by decide +kernel)

def cell7240 : QuadraticCell :=
  ⟨48, ![2, 24, 27, 44, 44], ![30, 294, 330, 534, 534], 6544985/10^8, 213405375/10^8⟩
theorem cell7240_ok : cell7240.linearCheck = true ∨ cell7240.check = true :=
  Or.inr (by decide +kernel)

def cell7241 : QuadraticCell :=
  ⟨48, ![2, 24, 32, 35, 36], ![30, 294, 390, 426, 438], 6544985/10^8, 268481784/10^8⟩
theorem cell7241_ok : cell7241.linearCheck = true ∨ cell7241.check = true :=
  Or.inr (by decide +kernel)

def cell7242 : QuadraticCell :=
  ⟨48, ![2, 24, 32, 35, 37], ![30, 294, 390, 426, 450], 6544985/10^8, 269569515/10^8⟩
theorem cell7242_ok : cell7242.linearCheck = true ∨ cell7242.check = true :=
  Or.inr (by decide +kernel)

def cell7243 : QuadraticCell :=
  ⟨48, ![2, 24, 32, 35, 38], ![30, 294, 390, 426, 462], 6544985/10^8, 269580259/10^8⟩
theorem cell7243_ok : cell7243.linearCheck = true ∨ cell7243.check = true :=
  Or.inr (by decide +kernel)

def cell7244 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 34, 36], ![30, 294, 402, 414, 438], 6544985/10^8, 271558132/10^8⟩
theorem cell7244_ok : cell7244.linearCheck = true ∨ cell7244.check = true :=
  Or.inr (by decide +kernel)

def cell7245 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 34, 37], ![30, 294, 402, 414, 450], 6544985/10^8, 272570885/10^8⟩
theorem cell7245_ok : cell7245.linearCheck = true ∨ cell7245.check = true :=
  Or.inr (by decide +kernel)

def cell7246 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 34, 38], ![30, 294, 402, 414, 462], 6544985/10^8, 272499566/10^8⟩
theorem cell7246_ok : cell7246.linearCheck = true ∨ cell7246.check = true :=
  Or.inr (by decide +kernel)

def cell7247 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 34, 39], ![30, 294, 402, 414, 474], 6544985/10^8, 271344544/10^8⟩
theorem cell7247_ok : cell7247.linearCheck = true ∨ cell7247.check = true :=
  Or.inr (by decide +kernel)

def cell7248 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 35, 36], ![30, 294, 402, 426, 438], 6544985/10^8, 275894974/10^8⟩
theorem cell7248_ok : cell7248.linearCheck = true ∨ cell7248.check = true :=
  Or.inr (by decide +kernel)

def cell7249 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 35, 37], ![30, 294, 402, 426, 450], 6544985/10^8, 277488109/10^8⟩
theorem cell7249_ok : cell7249.linearCheck = true ∨ cell7249.check = true :=
  Or.inr (by decide +kernel)

def cell7250 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 35, 38], ![30, 294, 402, 426, 462], 6544985/10^8, 277987290/10^8⟩
theorem cell7250_ok : cell7250.linearCheck = true ∨ cell7250.check = true :=
  Or.inl (by decide +kernel)

def cell7251 : QuadraticCell :=
  ⟨48, ![2, 24, 33, 35, 39], ![30, 294, 402, 426, 474], 6544985/10^8, 277389870/10^8⟩
theorem cell7251_ok : cell7251.linearCheck = true ∨ cell7251.check = true :=
  Or.inr (by decide +kernel)

def cell7252 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 34, 38], ![30, 294, 414, 414, 462], 6544985/10^8, 279473579/10^8⟩
theorem cell7252_ok : cell7252.linearCheck = true ∨ cell7252.check = true :=
  Or.inl (by decide +kernel)

def cell7253 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 34, 39], ![30, 294, 414, 414, 474], 6544985/10^8, 278834753/10^8⟩
theorem cell7253_ok : cell7253.linearCheck = true ∨ cell7253.check = true :=
  Or.inl (by decide +kernel)

def cell7254 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 34, 40], ![30, 294, 414, 414, 486], 6544985/10^8, 277099465/10^8⟩
theorem cell7254_ok : cell7254.linearCheck = true ∨ cell7254.check = true :=
  Or.inr (by decide +kernel)

def cell7255 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 34, 41], ![30, 294, 414, 414, 498], 6544985/10^8, 274276996/10^8⟩
theorem cell7255_ok : cell7255.linearCheck = true ∨ cell7255.check = true :=
  Or.inr (by decide +kernel)

def cell7256 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 35, 38], ![30, 294, 414, 426, 462], 6544985/10^8, 285421932/10^8⟩
theorem cell7256_ok : cell7256.linearCheck = true ∨ cell7256.check = true :=
  Or.inl (by decide +kernel)

def cell7257 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 35, 39], ![30, 294, 414, 426, 474], 6544985/10^8, 285316273/10^8⟩
theorem cell7257_ok : cell7257.linearCheck = true ∨ cell7257.check = true :=
  Or.inl (by decide +kernel)

def cell7258 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 35, 40], ![30, 294, 414, 426, 486], 6544985/10^8, 284098856/10^8⟩
theorem cell7258_ok : cell7258.linearCheck = true ∨ cell7258.check = true :=
  Or.inl (by decide +kernel)

def cell7259 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 35, 41], ![30, 294, 414, 426, 498], 6544985/10^8, 281776317/10^8⟩
theorem cell7259_ok : cell7259.linearCheck = true ∨ cell7259.check = true :=
  Or.inl (by decide +kernel)

def cell7260 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 36, 38], ![30, 294, 414, 438, 462], 6544985/10^8, 290308652/10^8⟩
theorem cell7260_ok : cell7260.linearCheck = true ∨ cell7260.check = true :=
  Or.inl (by decide +kernel)

def cell7261 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 36, 39], ![30, 294, 414, 438, 474], 6544985/10^8, 290748975/10^8⟩
theorem cell7261_ok : cell7261.linearCheck = true ∨ cell7261.check = true :=
  Or.inl (by decide +kernel)

def cell7262 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 36, 40], ![30, 294, 414, 438, 486], 6544985/10^8, 290065698/10^8⟩
theorem cell7262_ok : cell7262.linearCheck = true ∨ cell7262.check = true :=
  Or.inl (by decide +kernel)

def cell7263 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 36, 41], ![30, 294, 414, 438, 498], 6544985/10^8, 288262610/10^8⟩
theorem cell7263_ok : cell7263.linearCheck = true ∨ cell7263.check = true :=
  Or.inl (by decide +kernel)

def cell7264 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 37, 38], ![30, 294, 414, 450, 462], 6544985/10^8, 294104821/10^8⟩
theorem cell7264_ok : cell7264.linearCheck = true ∨ cell7264.check = true :=
  Or.inl (by decide +kernel)

def cell7265 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 37, 39], ![30, 294, 414, 450, 474], 6544985/10^8, 295100057/10^8⟩
theorem cell7265_ok : cell7265.linearCheck = true ∨ cell7265.check = true :=
  Or.inl (by decide +kernel)

def cell7266 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 37, 40], ![30, 294, 414, 450, 486], 6544985/10^8, 294963291/10^8⟩
theorem cell7266_ok : cell7266.linearCheck = true ∨ cell7266.check = true :=
  Or.inl (by decide +kernel)

def cell7267 : QuadraticCell :=
  ⟨48, ![2, 24, 34, 37, 41], ![30, 294, 414, 450, 498], 6544985/10^8, 293695293/10^8⟩
theorem cell7267_ok : cell7267.linearCheck = true ∨ cell7267.check = true :=
  Or.inl (by decide +kernel)

def cell7268 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 35, 38], ![30, 294, 426, 426, 462], 6544985/10^8, 291835711/10^8⟩
theorem cell7268_ok : cell7268.linearCheck = true ∨ cell7268.check = true :=
  Or.inl (by decide +kernel)

def cell7269 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 35, 39], ![30, 294, 426, 426, 474], 6544985/10^8, 292239863/10^8⟩
theorem cell7269_ok : cell7269.linearCheck = true ∨ cell7269.check = true :=
  Or.inl (by decide +kernel)

def cell7270 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 35, 40], ![30, 294, 426, 426, 486], 6544985/10^8, 291517429/10^8⟩
theorem cell7270_ok : cell7270.linearCheck = true ∨ cell7270.check = true :=
  Or.inl (by decide +kernel)

def cell7271 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 35, 41], ![30, 294, 426, 426, 498], 6544985/10^8, 289672437/10^8⟩
theorem cell7271_ok : cell7271.linearCheck = true ∨ cell7271.check = true :=
  Or.inl (by decide +kernel)

def cell7272 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 36, 38], ![30, 294, 426, 438, 462], 6544985/10^8, 297188147/10^8⟩
theorem cell7272_ok : cell7272.linearCheck = true ∨ cell7272.check = true :=
  Or.inl (by decide +kernel)

def cell7273 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 36, 39], ![30, 294, 426, 438, 474], 6544985/10^8, 298115760/10^8⟩
theorem cell7273_ok : cell7273.linearCheck = true ∨ cell7273.check = true :=
  Or.inl (by decide +kernel)

def cell7274 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 36, 40], ![30, 294, 426, 438, 486], 6544985/10^8, 297905420/10^8⟩
theorem cell7274_ok : cell7274.linearCheck = true ∨ cell7274.check = true :=
  Or.inl (by decide +kernel)

def cell7275 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 36, 41], ![30, 294, 426, 438, 498], 6544985/10^8, 296558322/10^8⟩
theorem cell7275_ok : cell7275.linearCheck = true ∨ cell7275.check = true :=
  Or.inl (by decide +kernel)

def cell7276 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 37, 38], ![30, 294, 426, 450, 462], 6544985/10^8, 301446300/10^8⟩
theorem cell7276_ok : cell7276.linearCheck = true ∨ cell7276.check = true :=
  Or.inl (by decide +kernel)

def cell7277 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 37, 39], ![30, 294, 426, 450, 474], 6544985/10^8, 302906964/10^8⟩
theorem cell7277_ok : cell7277.linearCheck = true ∨ cell7277.check = true :=
  Or.inl (by decide +kernel)

def cell7278 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 37, 40], ![30, 294, 426, 450, 486], 6544985/10^8, 303221731/10^8⟩
theorem cell7278_ok : cell7278.linearCheck = true ∨ cell7278.check = true :=
  Or.inl (by decide +kernel)

def cell7279 : QuadraticCell :=
  ⟨48, ![2, 24, 35, 37, 41], ![30, 294, 426, 450, 498], 6544985/10^8, 302388783/10^8⟩
theorem cell7279_ok : cell7279.linearCheck = true ∨ cell7279.check = true :=
  Or.inl (by decide +kernel)

def cell7280 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 30, 30], ![30, 306, 318, 366, 366], 6544985/10^8, 213879863/10^8⟩
theorem cell7280_ok : cell7280.linearCheck = true ∨ cell7280.check = true :=
  Or.inr (by decide +kernel)

def cell7281 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 30, 31], ![30, 306, 318, 366, 378], 6544985/10^8, 214299028/10^8⟩
theorem cell7281_ok : cell7281.linearCheck = true ∨ cell7281.check = true :=
  Or.inr (by decide +kernel)

def cell7282 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 31, 31], ![30, 306, 318, 378, 378], 6544985/10^8, 215512775/10^8⟩
theorem cell7282_ok : cell7282.linearCheck = true ∨ cell7282.check = true :=
  Or.inr (by decide +kernel)

def cell7283 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 32, 32], ![30, 306, 318, 390, 390], 6544985/10^8, 216894453/10^8⟩
theorem cell7283_ok : cell7283.linearCheck = true ∨ cell7283.check = true :=
  Or.inr (by decide +kernel)

def cell7284 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 32, 33], ![30, 306, 318, 390, 402], 6544985/10^8, 217057267/10^8⟩
theorem cell7284_ok : cell7284.linearCheck = true ∨ cell7284.check = true :=
  Or.inr (by decide +kernel)

def cell7285 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 32, 34], ![30, 306, 318, 390, 414], 6544985/10^8, 216296389/10^8⟩
theorem cell7285_ok : cell7285.linearCheck = true ∨ cell7285.check = true :=
  Or.inr (by decide +kernel)

def cell7286 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 32, 35], ![30, 306, 318, 390, 426], 6544985/10^8, 214615139/10^8⟩
theorem cell7286_ok : cell7286.linearCheck = true ∨ cell7286.check = true :=
  Or.inr (by decide +kernel)

def cell7287 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 33, 33], ![30, 306, 318, 402, 402], 6544985/10^8, 218006229/10^8⟩
theorem cell7287_ok : cell7287.linearCheck = true ∨ cell7287.check = true :=
  Or.inr (by decide +kernel)

def cell7288 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 33, 34], ![30, 306, 318, 402, 414], 6544985/10^8, 218028128/10^8⟩
theorem cell7288_ok : cell7288.linearCheck = true ∨ cell7288.check = true :=
  Or.inr (by decide +kernel)

def cell7289 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 33, 35], ![30, 306, 318, 402, 426], 6544985/10^8, 217122868/10^8⟩
theorem cell7289_ok : cell7289.linearCheck = true ∨ cell7289.check = true :=
  Or.inr (by decide +kernel)

def cell7290 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 40, 42], ![30, 306, 318, 486, 510], 6544985/10^8, 214527655/10^8⟩
theorem cell7290_ok : cell7290.linearCheck = true ∨ cell7290.check = true :=
  Or.inr (by decide +kernel)

def cell7291 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 40, 43], ![30, 306, 318, 486, 522], 6544985/10^8, 211676351/10^8⟩
theorem cell7291_ok : cell7291.linearCheck = true ∨ cell7291.check = true :=
  Or.inl (by decide +kernel)

def cell7292 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 41, 42], ![30, 306, 318, 498, 510], 6544985/10^8, 215085276/10^8⟩
theorem cell7292_ok : cell7292.linearCheck = true ∨ cell7292.check = true :=
  Or.inr (by decide +kernel)

def cell7293 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 41, 43], ![30, 306, 318, 498, 522], 6544985/10^8, 213018741/10^8⟩
theorem cell7293_ok : cell7293.linearCheck = true ∨ cell7293.check = true :=
  Or.inr (by decide +kernel)

def cell7294 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 42, 42], ![30, 306, 318, 510, 510], 6544985/10^8, 214726408/10^8⟩
theorem cell7294_ok : cell7294.linearCheck = true ∨ cell7294.check = true :=
  Or.inr (by decide +kernel)

def cell7295 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 42, 43], ![30, 306, 318, 510, 522], 6544985/10^8, 213452608/10^8⟩
theorem cell7295_ok : cell7295.linearCheck = true ∨ cell7295.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell6912, cell6913, cell6914, cell6915, cell6916, cell6917, cell6918, cell6919, cell6920, cell6921, cell6922, cell6923]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6912_ok
  · exact cell6913_ok
  · exact cell6914_ok
  · exact cell6915_ok
  · exact cell6916_ok
  · exact cell6917_ok
  · exact cell6918_ok
  · exact cell6919_ok
  · exact cell6920_ok
  · exact cell6921_ok
  · exact cell6922_ok
  · exact cell6923_ok

def part1 : List QuadraticCell := [cell6924, cell6925, cell6926, cell6927, cell6928, cell6929, cell6930, cell6931, cell6932, cell6933, cell6934, cell6935]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6924_ok
  · exact cell6925_ok
  · exact cell6926_ok
  · exact cell6927_ok
  · exact cell6928_ok
  · exact cell6929_ok
  · exact cell6930_ok
  · exact cell6931_ok
  · exact cell6932_ok
  · exact cell6933_ok
  · exact cell6934_ok
  · exact cell6935_ok

def part2 : List QuadraticCell := [cell6936, cell6937, cell6938, cell6939, cell6940, cell6941, cell6942, cell6943, cell6944, cell6945, cell6946, cell6947]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6936_ok
  · exact cell6937_ok
  · exact cell6938_ok
  · exact cell6939_ok
  · exact cell6940_ok
  · exact cell6941_ok
  · exact cell6942_ok
  · exact cell6943_ok
  · exact cell6944_ok
  · exact cell6945_ok
  · exact cell6946_ok
  · exact cell6947_ok

def part3 : List QuadraticCell := [cell6948, cell6949, cell6950, cell6951, cell6952, cell6953, cell6954, cell6955, cell6956, cell6957, cell6958, cell6959]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6948_ok
  · exact cell6949_ok
  · exact cell6950_ok
  · exact cell6951_ok
  · exact cell6952_ok
  · exact cell6953_ok
  · exact cell6954_ok
  · exact cell6955_ok
  · exact cell6956_ok
  · exact cell6957_ok
  · exact cell6958_ok
  · exact cell6959_ok

def part4 : List QuadraticCell := [cell6960, cell6961, cell6962, cell6963, cell6964, cell6965, cell6966, cell6967, cell6968, cell6969, cell6970, cell6971]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6960_ok
  · exact cell6961_ok
  · exact cell6962_ok
  · exact cell6963_ok
  · exact cell6964_ok
  · exact cell6965_ok
  · exact cell6966_ok
  · exact cell6967_ok
  · exact cell6968_ok
  · exact cell6969_ok
  · exact cell6970_ok
  · exact cell6971_ok

def part5 : List QuadraticCell := [cell6972, cell6973, cell6974, cell6975, cell6976, cell6977, cell6978, cell6979, cell6980, cell6981, cell6982, cell6983]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6972_ok
  · exact cell6973_ok
  · exact cell6974_ok
  · exact cell6975_ok
  · exact cell6976_ok
  · exact cell6977_ok
  · exact cell6978_ok
  · exact cell6979_ok
  · exact cell6980_ok
  · exact cell6981_ok
  · exact cell6982_ok
  · exact cell6983_ok

def part6 : List QuadraticCell := [cell6984, cell6985, cell6986, cell6987, cell6988, cell6989, cell6990, cell6991, cell6992, cell6993, cell6994, cell6995]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6984_ok
  · exact cell6985_ok
  · exact cell6986_ok
  · exact cell6987_ok
  · exact cell6988_ok
  · exact cell6989_ok
  · exact cell6990_ok
  · exact cell6991_ok
  · exact cell6992_ok
  · exact cell6993_ok
  · exact cell6994_ok
  · exact cell6995_ok

def part7 : List QuadraticCell := [cell6996, cell6997, cell6998, cell6999, cell7000, cell7001, cell7002, cell7003, cell7004, cell7005, cell7006, cell7007]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6996_ok
  · exact cell6997_ok
  · exact cell6998_ok
  · exact cell6999_ok
  · exact cell7000_ok
  · exact cell7001_ok
  · exact cell7002_ok
  · exact cell7003_ok
  · exact cell7004_ok
  · exact cell7005_ok
  · exact cell7006_ok
  · exact cell7007_ok

def part8 : List QuadraticCell := [cell7008, cell7009, cell7010, cell7011, cell7012, cell7013, cell7014, cell7015, cell7016, cell7017, cell7018, cell7019]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7008_ok
  · exact cell7009_ok
  · exact cell7010_ok
  · exact cell7011_ok
  · exact cell7012_ok
  · exact cell7013_ok
  · exact cell7014_ok
  · exact cell7015_ok
  · exact cell7016_ok
  · exact cell7017_ok
  · exact cell7018_ok
  · exact cell7019_ok

def part9 : List QuadraticCell := [cell7020, cell7021, cell7022, cell7023, cell7024, cell7025, cell7026, cell7027, cell7028, cell7029, cell7030, cell7031]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7020_ok
  · exact cell7021_ok
  · exact cell7022_ok
  · exact cell7023_ok
  · exact cell7024_ok
  · exact cell7025_ok
  · exact cell7026_ok
  · exact cell7027_ok
  · exact cell7028_ok
  · exact cell7029_ok
  · exact cell7030_ok
  · exact cell7031_ok

def part10 : List QuadraticCell := [cell7032, cell7033, cell7034, cell7035, cell7036, cell7037, cell7038, cell7039, cell7040, cell7041, cell7042, cell7043]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7032_ok
  · exact cell7033_ok
  · exact cell7034_ok
  · exact cell7035_ok
  · exact cell7036_ok
  · exact cell7037_ok
  · exact cell7038_ok
  · exact cell7039_ok
  · exact cell7040_ok
  · exact cell7041_ok
  · exact cell7042_ok
  · exact cell7043_ok

def part11 : List QuadraticCell := [cell7044, cell7045, cell7046, cell7047, cell7048, cell7049, cell7050, cell7051, cell7052, cell7053, cell7054, cell7055]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7044_ok
  · exact cell7045_ok
  · exact cell7046_ok
  · exact cell7047_ok
  · exact cell7048_ok
  · exact cell7049_ok
  · exact cell7050_ok
  · exact cell7051_ok
  · exact cell7052_ok
  · exact cell7053_ok
  · exact cell7054_ok
  · exact cell7055_ok

def part12 : List QuadraticCell := [cell7056, cell7057, cell7058, cell7059, cell7060, cell7061, cell7062, cell7063, cell7064, cell7065, cell7066, cell7067]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7056_ok
  · exact cell7057_ok
  · exact cell7058_ok
  · exact cell7059_ok
  · exact cell7060_ok
  · exact cell7061_ok
  · exact cell7062_ok
  · exact cell7063_ok
  · exact cell7064_ok
  · exact cell7065_ok
  · exact cell7066_ok
  · exact cell7067_ok

def part13 : List QuadraticCell := [cell7068, cell7069, cell7070, cell7071, cell7072, cell7073, cell7074, cell7075, cell7076, cell7077, cell7078, cell7079]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7068_ok
  · exact cell7069_ok
  · exact cell7070_ok
  · exact cell7071_ok
  · exact cell7072_ok
  · exact cell7073_ok
  · exact cell7074_ok
  · exact cell7075_ok
  · exact cell7076_ok
  · exact cell7077_ok
  · exact cell7078_ok
  · exact cell7079_ok

def part14 : List QuadraticCell := [cell7080, cell7081, cell7082, cell7083, cell7084, cell7085, cell7086, cell7087, cell7088, cell7089, cell7090, cell7091]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7080_ok
  · exact cell7081_ok
  · exact cell7082_ok
  · exact cell7083_ok
  · exact cell7084_ok
  · exact cell7085_ok
  · exact cell7086_ok
  · exact cell7087_ok
  · exact cell7088_ok
  · exact cell7089_ok
  · exact cell7090_ok
  · exact cell7091_ok

def part15 : List QuadraticCell := [cell7092, cell7093, cell7094, cell7095, cell7096, cell7097, cell7098, cell7099, cell7100, cell7101, cell7102, cell7103]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7092_ok
  · exact cell7093_ok
  · exact cell7094_ok
  · exact cell7095_ok
  · exact cell7096_ok
  · exact cell7097_ok
  · exact cell7098_ok
  · exact cell7099_ok
  · exact cell7100_ok
  · exact cell7101_ok
  · exact cell7102_ok
  · exact cell7103_ok

def part16 : List QuadraticCell := [cell7104, cell7105, cell7106, cell7107, cell7108, cell7109, cell7110, cell7111, cell7112, cell7113, cell7114, cell7115]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7104_ok
  · exact cell7105_ok
  · exact cell7106_ok
  · exact cell7107_ok
  · exact cell7108_ok
  · exact cell7109_ok
  · exact cell7110_ok
  · exact cell7111_ok
  · exact cell7112_ok
  · exact cell7113_ok
  · exact cell7114_ok
  · exact cell7115_ok

def part17 : List QuadraticCell := [cell7116, cell7117, cell7118, cell7119, cell7120, cell7121, cell7122, cell7123, cell7124, cell7125, cell7126, cell7127]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7116_ok
  · exact cell7117_ok
  · exact cell7118_ok
  · exact cell7119_ok
  · exact cell7120_ok
  · exact cell7121_ok
  · exact cell7122_ok
  · exact cell7123_ok
  · exact cell7124_ok
  · exact cell7125_ok
  · exact cell7126_ok
  · exact cell7127_ok

def part18 : List QuadraticCell := [cell7128, cell7129, cell7130, cell7131, cell7132, cell7133, cell7134, cell7135, cell7136, cell7137, cell7138, cell7139]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7128_ok
  · exact cell7129_ok
  · exact cell7130_ok
  · exact cell7131_ok
  · exact cell7132_ok
  · exact cell7133_ok
  · exact cell7134_ok
  · exact cell7135_ok
  · exact cell7136_ok
  · exact cell7137_ok
  · exact cell7138_ok
  · exact cell7139_ok

def part19 : List QuadraticCell := [cell7140, cell7141, cell7142, cell7143, cell7144, cell7145, cell7146, cell7147, cell7148, cell7149, cell7150, cell7151]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7140_ok
  · exact cell7141_ok
  · exact cell7142_ok
  · exact cell7143_ok
  · exact cell7144_ok
  · exact cell7145_ok
  · exact cell7146_ok
  · exact cell7147_ok
  · exact cell7148_ok
  · exact cell7149_ok
  · exact cell7150_ok
  · exact cell7151_ok

def part20 : List QuadraticCell := [cell7152, cell7153, cell7154, cell7155, cell7156, cell7157, cell7158, cell7159, cell7160, cell7161, cell7162, cell7163]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7152_ok
  · exact cell7153_ok
  · exact cell7154_ok
  · exact cell7155_ok
  · exact cell7156_ok
  · exact cell7157_ok
  · exact cell7158_ok
  · exact cell7159_ok
  · exact cell7160_ok
  · exact cell7161_ok
  · exact cell7162_ok
  · exact cell7163_ok

def part21 : List QuadraticCell := [cell7164, cell7165, cell7166, cell7167, cell7168, cell7169, cell7170, cell7171, cell7172, cell7173, cell7174, cell7175]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7164_ok
  · exact cell7165_ok
  · exact cell7166_ok
  · exact cell7167_ok
  · exact cell7168_ok
  · exact cell7169_ok
  · exact cell7170_ok
  · exact cell7171_ok
  · exact cell7172_ok
  · exact cell7173_ok
  · exact cell7174_ok
  · exact cell7175_ok

def part22 : List QuadraticCell := [cell7176, cell7177, cell7178, cell7179, cell7180, cell7181, cell7182, cell7183, cell7184, cell7185, cell7186, cell7187]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7176_ok
  · exact cell7177_ok
  · exact cell7178_ok
  · exact cell7179_ok
  · exact cell7180_ok
  · exact cell7181_ok
  · exact cell7182_ok
  · exact cell7183_ok
  · exact cell7184_ok
  · exact cell7185_ok
  · exact cell7186_ok
  · exact cell7187_ok

def part23 : List QuadraticCell := [cell7188, cell7189, cell7190, cell7191, cell7192, cell7193, cell7194, cell7195, cell7196, cell7197, cell7198, cell7199]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7188_ok
  · exact cell7189_ok
  · exact cell7190_ok
  · exact cell7191_ok
  · exact cell7192_ok
  · exact cell7193_ok
  · exact cell7194_ok
  · exact cell7195_ok
  · exact cell7196_ok
  · exact cell7197_ok
  · exact cell7198_ok
  · exact cell7199_ok

def part24 : List QuadraticCell := [cell7200, cell7201, cell7202, cell7203, cell7204, cell7205, cell7206, cell7207, cell7208, cell7209, cell7210, cell7211]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7200_ok
  · exact cell7201_ok
  · exact cell7202_ok
  · exact cell7203_ok
  · exact cell7204_ok
  · exact cell7205_ok
  · exact cell7206_ok
  · exact cell7207_ok
  · exact cell7208_ok
  · exact cell7209_ok
  · exact cell7210_ok
  · exact cell7211_ok

def part25 : List QuadraticCell := [cell7212, cell7213, cell7214, cell7215, cell7216, cell7217, cell7218, cell7219, cell7220, cell7221, cell7222, cell7223]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7212_ok
  · exact cell7213_ok
  · exact cell7214_ok
  · exact cell7215_ok
  · exact cell7216_ok
  · exact cell7217_ok
  · exact cell7218_ok
  · exact cell7219_ok
  · exact cell7220_ok
  · exact cell7221_ok
  · exact cell7222_ok
  · exact cell7223_ok

def part26 : List QuadraticCell := [cell7224, cell7225, cell7226, cell7227, cell7228, cell7229, cell7230, cell7231, cell7232, cell7233, cell7234, cell7235]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7224_ok
  · exact cell7225_ok
  · exact cell7226_ok
  · exact cell7227_ok
  · exact cell7228_ok
  · exact cell7229_ok
  · exact cell7230_ok
  · exact cell7231_ok
  · exact cell7232_ok
  · exact cell7233_ok
  · exact cell7234_ok
  · exact cell7235_ok

def part27 : List QuadraticCell := [cell7236, cell7237, cell7238, cell7239, cell7240, cell7241, cell7242, cell7243, cell7244, cell7245, cell7246, cell7247]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7236_ok
  · exact cell7237_ok
  · exact cell7238_ok
  · exact cell7239_ok
  · exact cell7240_ok
  · exact cell7241_ok
  · exact cell7242_ok
  · exact cell7243_ok
  · exact cell7244_ok
  · exact cell7245_ok
  · exact cell7246_ok
  · exact cell7247_ok

def part28 : List QuadraticCell := [cell7248, cell7249, cell7250, cell7251, cell7252, cell7253, cell7254, cell7255, cell7256, cell7257, cell7258, cell7259]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7248_ok
  · exact cell7249_ok
  · exact cell7250_ok
  · exact cell7251_ok
  · exact cell7252_ok
  · exact cell7253_ok
  · exact cell7254_ok
  · exact cell7255_ok
  · exact cell7256_ok
  · exact cell7257_ok
  · exact cell7258_ok
  · exact cell7259_ok

def part29 : List QuadraticCell := [cell7260, cell7261, cell7262, cell7263, cell7264, cell7265, cell7266, cell7267, cell7268, cell7269, cell7270, cell7271]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7260_ok
  · exact cell7261_ok
  · exact cell7262_ok
  · exact cell7263_ok
  · exact cell7264_ok
  · exact cell7265_ok
  · exact cell7266_ok
  · exact cell7267_ok
  · exact cell7268_ok
  · exact cell7269_ok
  · exact cell7270_ok
  · exact cell7271_ok

def part30 : List QuadraticCell := [cell7272, cell7273, cell7274, cell7275, cell7276, cell7277, cell7278, cell7279, cell7280, cell7281, cell7282, cell7283]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7272_ok
  · exact cell7273_ok
  · exact cell7274_ok
  · exact cell7275_ok
  · exact cell7276_ok
  · exact cell7277_ok
  · exact cell7278_ok
  · exact cell7279_ok
  · exact cell7280_ok
  · exact cell7281_ok
  · exact cell7282_ok
  · exact cell7283_ok

def part31 : List QuadraticCell := [cell7284, cell7285, cell7286, cell7287, cell7288, cell7289, cell7290, cell7291, cell7292, cell7293, cell7294, cell7295]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7284_ok
  · exact cell7285_ok
  · exact cell7286_ok
  · exact cell7287_ok
  · exact cell7288_ok
  · exact cell7289_ok
  · exact cell7290_ok
  · exact cell7291_ok
  · exact cell7292_ok
  · exact cell7293_ok
  · exact cell7294_ok
  · exact cell7295_ok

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
end Profiles48_6912_7296
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_6912_7296.all_physical
