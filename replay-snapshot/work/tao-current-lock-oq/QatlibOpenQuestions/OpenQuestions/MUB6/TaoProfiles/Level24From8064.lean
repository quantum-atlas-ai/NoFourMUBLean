module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_8064_8448

def cell8064 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 11, 18], ![84, 156, 228, 276, 444], 13089970/10^8, 154271750/10^8⟩
theorem cell8064_ok : cell8064.linearCheck = true ∨ cell8064.check = true :=
  Or.inl (by decide +kernel)

def cell8065 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 11, 19], ![84, 156, 228, 276, 468], 13089970/10^8, 160201577/10^8⟩
theorem cell8065_ok : cell8065.linearCheck = true ∨ cell8065.check = true :=
  Or.inl (by decide +kernel)

def cell8066 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 11, 20], ![84, 156, 228, 276, 492], 13089970/10^8, 175691743/10^8⟩
theorem cell8066_ok : cell8066.linearCheck = true ∨ cell8066.check = true :=
  Or.inl (by decide +kernel)

def cell8067 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 12, 15], ![84, 156, 228, 300, 372], 13089970/10^8, 173140935/10^8⟩
theorem cell8067_ok : cell8067.linearCheck = true ∨ cell8067.check = true :=
  Or.inl (by decide +kernel)

def cell8068 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 12, 20], ![84, 156, 228, 300, 492], 13089970/10^8, 150042778/10^8⟩
theorem cell8068_ok : cell8068.linearCheck = true ∨ cell8068.check = true :=
  Or.inl (by decide +kernel)

def cell8069 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 13, 14], ![84, 156, 228, 324, 348], 13089970/10^8, 174117040/10^8⟩
theorem cell8069_ok : cell8069.linearCheck = true ∨ cell8069.check = true :=
  Or.inl (by decide +kernel)

def cell8070 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 13, 15], ![84, 156, 228, 324, 372], 13089970/10^8, 148359609/10^8⟩
theorem cell8070_ok : cell8070.linearCheck = true ∨ cell8070.check = true :=
  Or.inl (by decide +kernel)

def cell8071 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 13, 20], ![84, 156, 228, 324, 492], 13089970/10^8, 127243357/10^8⟩
theorem cell8071_ok : cell8071.linearCheck = true ∨ cell8071.check = true :=
  Or.inl (by decide +kernel)

def cell8072 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 16, 20], ![84, 156, 228, 396, 492], 13089970/10^8, 113457738/10^8⟩
theorem cell8072_ok : cell8072.linearCheck = true ∨ cell8072.check = true :=
  Or.inl (by decide +kernel)

def cell8073 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 17, 20], ![84, 156, 228, 420, 492], 13089970/10^8, 131279548/10^8⟩
theorem cell8073_ok : cell8073.linearCheck = true ∨ cell8073.check = true :=
  Or.inl (by decide +kernel)

def cell8074 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 18, 18], ![84, 156, 228, 444, 444], 13089970/10^8, 103123297/10^8⟩
theorem cell8074_ok : cell8074.linearCheck = true ∨ cell8074.check = true :=
  Or.inl (by decide +kernel)

def cell8075 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 18, 19], ![84, 156, 228, 444, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell8075_ok : cell8075.linearCheck = true ∨ cell8075.check = true :=
  Or.inl (by decide +kernel)

def cell8076 : QuadraticCell :=
  ⟨24, ![3, 6, 9, 19, 19], ![84, 156, 228, 468, 468], 13089970/10^8, 154955469/10^8⟩
theorem cell8076_ok : cell8076.linearCheck = true ∨ cell8076.check = true :=
  Or.inl (by decide +kernel)

def cell8077 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 10, 16], ![84, 156, 252, 252, 396], 13089970/10^8, 179182041/10^8⟩
theorem cell8077_ok : cell8077.linearCheck = true ∨ cell8077.check = true :=
  Or.inl (by decide +kernel)

def cell8078 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 10, 17], ![84, 156, 252, 252, 420], 13089970/10^8, 163696631/10^8⟩
theorem cell8078_ok : cell8078.linearCheck = true ∨ cell8078.check = true :=
  Or.inl (by decide +kernel)

def cell8079 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 10, 20], ![84, 156, 252, 252, 492], 13089970/10^8, 177302625/10^8⟩
theorem cell8079_ok : cell8079.linearCheck = true ∨ cell8079.check = true :=
  Or.inl (by decide +kernel)

def cell8080 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 11, 15], ![84, 156, 252, 276, 372], 13089970/10^8, 183242696/10^8⟩
theorem cell8080_ok : cell8080.linearCheck = true ∨ cell8080.check = true :=
  Or.inr (by decide +kernel)

def cell8081 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 11, 16], ![84, 156, 252, 276, 396], 13089970/10^8, 160007989/10^8⟩
theorem cell8081_ok : cell8081.linearCheck = true ∨ cell8081.check = true :=
  Or.inl (by decide +kernel)

def cell8082 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 11, 17], ![84, 156, 252, 276, 420], 13089970/10^8, 142453289/10^8⟩
theorem cell8082_ok : cell8082.linearCheck = true ∨ cell8082.check = true :=
  Or.inl (by decide +kernel)

def cell8083 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 11, 20], ![84, 156, 252, 276, 492], 13089970/10^8, 151441622/10^8⟩
theorem cell8083_ok : cell8083.linearCheck = true ∨ cell8083.check = true :=
  Or.inl (by decide +kernel)

def cell8084 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 12, 15], ![84, 156, 252, 300, 372], 13089970/10^8, 162491527/10^8⟩
theorem cell8084_ok : cell8084.linearCheck = true ∨ cell8084.check = true :=
  Or.inl (by decide +kernel)

def cell8085 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 13, 14], ![84, 156, 252, 324, 348], 13089970/10^8, 165388808/10^8⟩
theorem cell8085_ok : cell8085.linearCheck = true ∨ cell8085.check = true :=
  Or.inl (by decide +kernel)

def cell8086 : QuadraticCell :=
  ⟨24, ![3, 6, 10, 13, 15], ![84, 156, 252, 324, 372], 13089970/10^8, 139284061/10^8⟩
theorem cell8086_ok : cell8086.linearCheck = true ∨ cell8086.check = true :=
  Or.inl (by decide +kernel)

def cell8087 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 11, 15], ![84, 156, 276, 276, 372], 13089970/10^8, 167584138/10^8⟩
theorem cell8087_ok : cell8087.linearCheck = true ∨ cell8087.check = true :=
  Or.inl (by decide +kernel)

def cell8088 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 11, 16], ![84, 156, 276, 276, 396], 13089970/10^8, 143045015/10^8⟩
theorem cell8088_ok : cell8088.linearCheck = true ∨ cell8088.check = true :=
  Or.inl (by decide +kernel)

def cell8089 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 11, 17], ![84, 156, 276, 276, 420], 13089970/10^8, 123094513/10^8⟩
theorem cell8089_ok : cell8089.linearCheck = true ∨ cell8089.check = true :=
  Or.inl (by decide +kernel)

def cell8090 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 11, 20], ![84, 156, 276, 276, 492], 13089970/10^8, 125681646/10^8⟩
theorem cell8090_ok : cell8090.linearCheck = true ∨ cell8090.check = true :=
  Or.inl (by decide +kernel)

def cell8091 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 12, 14], ![84, 156, 276, 300, 348], 13089970/10^8, 175153841/10^8⟩
theorem cell8091_ok : cell8091.linearCheck = true ∨ cell8091.check = true :=
  Or.inl (by decide +kernel)

def cell8092 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 12, 15], ![84, 156, 276, 300, 372], 13089970/10^8, 149085811/10^8⟩
theorem cell8092_ok : cell8092.linearCheck = true ∨ cell8092.check = true :=
  Or.inl (by decide +kernel)

def cell8093 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 13, 14], ![84, 156, 276, 324, 348], 13089970/10^8, 153868194/10^8⟩
theorem cell8093_ok : cell8093.linearCheck = true ∨ cell8093.check = true :=
  Or.inl (by decide +kernel)

def cell8094 : QuadraticCell :=
  ⟨24, ![3, 6, 11, 13, 15], ![84, 156, 276, 324, 372], 13089970/10^8, 128076135/10^8⟩
theorem cell8094_ok : cell8094.linearCheck = true ∨ cell8094.check = true :=
  Or.inl (by decide +kernel)

def cell8095 : QuadraticCell :=
  ⟨24, ![3, 6, 14, 16, 20], ![84, 156, 348, 396, 492], 13089970/10^8, 105959481/10^8⟩
theorem cell8095_ok : cell8095.linearCheck = true ∨ cell8095.check = true :=
  Or.inl (by decide +kernel)

def cell8096 : QuadraticCell :=
  ⟨24, ![3, 6, 14, 18, 18], ![84, 156, 348, 444, 444], 13089970/10^8, 124330341/10^8⟩
theorem cell8096_ok : cell8096.linearCheck = true ∨ cell8096.check = true :=
  Or.inl (by decide +kernel)

def cell8097 : QuadraticCell :=
  ⟨24, ![3, 6, 14, 18, 19], ![84, 156, 348, 444, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell8097_ok : cell8097.linearCheck = true ∨ cell8097.check = true :=
  Or.inl (by decide +kernel)

def cell8098 : QuadraticCell :=
  ⟨24, ![3, 6, 14, 19, 19], ![84, 156, 348, 468, 468], 13089970/10^8, 159825915/10^8⟩
theorem cell8098_ok : cell8098.linearCheck = true ∨ cell8098.check = true :=
  Or.inl (by decide +kernel)

def cell8099 : QuadraticCell :=
  ⟨24, ![3, 6, 15, 16, 20], ![84, 156, 372, 396, 492], 13089970/10^8, 131415449/10^8⟩
theorem cell8099_ok : cell8099.linearCheck = true ∨ cell8099.check = true :=
  Or.inl (by decide +kernel)

def cell8100 : QuadraticCell :=
  ⟨24, ![3, 6, 15, 18, 18], ![84, 156, 372, 444, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell8100_ok : cell8100.linearCheck = true ∨ cell8100.check = true :=
  Or.inl (by decide +kernel)

def cell8101 : QuadraticCell :=
  ⟨24, ![3, 6, 15, 18, 19], ![84, 156, 372, 444, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell8101_ok : cell8101.linearCheck = true ∨ cell8101.check = true :=
  Or.inl (by decide +kernel)

def cell8102 : QuadraticCell :=
  ⟨24, ![3, 6, 15, 19, 19], ![84, 156, 372, 468, 468], 13089970/10^8, 184552920/10^8⟩
theorem cell8102_ok : cell8102.linearCheck = true ∨ cell8102.check = true :=
  Or.inr (by decide +kernel)

def cell8103 : QuadraticCell :=
  ⟨24, ![3, 6, 16, 16, 20], ![84, 156, 396, 396, 492], 13089970/10^8, 157479503/10^8⟩
theorem cell8103_ok : cell8103.linearCheck = true ∨ cell8103.check = true :=
  Or.inl (by decide +kernel)

def cell8104 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 8, 10], ![84, 180, 180, 204, 252], 13089970/10^8, 387887721/10^8⟩
theorem cell8104_ok : cell8104.linearCheck = true ∨ cell8104.check = true :=
  Or.inl (by decide +kernel)

def cell8105 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 8, 11], ![84, 180, 180, 204, 276], 13089970/10^8, 364443843/10^8⟩
theorem cell8105_ok : cell8105.linearCheck = true ∨ cell8105.check = true :=
  Or.inl (by decide +kernel)

def cell8106 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 8, 12], ![84, 180, 180, 204, 300], 13089970/10^8, 338951037/10^8⟩
theorem cell8106_ok : cell8106.linearCheck = true ∨ cell8106.check = true :=
  Or.inl (by decide +kernel)

def cell8107 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 8, 13], ![84, 180, 180, 204, 324], 13089970/10^8, 312864761/10^8⟩
theorem cell8107_ok : cell8107.linearCheck = true ∨ cell8107.check = true :=
  Or.inl (by decide +kernel)

def cell8108 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 9, 10], ![84, 180, 180, 228, 252], 13089970/10^8, 373618330/10^8⟩
theorem cell8108_ok : cell8108.linearCheck = true ∨ cell8108.check = true :=
  Or.inl (by decide +kernel)

def cell8109 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 9, 11], ![84, 180, 180, 228, 276], 13089970/10^8, 350903764/10^8⟩
theorem cell8109_ok : cell8109.linearCheck = true ∨ cell8109.check = true :=
  Or.inl (by decide +kernel)

def cell8110 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 9, 12], ![84, 180, 180, 228, 300], 13089970/10^8, 325830792/10^8⟩
theorem cell8110_ok : cell8110.linearCheck = true ∨ cell8110.check = true :=
  Or.inl (by decide +kernel)

def cell8111 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 9, 13], ![84, 180, 180, 228, 324], 13089970/10^8, 299739457/10^8⟩
theorem cell8111_ok : cell8111.linearCheck = true ∨ cell8111.check = true :=
  Or.inr (by decide +kernel)

def cell8112 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 10, 10], ![84, 180, 180, 252, 252], 13089970/10^8, 355145731/10^8⟩
theorem cell8112_ok : cell8112.linearCheck = true ∨ cell8112.check = true :=
  Or.inl (by decide +kernel)

def cell8113 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 10, 11], ![84, 180, 180, 252, 276], 13089970/10^8, 333148330/10^8⟩
theorem cell8113_ok : cell8113.linearCheck = true ∨ cell8113.check = true :=
  Or.inl (by decide +kernel)

def cell8114 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 10, 12], ![84, 180, 180, 252, 300], 13089970/10^8, 308545666/10^8⟩
theorem cell8114_ok : cell8114.linearCheck = true ∨ cell8114.check = true :=
  Or.inr (by decide +kernel)

def cell8115 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 11, 11], ![84, 180, 180, 276, 276], 13089970/10^8, 311785337/10^8⟩
theorem cell8115_ok : cell8115.linearCheck = true ∨ cell8115.check = true :=
  Or.inl (by decide +kernel)

def cell8116 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 11, 18], ![84, 180, 180, 276, 444], 13089970/10^8, 178027999/10^8⟩
theorem cell8116_ok : cell8116.linearCheck = true ∨ cell8116.check = true :=
  Or.inl (by decide +kernel)

def cell8117 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 11, 19], ![84, 180, 180, 276, 468], 13089970/10^8, 186259665/10^8⟩
theorem cell8117_ok : cell8117.linearCheck = true ∨ cell8117.check = true :=
  Or.inr (by decide +kernel)

def cell8118 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 12, 15], ![84, 180, 180, 300, 372], 13089970/10^8, 187660671/10^8⟩
theorem cell8118_ok : cell8118.linearCheck = true ∨ cell8118.check = true :=
  Or.inr (by decide +kernel)

def cell8119 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 12, 18], ![84, 180, 180, 300, 444], 13089970/10^8, 151924243/10^8⟩
theorem cell8119_ok : cell8119.linearCheck = true ∨ cell8119.check = true :=
  Or.inl (by decide +kernel)

def cell8120 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 12, 19], ![84, 180, 180, 300, 468], 13089970/10^8, 160396098/10^8⟩
theorem cell8120_ok : cell8120.linearCheck = true ∨ cell8120.check = true :=
  Or.inl (by decide +kernel)

def cell8121 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 12, 20], ![84, 180, 180, 300, 492], 13089970/10^8, 177796049/10^8⟩
theorem cell8121_ok : cell8121.linearCheck = true ∨ cell8121.check = true :=
  Or.inl (by decide +kernel)

def cell8122 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 13, 14], ![84, 180, 180, 324, 348], 13089970/10^8, 186681450/10^8⟩
theorem cell8122_ok : cell8122.linearCheck = true ∨ cell8122.check = true :=
  Or.inr (by decide +kernel)

def cell8123 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 13, 15], ![84, 180, 180, 324, 372], 13089970/10^8, 161910692/10^8⟩
theorem cell8123_ok : cell8123.linearCheck = true ∨ cell8123.check = true :=
  Or.inl (by decide +kernel)

def cell8124 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 13, 18], ![84, 180, 180, 324, 444], 13089970/10^8, 126797195/10^8⟩
theorem cell8124_ok : cell8124.linearCheck = true ∨ cell8124.check = true :=
  Or.inl (by decide +kernel)

def cell8125 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 13, 19], ![84, 180, 180, 324, 468], 13089970/10^8, 136833700/10^8⟩
theorem cell8125_ok : cell8125.linearCheck = true ∨ cell8125.check = true :=
  Or.inl (by decide +kernel)

def cell8126 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 13, 20], ![84, 180, 180, 324, 492], 13089970/10^8, 155740895/10^8⟩
theorem cell8126_ok : cell8126.linearCheck = true ∨ cell8126.check = true :=
  Or.inl (by decide +kernel)

def cell8127 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 14, 20], ![84, 180, 180, 348, 492], 13089970/10^8, 140325909/10^8⟩
theorem cell8127_ok : cell8127.linearCheck = true ∨ cell8127.check = true :=
  Or.inl (by decide +kernel)

def cell8128 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 15, 20], ![84, 180, 180, 372, 492], 13089970/10^8, 135021696/10^8⟩
theorem cell8128_ok : cell8128.linearCheck = true ∨ cell8128.check = true :=
  Or.inl (by decide +kernel)

def cell8129 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 16, 18], ![84, 180, 180, 396, 444], 13089970/10^8, 93612490/10^8⟩
theorem cell8129_ok : cell8129.linearCheck = true ∨ cell8129.check = true :=
  Or.inl (by decide +kernel)

def cell8130 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 16, 19], ![84, 180, 180, 396, 468], 13089970/10^8, 115789634/10^8⟩
theorem cell8130_ok : cell8130.linearCheck = true ∨ cell8130.check = true :=
  Or.inl (by decide +kernel)

def cell8131 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 16, 20], ![84, 180, 180, 396, 492], 13089970/10^8, 141326748/10^8⟩
theorem cell8131_ok : cell8131.linearCheck = true ∨ cell8131.check = true :=
  Or.inl (by decide +kernel)

def cell8132 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 17, 18], ![84, 180, 180, 420, 444], 13089970/10^8, 106984649/10^8⟩
theorem cell8132_ok : cell8132.linearCheck = true ∨ cell8132.check = true :=
  Or.inl (by decide +kernel)

def cell8133 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 17, 19], ![84, 180, 180, 420, 468], 13089970/10^8, 131415449/10^8⟩
theorem cell8133_ok : cell8133.linearCheck = true ∨ cell8133.check = true :=
  Or.inl (by decide +kernel)

def cell8134 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 18, 18], ![84, 180, 180, 444, 444], 13089970/10^8, 128571388/10^8⟩
theorem cell8134_ok : cell8134.linearCheck = true ∨ cell8134.check = true :=
  Or.inl (by decide +kernel)

def cell8135 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 18, 19], ![84, 180, 180, 444, 468], 13089970/10^8, 153855230/10^8⟩
theorem cell8135_ok : cell8135.linearCheck = true ∨ cell8135.check = true :=
  Or.inl (by decide +kernel)

def cell8136 : QuadraticCell :=
  ⟨24, ![3, 7, 7, 19, 19], ![84, 180, 180, 468, 468], 13089970/10^8, 179374549/10^8⟩
theorem cell8136_ok : cell8136.linearCheck = true ∨ cell8136.check = true :=
  Or.inl (by decide +kernel)

def cell8137 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 8, 10], ![84, 180, 204, 204, 252], 13089970/10^8, 379855338/10^8⟩
theorem cell8137_ok : cell8137.linearCheck = true ∨ cell8137.check = true :=
  Or.inl (by decide +kernel)

def cell8138 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 8, 11], ![84, 180, 204, 204, 276], 13089970/10^8, 357234197/10^8⟩
theorem cell8138_ok : cell8138.linearCheck = true ∨ cell8138.check = true :=
  Or.inl (by decide +kernel)

def cell8139 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 8, 12], ![84, 180, 204, 204, 300], 13089970/10^8, 332214157/10^8⟩
theorem cell8139_ok : cell8139.linearCheck = true ∨ cell8139.check = true :=
  Or.inl (by decide +kernel)

def cell8140 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 8, 13], ![84, 180, 204, 204, 324], 13089970/10^8, 306129974/10^8⟩
theorem cell8140_ok : cell8140.linearCheck = true ∨ cell8140.check = true :=
  Or.inr (by decide +kernel)

def cell8141 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 9, 10], ![84, 180, 204, 228, 252], 13089970/10^8, 367069987/10^8⟩
theorem cell8141_ok : cell8141.linearCheck = true ∨ cell8141.check = true :=
  Or.inl (by decide +kernel)

def cell8142 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 9, 11], ![84, 180, 204, 228, 276], 13089970/10^8, 345321492/10^8⟩
theorem cell8142_ok : cell8142.linearCheck = true ∨ cell8142.check = true :=
  Or.inl (by decide +kernel)

def cell8143 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 9, 12], ![84, 180, 204, 228, 300], 13089970/10^8, 320874852/10^8⟩
theorem cell8143_ok : cell8143.linearCheck = true ∨ cell8143.check = true :=
  Or.inl (by decide +kernel)

def cell8144 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 10, 10], ![84, 180, 204, 252, 252], 13089970/10^8, 349940813/10^8⟩
theorem cell8144_ok : cell8144.linearCheck = true ∨ cell8144.check = true :=
  Or.inl (by decide +kernel)

def cell8145 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 10, 11], ![84, 180, 204, 252, 276], 13089970/10^8, 329061781/10^8⟩
theorem cell8145_ok : cell8145.linearCheck = true ∨ cell8145.check = true :=
  Or.inl (by decide +kernel)

def cell8146 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 10, 12], ![84, 180, 204, 252, 300], 13089970/10^8, 305247043/10^8⟩
theorem cell8146_ok : cell8146.linearCheck = true ∨ cell8146.check = true :=
  Or.inr (by decide +kernel)

def cell8147 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 10, 17], ![84, 180, 204, 252, 420], 13089970/10^8, 195140576/10^8⟩
theorem cell8147_ok : cell8147.linearCheck = true ∨ cell8147.check = true :=
  Or.inr (by decide +kernel)

def cell8148 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 10, 18], ![84, 180, 204, 252, 444], 13089970/10^8, 190995457/10^8⟩
theorem cell8148_ok : cell8148.linearCheck = true ∨ cell8148.check = true :=
  Or.inr (by decide +kernel)

def cell8149 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 11, 11], ![84, 180, 204, 276, 276], 13089970/10^8, 308978487/10^8⟩
theorem cell8149_ok : cell8149.linearCheck = true ∨ cell8149.check = true :=
  Or.inr (by decide +kernel)

def cell8150 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 11, 16], ![84, 180, 204, 276, 396], 13089970/10^8, 187660671/10^8⟩
theorem cell8150_ok : cell8150.linearCheck = true ∨ cell8150.check = true :=
  Or.inr (by decide +kernel)

def cell8151 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 11, 17], ![84, 180, 204, 276, 420], 13089970/10^8, 172513163/10^8⟩
theorem cell8151_ok : cell8151.linearCheck = true ∨ cell8151.check = true :=
  Or.inl (by decide +kernel)

def cell8152 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 11, 18], ![84, 180, 204, 276, 444], 13089970/10^8, 166755659/10^8⟩
theorem cell8152_ok : cell8152.linearCheck = true ∨ cell8152.check = true :=
  Or.inl (by decide +kernel)

def cell8153 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 11, 19], ![84, 180, 204, 276, 468], 13089970/10^8, 171725419/10^8⟩
theorem cell8153_ok : cell8153.linearCheck = true ∨ cell8153.check = true :=
  Or.inl (by decide +kernel)

def cell8154 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 11, 20], ![84, 180, 204, 276, 492], 13089970/10^8, 186259665/10^8⟩
theorem cell8154_ok : cell8154.linearCheck = true ∨ cell8154.check = true :=
  Or.inr (by decide +kernel)

def cell8155 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 12, 15], ![84, 180, 204, 300, 372], 13089970/10^8, 186647001/10^8⟩
theorem cell8155_ok : cell8155.linearCheck = true ∨ cell8155.check = true :=
  Or.inr (by decide +kernel)

def cell8156 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 12, 20], ![84, 180, 204, 300, 492], 13089970/10^8, 160396098/10^8⟩
theorem cell8156_ok : cell8156.linearCheck = true ∨ cell8156.check = true :=
  Or.inl (by decide +kernel)

def cell8157 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 13, 14], ![84, 180, 204, 324, 348], 13089970/10^8, 187552828/10^8⟩
theorem cell8157_ok : cell8157.linearCheck = true ∨ cell8157.check = true :=
  Or.inr (by decide +kernel)

def cell8158 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 13, 15], ![84, 180, 204, 324, 372], 13089970/10^8, 161828334/10^8⟩
theorem cell8158_ok : cell8158.linearCheck = true ∨ cell8158.check = true :=
  Or.inl (by decide +kernel)

def cell8159 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 13, 20], ![84, 180, 204, 324, 492], 13089970/10^8, 136833700/10^8⟩
theorem cell8159_ok : cell8159.linearCheck = true ∨ cell8159.check = true :=
  Or.inl (by decide +kernel)

def cell8160 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 16, 20], ![84, 180, 204, 396, 492], 13089970/10^8, 115789634/10^8⟩
theorem cell8160_ok : cell8160.linearCheck = true ∨ cell8160.check = true :=
  Or.inl (by decide +kernel)

def cell8161 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 18, 18], ![84, 180, 204, 444, 444], 13089970/10^8, 102469293/10^8⟩
theorem cell8161_ok : cell8161.linearCheck = true ∨ cell8161.check = true :=
  Or.inl (by decide +kernel)

def cell8162 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 18, 19], ![84, 180, 204, 444, 468], 13089970/10^8, 127766432/10^8⟩
theorem cell8162_ok : cell8162.linearCheck = true ∨ cell8162.check = true :=
  Or.inl (by decide +kernel)

def cell8163 : QuadraticCell :=
  ⟨24, ![3, 7, 8, 19, 19], ![84, 180, 204, 468, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell8163_ok : cell8163.linearCheck = true ∨ cell8163.check = true :=
  Or.inl (by decide +kernel)

def cell8164 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 9, 10], ![84, 180, 228, 228, 252], 13089970/10^8, 355743784/10^8⟩
theorem cell8164_ok : cell8164.linearCheck = true ∨ cell8164.check = true :=
  Or.inl (by decide +kernel)

def cell8165 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 9, 11], ![84, 180, 228, 228, 276], 13089970/10^8, 335023225/10^8⟩
theorem cell8165_ok : cell8165.linearCheck = true ∨ cell8165.check = true :=
  Or.inl (by decide +kernel)

def cell8166 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 9, 12], ![84, 180, 228, 228, 300], 13089970/10^8, 311316659/10^8⟩
theorem cell8166_ok : cell8166.linearCheck = true ∨ cell8166.check = true :=
  Or.inl (by decide +kernel)

def cell8167 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 9, 17], ![84, 180, 228, 228, 420], 13089970/10^8, 200441769/10^8⟩
theorem cell8167_ok : cell8167.linearCheck = true ∨ cell8167.check = true :=
  Or.inr (by decide +kernel)

def cell8168 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 9, 18], ![84, 180, 228, 228, 444], 13089970/10^8, 195688638/10^8⟩
theorem cell8168_ok : cell8168.linearCheck = true ∨ cell8168.check = true :=
  Or.inr (by decide +kernel)

def cell8169 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 10, 10], ![84, 180, 228, 252, 252], 13089970/10^8, 339982885/10^8⟩
theorem cell8169_ok : cell8169.linearCheck = true ∨ cell8169.check = true :=
  Or.inl (by decide +kernel)

def cell8170 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 10, 11], ![84, 180, 228, 252, 276], 13089970/10^8, 320299561/10^8⟩
theorem cell8170_ok : cell8170.linearCheck = true ∨ cell8170.check = true :=
  Or.inl (by decide +kernel)

def cell8171 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 10, 17], ![84, 180, 228, 252, 420], 13089970/10^8, 182630120/10^8⟩
theorem cell8171_ok : cell8171.linearCheck = true ∨ cell8171.check = true :=
  Or.inr (by decide +kernel)

def cell8172 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 10, 18], ![84, 180, 228, 252, 444], 13089970/10^8, 175469137/10^8⟩
theorem cell8172_ok : cell8172.linearCheck = true ∨ cell8172.check = true :=
  Or.inl (by decide +kernel)

def cell8173 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 10, 19], ![84, 180, 228, 252, 468], 13089970/10^8, 178809135/10^8⟩
theorem cell8173_ok : cell8173.linearCheck = true ∨ cell8173.check = true :=
  Or.inl (by decide +kernel)

def cell8174 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 10, 20], ![84, 180, 228, 252, 492], 13089970/10^8, 191893169/10^8⟩
theorem cell8174_ok : cell8174.linearCheck = true ∨ cell8174.check = true :=
  Or.inr (by decide +kernel)

def cell8175 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 11, 11], ![84, 180, 228, 276, 276], 13089970/10^8, 301592809/10^8⟩
theorem cell8175_ok : cell8175.linearCheck = true ∨ cell8175.check = true :=
  Or.inr (by decide +kernel)

def cell8176 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 11, 16], ![84, 180, 228, 276, 396], 13089970/10^8, 179867427/10^8⟩
theorem cell8176_ok : cell8176.linearCheck = true ∨ cell8176.check = true :=
  Or.inr (by decide +kernel)

def cell8177 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 11, 17], ![84, 180, 228, 276, 420], 13089970/10^8, 161910692/10^8⟩
theorem cell8177_ok : cell8177.linearCheck = true ∨ cell8177.check = true :=
  Or.inl (by decide +kernel)

def cell8178 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 11, 18], ![84, 180, 228, 276, 444], 13089970/10^8, 152636717/10^8⟩
theorem cell8178_ok : cell8178.linearCheck = true ∨ cell8178.check = true :=
  Or.inl (by decide +kernel)

def cell8179 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 11, 19], ![84, 180, 228, 276, 468], 13089970/10^8, 154271750/10^8⟩
theorem cell8179_ok : cell8179.linearCheck = true ∨ cell8179.check = true :=
  Or.inl (by decide +kernel)

def cell8180 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 11, 20], ![84, 180, 228, 276, 492], 13089970/10^8, 166391980/10^8⟩
theorem cell8180_ok : cell8180.linearCheck = true ∨ cell8180.check = true :=
  Or.inl (by decide +kernel)

def cell8181 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 12, 15], ![84, 180, 228, 300, 372], 13089970/10^8, 182453808/10^8⟩
theorem cell8181_ok : cell8181.linearCheck = true ∨ cell8181.check = true :=
  Or.inr (by decide +kernel)

def cell8182 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 12, 20], ![84, 180, 228, 300, 492], 13089970/10^8, 140300747/10^8⟩
theorem cell8182_ok : cell8182.linearCheck = true ∨ cell8182.check = true :=
  Or.inl (by decide +kernel)

def cell8183 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 13, 14], ![84, 180, 228, 324, 348], 13089970/10^8, 185229144/10^8⟩
theorem cell8183_ok : cell8183.linearCheck = true ∨ cell8183.check = true :=
  Or.inr (by decide +kernel)

def cell8184 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 13, 15], ![84, 180, 228, 324, 372], 13089970/10^8, 159129451/10^8⟩
theorem cell8184_ok : cell8184.linearCheck = true ∨ cell8184.check = true :=
  Or.inl (by decide +kernel)

def cell8185 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 13, 20], ![84, 180, 228, 324, 492], 13089970/10^8, 115595572/10^8⟩
theorem cell8185_ok : cell8185.linearCheck = true ∨ cell8185.check = true :=
  Or.inl (by decide +kernel)

def cell8186 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 16, 20], ![84, 180, 228, 396, 492], 13089970/10^8, 89700136/10^8⟩
theorem cell8186_ok : cell8186.linearCheck = true ∨ cell8186.check = true :=
  Or.inl (by decide +kernel)

def cell8187 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 18, 18], ![84, 180, 228, 444, 444], 13089970/10^8, 77398149/10^8⟩
theorem cell8187_ok : cell8187.linearCheck = true ∨ cell8187.check = true :=
  Or.inl (by decide +kernel)

def cell8188 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 18, 19], ![84, 180, 228, 444, 468], 13089970/10^8, 103123297/10^8⟩
theorem cell8188_ok : cell8188.linearCheck = true ∨ cell8188.check = true :=
  Or.inl (by decide +kernel)

def cell8189 : QuadraticCell :=
  ⟨24, ![3, 7, 9, 19, 19], ![84, 180, 228, 468, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell8189_ok : cell8189.linearCheck = true ∨ cell8189.check = true :=
  Or.inl (by decide +kernel)

def cell8190 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 10, 16], ![84, 180, 252, 252, 396], 13089970/10^8, 185428064/10^8⟩
theorem cell8190_ok : cell8190.linearCheck = true ∨ cell8190.check = true :=
  Or.inr (by decide +kernel)

def cell8191 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 10, 17], ![84, 180, 252, 252, 420], 13089970/10^8, 167013730/10^8⟩
theorem cell8191_ok : cell8191.linearCheck = true ∨ cell8191.check = true :=
  Or.inl (by decide +kernel)

def cell8192 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 10, 20], ![84, 180, 252, 252, 492], 13089970/10^8, 168929580/10^8⟩
theorem cell8192_ok : cell8192.linearCheck = true ∨ cell8192.check = true :=
  Or.inl (by decide +kernel)

def cell8193 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 11, 16], ![84, 180, 252, 276, 396], 13089970/10^8, 169001193/10^8⟩
theorem cell8193_ok : cell8193.linearCheck = true ∨ cell8193.check = true :=
  Or.inl (by decide +kernel)

def cell8194 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 11, 17], ![84, 180, 252, 276, 420], 13089970/10^8, 148564539/10^8⟩
theorem cell8194_ok : cell8194.linearCheck = true ∨ cell8194.check = true :=
  Or.inl (by decide +kernel)

def cell8195 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 11, 20], ![84, 180, 252, 276, 492], 13089970/10^8, 143934119/10^8⟩
theorem cell8195_ok : cell8195.linearCheck = true ∨ cell8195.check = true :=
  Or.inl (by decide +kernel)

def cell8196 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 12, 15], ![84, 180, 252, 300, 372], 13089970/10^8, 175153841/10^8⟩
theorem cell8196_ok : cell8196.linearCheck = true ∨ cell8196.check = true :=
  Or.inl (by decide +kernel)

def cell8197 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 13, 14], ![84, 180, 252, 324, 348], 13089970/10^8, 179750697/10^8⟩
theorem cell8197_ok : cell8197.linearCheck = true ∨ cell8197.check = true :=
  Or.inr (by decide +kernel)

def cell8198 : QuadraticCell :=
  ⟨24, ![3, 7, 10, 13, 15], ![84, 180, 252, 324, 372], 13089970/10^8, 153868194/10^8⟩
theorem cell8198_ok : cell8198.linearCheck = true ∨ cell8198.check = true :=
  Or.inl (by decide +kernel)

def cell8199 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 11, 15], ![84, 180, 276, 276, 372], 13089970/10^8, 180799715/10^8⟩
theorem cell8199_ok : cell8199.linearCheck = true ∨ cell8199.check = true :=
  Or.inr (by decide +kernel)

def cell8200 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 11, 16], ![84, 180, 276, 276, 396], 13089970/10^8, 155248853/10^8⟩
theorem cell8200_ok : cell8200.linearCheck = true ∨ cell8200.check = true :=
  Or.inl (by decide +kernel)

def cell8201 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 11, 17], ![84, 180, 276, 276, 420], 13089970/10^8, 132711060/10^8⟩
theorem cell8201_ok : cell8201.linearCheck = true ∨ cell8201.check = true :=
  Or.inl (by decide +kernel)

def cell8202 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 11, 20], ![84, 180, 276, 276, 492], 13089970/10^8, 119414510/10^8⟩
theorem cell8202_ok : cell8202.linearCheck = true ∨ cell8202.check = true :=
  Or.inl (by decide +kernel)

def cell8203 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 12, 15], ![84, 180, 276, 300, 372], 13089970/10^8, 164873995/10^8⟩
theorem cell8203_ok : cell8203.linearCheck = true ∨ cell8203.check = true :=
  Or.inl (by decide +kernel)

def cell8204 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 13, 14], ![84, 180, 276, 324, 348], 13089970/10^8, 171212616/10^8⟩
theorem cell8204_ok : cell8204.linearCheck = true ∨ cell8204.check = true :=
  Or.inl (by decide +kernel)

def cell8205 : QuadraticCell :=
  ⟨24, ![3, 7, 11, 13, 15], ![84, 180, 276, 324, 372], 13089970/10^8, 146151810/10^8⟩
theorem cell8205_ok : cell8205.linearCheck = true ∨ cell8205.check = true :=
  Or.inl (by decide +kernel)

def cell8206 : QuadraticCell :=
  ⟨24, ![3, 7, 14, 18, 18], ![84, 180, 348, 444, 444], 13089970/10^8, 111621410/10^8⟩
theorem cell8206_ok : cell8206.linearCheck = true ∨ cell8206.check = true :=
  Or.inl (by decide +kernel)

def cell8207 : QuadraticCell :=
  ⟨24, ![3, 7, 14, 18, 19], ![84, 180, 348, 444, 468], 13089970/10^8, 124330341/10^8⟩
theorem cell8207_ok : cell8207.linearCheck = true ∨ cell8207.check = true :=
  Or.inl (by decide +kernel)

def cell8208 : QuadraticCell :=
  ⟨24, ![3, 7, 14, 19, 19], ![84, 180, 348, 468, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell8208_ok : cell8208.linearCheck = true ∨ cell8208.check = true :=
  Or.inl (by decide +kernel)

def cell8209 : QuadraticCell :=
  ⟨24, ![3, 7, 15, 18, 18], ![84, 180, 372, 444, 444], 13089970/10^8, 137587594/10^8⟩
theorem cell8209_ok : cell8209.linearCheck = true ∨ cell8209.check = true :=
  Or.inl (by decide +kernel)

def cell8210 : QuadraticCell :=
  ⟨24, ![3, 7, 15, 18, 19], ![84, 180, 372, 444, 468], 13089970/10^8, 150367962/10^8⟩
theorem cell8210_ok : cell8210.linearCheck = true ∨ cell8210.check = true :=
  Or.inl (by decide +kernel)

def cell8211 : QuadraticCell :=
  ⟨24, ![3, 7, 15, 19, 19], ![84, 180, 372, 468, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell8211_ok : cell8211.linearCheck = true ∨ cell8211.check = true :=
  Or.inl (by decide +kernel)

def cell8212 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 10, 10], ![84, 204, 204, 252, 252], 13089970/10^8, 346628940/10^8⟩
theorem cell8212_ok : cell8212.linearCheck = true ∨ cell8212.check = true :=
  Or.inl (by decide +kernel)

def cell8213 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 10, 11], ![84, 204, 204, 252, 276], 13089970/10^8, 327014477/10^8⟩
theorem cell8213_ok : cell8213.linearCheck = true ∨ cell8213.check = true :=
  Or.inl (by decide +kernel)

def cell8214 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 10, 12], ![84, 204, 204, 252, 300], 13089970/10^8, 304161229/10^8⟩
theorem cell8214_ok : cell8214.linearCheck = true ∨ cell8214.check = true :=
  Or.inr (by decide +kernel)

def cell8215 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 11, 11], ![84, 204, 204, 276, 276], 13089970/10^8, 308363878/10^8⟩
theorem cell8215_ok : cell8215.linearCheck = true ∨ cell8215.check = true :=
  Or.inr (by decide +kernel)

def cell8216 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 12, 15], ![84, 204, 204, 300, 372], 13089970/10^8, 189263430/10^8⟩
theorem cell8216_ok : cell8216.linearCheck = true ∨ cell8216.check = true :=
  Or.inr (by decide +kernel)

def cell8217 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 13, 14], ![84, 204, 204, 324, 348], 13089970/10^8, 192002942/10^8⟩
theorem cell8217_ok : cell8217.linearCheck = true ∨ cell8217.check = true :=
  Or.inr (by decide +kernel)

def cell8218 : QuadraticCell :=
  ⟨24, ![3, 8, 8, 13, 15], ![84, 204, 204, 324, 372], 13089970/10^8, 165905739/10^8⟩
theorem cell8218_ok : cell8218.linearCheck = true ∨ cell8218.check = true :=
  Or.inl (by decide +kernel)

def cell8219 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 10, 10], ![84, 204, 228, 252, 252], 13089970/10^8, 338523170/10^8⟩
theorem cell8219_ok : cell8219.linearCheck = true ∨ cell8219.check = true :=
  Or.inl (by decide +kernel)

def cell8220 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 10, 11], ![84, 204, 228, 252, 276], 13089970/10^8, 320257938/10^8⟩
theorem cell8220_ok : cell8220.linearCheck = true ∨ cell8220.check = true :=
  Or.inl (by decide +kernel)

def cell8221 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 10, 12], ![84, 204, 228, 252, 300], 13089970/10^8, 298503760/10^8⟩
theorem cell8221_ok : cell8221.linearCheck = true ∨ cell8221.check = true :=
  Or.inr (by decide +kernel)

def cell8222 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 11, 11], ![84, 204, 228, 276, 276], 13089970/10^8, 303142415/10^8⟩
theorem cell8222_ok : cell8222.linearCheck = true ∨ cell8222.check = true :=
  Or.inr (by decide +kernel)

def cell8223 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 12, 15], ![84, 204, 228, 300, 372], 13089970/10^8, 188651689/10^8⟩
theorem cell8223_ok : cell8223.linearCheck = true ∨ cell8223.check = true :=
  Or.inr (by decide +kernel)

def cell8224 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 13, 14], ![84, 204, 228, 324, 348], 13089970/10^8, 193172014/10^8⟩
theorem cell8224_ok : cell8224.linearCheck = true ∨ cell8224.check = true :=
  Or.inr (by decide +kernel)

def cell8225 : QuadraticCell :=
  ⟨24, ![3, 8, 9, 13, 15], ![84, 204, 228, 324, 372], 13089970/10^8, 167257321/10^8⟩
theorem cell8225_ok : cell8225.linearCheck = true ∨ cell8225.check = true :=
  Or.inl (by decide +kernel)

def cell8226 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 10, 16], ![84, 204, 252, 252, 396], 13089970/10^8, 188513312/10^8⟩
theorem cell8226_ok : cell8226.linearCheck = true ∨ cell8226.check = true :=
  Or.inr (by decide +kernel)

def cell8227 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 10, 17], ![84, 204, 252, 252, 420], 13089970/10^8, 167581397/10^8⟩
theorem cell8227_ok : cell8227.linearCheck = true ∨ cell8227.check = true :=
  Or.inl (by decide +kernel)

def cell8228 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 11, 16], ![84, 204, 252, 276, 396], 13089970/10^8, 175153841/10^8⟩
theorem cell8228_ok : cell8228.linearCheck = true ∨ cell8228.check = true :=
  Or.inl (by decide +kernel)

def cell8229 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 11, 17], ![84, 204, 252, 276, 420], 13089970/10^8, 152397913/10^8⟩
theorem cell8229_ok : cell8229.linearCheck = true ∨ cell8229.check = true :=
  Or.inl (by decide +kernel)

def cell8230 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 12, 15], ![84, 204, 252, 300, 372], 13089970/10^8, 184822347/10^8⟩
theorem cell8230_ok : cell8230.linearCheck = true ∨ cell8230.check = true :=
  Or.inr (by decide +kernel)

def cell8231 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 13, 14], ![84, 204, 252, 324, 348], 13089970/10^8, 191039965/10^8⟩
theorem cell8231_ok : cell8231.linearCheck = true ∨ cell8231.check = true :=
  Or.inr (by decide +kernel)

def cell8232 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 13, 15], ![84, 204, 252, 324, 372], 13089970/10^8, 165857212/10^8⟩
theorem cell8232_ok : cell8232.linearCheck = true ∨ cell8232.check = true :=
  Or.inl (by decide +kernel)

def cell8233 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 14, 14], ![84, 204, 252, 348, 348], 13089970/10^8, 168735742/10^8⟩
theorem cell8233_ok : cell8233.linearCheck = true ∨ cell8233.check = true :=
  Or.inl (by decide +kernel)

def cell8234 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 14, 15], ![84, 204, 252, 348, 372], 13089970/10^8, 144224208/10^8⟩
theorem cell8234_ok : cell8234.linearCheck = true ∨ cell8234.check = true :=
  Or.inl (by decide +kernel)

def cell8235 : QuadraticCell :=
  ⟨24, ![3, 8, 10, 15, 15], ![84, 204, 252, 372, 372], 13089970/10^8, 120384635/10^8⟩
theorem cell8235_ok : cell8235.linearCheck = true ∨ cell8235.check = true :=
  Or.inl (by decide +kernel)

def cell8236 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 11, 15], ![84, 204, 276, 276, 372], 13089970/10^8, 190922100/10^8⟩
theorem cell8236_ok : cell8236.linearCheck = true ∨ cell8236.check = true :=
  Or.inr (by decide +kernel)

def cell8237 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 11, 16], ![84, 204, 276, 276, 396], 13089970/10^8, 164873995/10^8⟩
theorem cell8237_ok : cell8237.linearCheck = true ∨ cell8237.check = true :=
  Or.inl (by decide +kernel)

def cell8238 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 11, 17], ![84, 204, 276, 276, 420], 13089970/10^8, 140462415/10^8⟩
theorem cell8238_ok : cell8238.linearCheck = true ∨ cell8238.check = true :=
  Or.inl (by decide +kernel)

def cell8239 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 12, 15], ![84, 204, 276, 300, 372], 13089970/10^8, 177841585/10^8⟩
theorem cell8239_ok : cell8239.linearCheck = true ∨ cell8239.check = true :=
  Or.inl (by decide +kernel)

def cell8240 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 13, 14], ![84, 204, 276, 324, 348], 13089970/10^8, 185643417/10^8⟩
theorem cell8240_ok : cell8240.linearCheck = true ∨ cell8240.check = true :=
  Or.inr (by decide +kernel)

def cell8241 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 13, 15], ![84, 204, 276, 324, 372], 13089970/10^8, 161732211/10^8⟩
theorem cell8241_ok : cell8241.linearCheck = true ∨ cell8241.check = true :=
  Or.inl (by decide +kernel)

def cell8242 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 14, 14], ![84, 204, 276, 348, 348], 13089970/10^8, 165537681/10^8⟩
theorem cell8242_ok : cell8242.linearCheck = true ∨ cell8242.check = true :=
  Or.inl (by decide +kernel)

def cell8243 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 14, 15], ![84, 204, 276, 348, 372], 13089970/10^8, 142874346/10^8⟩
theorem cell8243_ok : cell8243.linearCheck = true ∨ cell8243.check = true :=
  Or.inl (by decide +kernel)

def cell8244 : QuadraticCell :=
  ⟨24, ![3, 8, 11, 15, 15], ![84, 204, 276, 372, 372], 13089970/10^8, 121599344/10^8⟩
theorem cell8244_ok : cell8244.linearCheck = true ∨ cell8244.check = true :=
  Or.inl (by decide +kernel)

def cell8245 : QuadraticCell :=
  ⟨24, ![3, 8, 16, 16, 18], ![84, 204, 396, 396, 444], 13089970/10^8, 130464198/10^8⟩
theorem cell8245_ok : cell8245.linearCheck = true ∨ cell8245.check = true :=
  Or.inl (by decide +kernel)

def cell8246 : QuadraticCell :=
  ⟨24, ![3, 8, 16, 16, 19], ![84, 204, 396, 396, 468], 13089970/10^8, 133609258/10^8⟩
theorem cell8246_ok : cell8246.linearCheck = true ∨ cell8246.check = true :=
  Or.inl (by decide +kernel)

def cell8247 : QuadraticCell :=
  ⟨24, ![3, 8, 16, 17, 18], ![84, 204, 396, 420, 444], 13089970/10^8, 145727312/10^8⟩
theorem cell8247_ok : cell8247.linearCheck = true ∨ cell8247.check = true :=
  Or.inl (by decide +kernel)

def cell8248 : QuadraticCell :=
  ⟨24, ![3, 8, 16, 17, 19], ![84, 204, 396, 420, 468], 13089970/10^8, 152470786/10^8⟩
theorem cell8248_ok : cell8248.linearCheck = true ∨ cell8248.check = true :=
  Or.inl (by decide +kernel)

def cell8249 : QuadraticCell :=
  ⟨24, ![3, 8, 17, 17, 18], ![84, 204, 420, 420, 444], 13089970/10^8, 163752738/10^8⟩
theorem cell8249_ok : cell8249.linearCheck = true ∨ cell8249.check = true :=
  Or.inl (by decide +kernel)

def cell8250 : QuadraticCell :=
  ⟨24, ![3, 8, 17, 17, 19], ![84, 204, 420, 420, 468], 13089970/10^8, 173223019/10^8⟩
theorem cell8250_ok : cell8250.linearCheck = true ∨ cell8250.check = true :=
  Or.inl (by decide +kernel)

def cell8251 : QuadraticCell :=
  ⟨24, ![3, 9, 9, 10, 10], ![84, 228, 228, 252, 252], 13089970/10^8, 332275816/10^8⟩
theorem cell8251_ok : cell8251.linearCheck = true ∨ cell8251.check = true :=
  Or.inl (by decide +kernel)

def cell8252 : QuadraticCell :=
  ⟨24, ![3, 9, 9, 10, 11], ![84, 228, 228, 252, 276], 13089970/10^8, 315523045/10^8⟩
theorem cell8252_ok : cell8252.linearCheck = true ∨ cell8252.check = true :=
  Or.inl (by decide +kernel)

def cell8253 : QuadraticCell :=
  ⟨24, ![3, 9, 9, 11, 11], ![84, 228, 228, 276, 276], 13089970/10^8, 300108868/10^8⟩
theorem cell8253_ok : cell8253.linearCheck = true ∨ cell8253.check = true :=
  Or.inr (by decide +kernel)

def cell8254 : QuadraticCell :=
  ⟨24, ![3, 9, 9, 12, 15], ![84, 228, 228, 300, 372], 13089970/10^8, 191627870/10^8⟩
theorem cell8254_ok : cell8254.linearCheck = true ∨ cell8254.check = true :=
  Or.inr (by decide +kernel)

def cell8255 : QuadraticCell :=
  ⟨24, ![3, 9, 9, 13, 15], ![84, 228, 228, 324, 372], 13089970/10^8, 172592804/10^8⟩
theorem cell8255_ok : cell8255.linearCheck = true ∨ cell8255.check = true :=
  Or.inl (by decide +kernel)

def cell8256 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 10, 16], ![84, 228, 252, 252, 396], 13089970/10^8, 188384409/10^8⟩
theorem cell8256_ok : cell8256.linearCheck = true ∨ cell8256.check = true :=
  Or.inr (by decide +kernel)

def cell8257 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 10, 17], ![84, 228, 252, 252, 420], 13089970/10^8, 165388808/10^8⟩
theorem cell8257_ok : cell8257.linearCheck = true ∨ cell8257.check = true :=
  Or.inl (by decide +kernel)

def cell8258 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 11, 16], ![84, 228, 252, 276, 396], 13089970/10^8, 178355400/10^8⟩
theorem cell8258_ok : cell8258.linearCheck = true ∨ cell8258.check = true :=
  Or.inl (by decide +kernel)

def cell8259 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 11, 17], ![84, 228, 252, 276, 420], 13089970/10^8, 153868194/10^8⟩
theorem cell8259_ok : cell8259.linearCheck = true ∨ cell8259.check = true :=
  Or.inl (by decide +kernel)

def cell8260 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 12, 15], ![84, 228, 252, 300, 372], 13089970/10^8, 191331141/10^8⟩
theorem cell8260_ok : cell8260.linearCheck = true ∨ cell8260.check = true :=
  Or.inr (by decide +kernel)

def cell8261 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 13, 15], ![84, 228, 252, 324, 372], 13089970/10^8, 175038293/10^8⟩
theorem cell8261_ok : cell8261.linearCheck = true ∨ cell8261.check = true :=
  Or.inl (by decide +kernel)

def cell8262 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 14, 14], ![84, 228, 252, 348, 348], 13089970/10^8, 178757662/10^8⟩
theorem cell8262_ok : cell8262.linearCheck = true ∨ cell8262.check = true :=
  Or.inl (by decide +kernel)

def cell8263 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 14, 15], ![84, 228, 252, 348, 372], 13089970/10^8, 155830591/10^8⟩
theorem cell8263_ok : cell8263.linearCheck = true ∨ cell8263.check = true :=
  Or.inl (by decide +kernel)

def cell8264 : QuadraticCell :=
  ⟨24, ![3, 9, 10, 15, 15], ![84, 228, 252, 372, 372], 13089970/10^8, 134070920/10^8⟩
theorem cell8264_ok : cell8264.linearCheck = true ∨ cell8264.check = true :=
  Or.inl (by decide +kernel)

def cell8265 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 11, 15], ![84, 228, 276, 276, 372], 13089970/10^8, 197778045/10^8⟩
theorem cell8265_ok : cell8265.linearCheck = true ∨ cell8265.check = true :=
  Or.inr (by decide +kernel)

def cell8266 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 11, 16], ![84, 228, 276, 276, 396], 13089970/10^8, 171742770/10^8⟩
theorem cell8266_ok : cell8266.linearCheck = true ∨ cell8266.check = true :=
  Or.inl (by decide +kernel)

def cell8267 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 11, 17], ![84, 228, 276, 276, 420], 13089970/10^8, 146151810/10^8⟩
theorem cell8267_ok : cell8267.linearCheck = true ∨ cell8267.check = true :=
  Or.inl (by decide +kernel)

def cell8268 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 12, 15], ![84, 228, 276, 300, 372], 13089970/10^8, 187766608/10^8⟩
theorem cell8268_ok : cell8268.linearCheck = true ∨ cell8268.check = true :=
  Or.inr (by decide +kernel)

def cell8269 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 13, 14], ![84, 228, 276, 324, 348], 13089970/10^8, 196910212/10^8⟩
theorem cell8269_ok : cell8269.linearCheck = true ∨ cell8269.check = true :=
  Or.inr (by decide +kernel)

def cell8270 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 13, 15], ![84, 228, 276, 324, 372], 13089970/10^8, 174549310/10^8⟩
theorem cell8270_ok : cell8270.linearCheck = true ∨ cell8270.check = true :=
  Or.inl (by decide +kernel)

def cell8271 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 14, 14], ![84, 228, 276, 348, 348], 13089970/10^8, 179068811/10^8⟩
theorem cell8271_ok : cell8271.linearCheck = true ∨ cell8271.check = true :=
  Or.inl (by decide +kernel)

def cell8272 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 14, 15], ![84, 228, 276, 348, 372], 13089970/10^8, 158354014/10^8⟩
theorem cell8272_ok : cell8272.linearCheck = true ∨ cell8272.check = true :=
  Or.inl (by decide +kernel)

def cell8273 : QuadraticCell :=
  ⟨24, ![3, 9, 11, 15, 15], ![84, 228, 276, 372, 372], 13089970/10^8, 139460803/10^8⟩
theorem cell8273_ok : cell8273.linearCheck = true ∨ cell8273.check = true :=
  Or.inl (by decide +kernel)

def cell8274 : QuadraticCell :=
  ⟨24, ![3, 9, 16, 16, 18], ![84, 228, 396, 396, 444], 13089970/10^8, 144838870/10^8⟩
theorem cell8274_ok : cell8274.linearCheck = true ∨ cell8274.check = true :=
  Or.inl (by decide +kernel)

def cell8275 : QuadraticCell :=
  ⟨24, ![3, 9, 16, 16, 19], ![84, 228, 396, 396, 468], 13089970/10^8, 143626117/10^8⟩
theorem cell8275_ok : cell8275.linearCheck = true ∨ cell8275.check = true :=
  Or.inl (by decide +kernel)

def cell8276 : QuadraticCell :=
  ⟨24, ![3, 9, 16, 17, 18], ![84, 228, 396, 420, 444], 13089970/10^8, 156564228/10^8⟩
theorem cell8276_ok : cell8276.linearCheck = true ∨ cell8276.check = true :=
  Or.inl (by decide +kernel)

def cell8277 : QuadraticCell :=
  ⟨24, ![3, 9, 16, 17, 19], ![84, 228, 396, 420, 468], 13089970/10^8, 159194487/10^8⟩
theorem cell8277_ok : cell8277.linearCheck = true ∨ cell8277.check = true :=
  Or.inl (by decide +kernel)

def cell8278 : QuadraticCell :=
  ⟨24, ![3, 9, 17, 17, 18], ![84, 228, 420, 420, 444], 13089970/10^8, 171491643/10^8⟩
theorem cell8278_ok : cell8278.linearCheck = true ∨ cell8278.check = true :=
  Or.inl (by decide +kernel)

def cell8279 : QuadraticCell :=
  ⟨24, ![3, 9, 17, 17, 19], ![84, 228, 420, 420, 468], 13089970/10^8, 177257651/10^8⟩
theorem cell8279_ok : cell8279.linearCheck = true ∨ cell8279.check = true :=
  Or.inl (by decide +kernel)

def cell8280 : QuadraticCell :=
  ⟨24, ![3, 10, 10, 12, 15], ![84, 252, 252, 300, 372], 13089970/10^8, 194568593/10^8⟩
theorem cell8280_ok : cell8280.linearCheck = true ∨ cell8280.check = true :=
  Or.inr (by decide +kernel)

def cell8281 : QuadraticCell :=
  ⟨24, ![3, 10, 10, 13, 15], ![84, 252, 252, 324, 372], 13089970/10^8, 181249825/10^8⟩
theorem cell8281_ok : cell8281.linearCheck = true ∨ cell8281.check = true :=
  Or.inr (by decide +kernel)

def cell8282 : QuadraticCell :=
  ⟨24, ![3, 10, 10, 14, 14], ![84, 252, 252, 348, 348], 13089970/10^8, 185731308/10^8⟩
theorem cell8282_ok : cell8282.linearCheck = true ∨ cell8282.check = true :=
  Or.inr (by decide +kernel)

def cell8283 : QuadraticCell :=
  ⟨24, ![3, 10, 10, 14, 15], ![84, 252, 252, 348, 372], 13089970/10^8, 164856762/10^8⟩
theorem cell8283_ok : cell8283.linearCheck = true ∨ cell8283.check = true :=
  Or.inl (by decide +kernel)

def cell8284 : QuadraticCell :=
  ⟨24, ![3, 10, 10, 15, 15], ![84, 252, 252, 372, 372], 13089970/10^8, 145678934/10^8⟩
theorem cell8284_ok : cell8284.linearCheck = true ∨ cell8284.check = true :=
  Or.inl (by decide +kernel)

def cell8285 : QuadraticCell :=
  ⟨24, ![3, 10, 11, 12, 15], ![84, 252, 276, 300, 372], 13089970/10^8, 194479192/10^8⟩
theorem cell8285_ok : cell8285.linearCheck = true ∨ cell8285.check = true :=
  Or.inr (by decide +kernel)

def cell8286 : QuadraticCell :=
  ⟨24, ![3, 10, 11, 13, 15], ![84, 252, 276, 324, 372], 13089970/10^8, 184382975/10^8⟩
theorem cell8286_ok : cell8286.linearCheck = true ∨ cell8286.check = true :=
  Or.inr (by decide +kernel)

def cell8287 : QuadraticCell :=
  ⟨24, ![3, 10, 11, 14, 14], ![84, 252, 276, 348, 348], 13089970/10^8, 189536226/10^8⟩
theorem cell8287_ok : cell8287.linearCheck = true ∨ cell8287.check = true :=
  Or.inr (by decide +kernel)

def cell8288 : QuadraticCell :=
  ⟨24, ![3, 10, 11, 14, 15], ![84, 252, 276, 348, 372], 13089970/10^8, 171134735/10^8⟩
theorem cell8288_ok : cell8288.linearCheck = true ∨ cell8288.check = true :=
  Or.inl (by decide +kernel)

def cell8289 : QuadraticCell :=
  ⟨24, ![3, 10, 11, 15, 15], ![84, 252, 276, 372, 372], 13089970/10^8, 154961870/10^8⟩
theorem cell8289_ok : cell8289.linearCheck = true ∨ cell8289.check = true :=
  Or.inl (by decide +kernel)

def cell8290 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 12, 15], ![84, 252, 300, 300, 372], 13089970/10^8, 191064468/10^8⟩
theorem cell8290_ok : cell8290.linearCheck = true ∨ cell8290.check = true :=
  Or.inr (by decide +kernel)

def cell8291 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 13, 14], ![84, 252, 300, 324, 348], 13089970/10^8, 202451789/10^8⟩
theorem cell8291_ok : cell8291.linearCheck = true ∨ cell8291.check = true :=
  Or.inr (by decide +kernel)

def cell8292 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 13, 15], ![84, 252, 300, 324, 372], 13089970/10^8, 184382975/10^8⟩
theorem cell8292_ok : cell8292.linearCheck = true ∨ cell8292.check = true :=
  Or.inr (by decide +kernel)

def cell8293 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 14, 14], ![84, 252, 300, 348, 348], 13089970/10^8, 190106764/10^8⟩
theorem cell8293_ok : cell8293.linearCheck = true ∨ cell8293.check = true :=
  Or.inr (by decide +kernel)

def cell8294 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 14, 15], ![84, 252, 300, 348, 372], 13089970/10^8, 174549310/10^8⟩
theorem cell8294_ok : cell8294.linearCheck = true ∨ cell8294.check = true :=
  Or.inl (by decide +kernel)

def cell8295 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 14, 16], ![84, 252, 300, 348, 396], 13089970/10^8, 156057617/10^8⟩
theorem cell8295_ok : cell8295.linearCheck = true ∨ cell8295.check = true :=
  Or.inl (by decide +kernel)

def cell8296 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 14, 17], ![84, 252, 300, 348, 420], 13089970/10^8, 134969480/10^8⟩
theorem cell8296_ok : cell8296.linearCheck = true ∨ cell8296.check = true :=
  Or.inl (by decide +kernel)

def cell8297 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 15, 15], ![84, 252, 300, 372, 372], 13089970/10^8, 161732211/10^8⟩
theorem cell8297_ok : cell8297.linearCheck = true ∨ cell8297.check = true :=
  Or.inl (by decide +kernel)

def cell8298 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 15, 16], ![84, 252, 300, 372, 396], 13089970/10^8, 146151810/10^8⟩
theorem cell8298_ok : cell8298.linearCheck = true ∨ cell8298.check = true :=
  Or.inl (by decide +kernel)

def cell8299 : QuadraticCell :=
  ⟨24, ![3, 10, 12, 15, 17], ![84, 252, 300, 372, 420], 13089970/10^8, 128076135/10^8⟩
theorem cell8299_ok : cell8299.linearCheck = true ∨ cell8299.check = true :=
  Or.inl (by decide +kernel)

def cell8300 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 13, 14], ![84, 252, 324, 324, 348], 13089970/10^8, 196623448/10^8⟩
theorem cell8300_ok : cell8300.linearCheck = true ∨ cell8300.check = true :=
  Or.inr (by decide +kernel)

def cell8301 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 13, 15], ![84, 252, 324, 324, 372], 13089970/10^8, 181249825/10^8⟩
theorem cell8301_ok : cell8301.linearCheck = true ∨ cell8301.check = true :=
  Or.inr (by decide +kernel)

def cell8302 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 14, 14], ![84, 252, 324, 348, 348], 13089970/10^8, 187433082/10^8⟩
theorem cell8302_ok : cell8302.linearCheck = true ∨ cell8302.check = true :=
  Or.inr (by decide +kernel)

def cell8303 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 14, 15], ![84, 252, 324, 348, 372], 13089970/10^8, 175038293/10^8⟩
theorem cell8303_ok : cell8303.linearCheck = true ∨ cell8303.check = true :=
  Or.inl (by decide +kernel)

def cell8304 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 14, 16], ![84, 252, 324, 348, 396], 13089970/10^8, 159651763/10^8⟩
theorem cell8304_ok : cell8304.linearCheck = true ∨ cell8304.check = true :=
  Or.inl (by decide +kernel)

def cell8305 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 14, 17], ![84, 252, 324, 348, 420], 13089970/10^8, 141537804/10^8⟩
theorem cell8305_ok : cell8305.linearCheck = true ∨ cell8305.check = true :=
  Or.inl (by decide +kernel)

def cell8306 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 15, 15], ![84, 252, 324, 372, 372], 13089970/10^8, 165857212/10^8⟩
theorem cell8306_ok : cell8306.linearCheck = true ∨ cell8306.check = true :=
  Or.inl (by decide +kernel)

def cell8307 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 15, 16], ![84, 252, 324, 372, 396], 13089970/10^8, 153868194/10^8⟩
theorem cell8307_ok : cell8307.linearCheck = true ∨ cell8307.check = true :=
  Or.inl (by decide +kernel)

def cell8308 : QuadraticCell :=
  ⟨24, ![3, 10, 13, 15, 17], ![84, 252, 324, 372, 420], 13089970/10^8, 139284061/10^8⟩
theorem cell8308_ok : cell8308.linearCheck = true ∨ cell8308.check = true :=
  Or.inl (by decide +kernel)

def cell8309 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 14, 16], ![84, 252, 348, 348, 396], 13089970/10^8, 160682673/10^8⟩
theorem cell8309_ok : cell8309.linearCheck = true ∨ cell8309.check = true :=
  Or.inl (by decide +kernel)

def cell8310 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 14, 17], ![84, 252, 348, 348, 420], 13089970/10^8, 146037491/10^8⟩
theorem cell8310_ok : cell8310.linearCheck = true ∨ cell8310.check = true :=
  Or.inl (by decide +kernel)

def cell8311 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 14, 18], ![84, 252, 348, 348, 444], 13089970/10^8, 128912679/10^8⟩
theorem cell8311_ok : cell8311.linearCheck = true ∨ cell8311.check = true :=
  Or.inl (by decide +kernel)

def cell8312 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 14, 19], ![84, 252, 348, 348, 468], 13089970/10^8, 109610152/10^8⟩
theorem cell8312_ok : cell8312.linearCheck = true ∨ cell8312.check = true :=
  Or.inl (by decide +kernel)

def cell8313 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 15, 16], ![84, 252, 348, 372, 396], 13089970/10^8, 159129451/10^8⟩
theorem cell8313_ok : cell8313.linearCheck = true ∨ cell8313.check = true :=
  Or.inl (by decide +kernel)

def cell8314 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 15, 17], ![84, 252, 348, 372, 420], 13089970/10^8, 148359609/10^8⟩
theorem cell8314_ok : cell8314.linearCheck = true ∨ cell8314.check = true :=
  Or.inl (by decide +kernel)

def cell8315 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 15, 18], ![84, 252, 348, 372, 444], 13089970/10^8, 135151273/10^8⟩
theorem cell8315_ok : cell8315.linearCheck = true ∨ cell8315.check = true :=
  Or.inl (by decide +kernel)

def cell8316 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 15, 19], ![84, 252, 348, 372, 468], 13089970/10^8, 119763336/10^8⟩
theorem cell8316_ok : cell8316.linearCheck = true ∨ cell8316.check = true :=
  Or.inl (by decide +kernel)

def cell8317 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 16, 18], ![84, 252, 348, 396, 444], 13089970/10^8, 139545308/10^8⟩
theorem cell8317_ok : cell8317.linearCheck = true ∨ cell8317.check = true :=
  Or.inl (by decide +kernel)

def cell8318 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 16, 19], ![84, 252, 348, 396, 468], 13089970/10^8, 128506989/10^8⟩
theorem cell8318_ok : cell8318.linearCheck = true ∨ cell8318.check = true :=
  Or.inl (by decide +kernel)

def cell8319 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 17, 18], ![84, 252, 348, 420, 444], 13089970/10^8, 141976411/10^8⟩
theorem cell8319_ok : cell8319.linearCheck = true ∨ cell8319.check = true :=
  Or.inl (by decide +kernel)

def cell8320 : QuadraticCell :=
  ⟨24, ![3, 10, 14, 17, 19], ![84, 252, 348, 420, 468], 13089970/10^8, 135568502/10^8⟩
theorem cell8320_ok : cell8320.linearCheck = true ∨ cell8320.check = true :=
  Or.inl (by decide +kernel)

def cell8321 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 15, 16], ![84, 252, 372, 372, 396], 13089970/10^8, 161828334/10^8⟩
theorem cell8321_ok : cell8321.linearCheck = true ∨ cell8321.check = true :=
  Or.inl (by decide +kernel)

def cell8322 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 15, 17], ![84, 252, 372, 372, 420], 13089970/10^8, 155103724/10^8⟩
theorem cell8322_ok : cell8322.linearCheck = true ∨ cell8322.check = true :=
  Or.inl (by decide +kernel)

def cell8323 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 15, 18], ![84, 252, 372, 372, 444], 13089970/10^8, 145863708/10^8⟩
theorem cell8323_ok : cell8323.linearCheck = true ∨ cell8323.check = true :=
  Or.inl (by decide +kernel)

def cell8324 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 15, 19], ![84, 252, 372, 372, 468], 13089970/10^8, 134294806/10^8⟩
theorem cell8324_ok : cell8324.linearCheck = true ∨ cell8324.check = true :=
  Or.inl (by decide +kernel)

def cell8325 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 16, 18], ![84, 252, 372, 396, 444], 13089970/10^8, 154271750/10^8⟩
theorem cell8325_ok : cell8325.linearCheck = true ∨ cell8325.check = true :=
  Or.inl (by decide +kernel)

def cell8326 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 16, 19], ![84, 252, 372, 396, 468], 13089970/10^8, 146705179/10^8⟩
theorem cell8326_ok : cell8326.linearCheck = true ∨ cell8326.check = true :=
  Or.inl (by decide +kernel)

def cell8327 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 17, 18], ![84, 252, 372, 420, 444], 13089970/10^8, 160201577/10^8⟩
theorem cell8327_ok : cell8327.linearCheck = true ∨ cell8327.check = true :=
  Or.inl (by decide +kernel)

def cell8328 : QuadraticCell :=
  ⟨24, ![3, 10, 15, 17, 19], ![84, 252, 372, 420, 468], 13089970/10^8, 156740377/10^8⟩
theorem cell8328_ok : cell8328.linearCheck = true ∨ cell8328.check = true :=
  Or.inl (by decide +kernel)

def cell8329 : QuadraticCell :=
  ⟨24, ![3, 10, 16, 16, 18], ![84, 252, 396, 396, 444], 13089970/10^8, 166391980/10^8⟩
theorem cell8329_ok : cell8329.linearCheck = true ∨ cell8329.check = true :=
  Or.inl (by decide +kernel)

def cell8330 : QuadraticCell :=
  ⟨24, ![3, 10, 16, 16, 19], ![84, 252, 396, 396, 468], 13089970/10^8, 162396709/10^8⟩
theorem cell8330_ok : cell8330.linearCheck = true ∨ cell8330.check = true :=
  Or.inl (by decide +kernel)

def cell8331 : QuadraticCell :=
  ⟨24, ![3, 10, 16, 17, 18], ![84, 252, 396, 420, 444], 13089970/10^8, 175691743/10^8⟩
theorem cell8331_ok : cell8331.linearCheck = true ∨ cell8331.check = true :=
  Or.inl (by decide +kernel)

def cell8332 : QuadraticCell :=
  ⟨24, ![3, 10, 16, 17, 19], ![84, 252, 396, 420, 468], 13089970/10^8, 175312157/10^8⟩
theorem cell8332_ok : cell8332.linearCheck = true ∨ cell8332.check = true :=
  Or.inl (by decide +kernel)

def cell8333 : QuadraticCell :=
  ⟨24, ![3, 10, 17, 17, 18], ![84, 252, 420, 420, 444], 13089970/10^8, 188180373/10^8⟩
theorem cell8333_ok : cell8333.linearCheck = true ∨ cell8333.check = true :=
  Or.inr (by decide +kernel)

def cell8334 : QuadraticCell :=
  ⟨24, ![3, 10, 17, 17, 19], ![84, 252, 420, 420, 468], 13089970/10^8, 190942349/10^8⟩
theorem cell8334_ok : cell8334.linearCheck = true ∨ cell8334.check = true :=
  Or.inr (by decide +kernel)

def cell8335 : QuadraticCell :=
  ⟨24, ![3, 11, 11, 12, 15], ![84, 276, 276, 300, 372], 13089970/10^8, 197864452/10^8⟩
theorem cell8335_ok : cell8335.linearCheck = true ∨ cell8335.check = true :=
  Or.inr (by decide +kernel)

def cell8336 : QuadraticCell :=
  ⟨24, ![3, 11, 11, 13, 15], ![84, 276, 276, 324, 372], 13089970/10^8, 191064468/10^8⟩
theorem cell8336_ok : cell8336.linearCheck = true ∨ cell8336.check = true :=
  Or.inr (by decide +kernel)

def cell8337 : QuadraticCell :=
  ⟨24, ![3, 11, 11, 14, 14], ![84, 276, 276, 348, 348], 13089970/10^8, 196760794/10^8⟩
theorem cell8337_ok : cell8337.linearCheck = true ∨ cell8337.check = true :=
  Or.inr (by decide +kernel)

def cell8338 : QuadraticCell :=
  ⟨24, ![3, 11, 11, 14, 15], ![84, 276, 276, 348, 372], 13089970/10^8, 180995608/10^8⟩
theorem cell8338_ok : cell8338.linearCheck = true ∨ cell8338.check = true :=
  Or.inr (by decide +kernel)

def cell8339 : QuadraticCell :=
  ⟨24, ![3, 11, 11, 15, 15], ![84, 276, 276, 372, 372], 13089970/10^8, 167830203/10^8⟩
theorem cell8339_ok : cell8339.linearCheck = true ∨ cell8339.check = true :=
  Or.inl (by decide +kernel)

def cell8340 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 12, 15], ![84, 276, 300, 300, 372], 13089970/10^8, 197864452/10^8⟩
theorem cell8340_ok : cell8340.linearCheck = true ∨ cell8340.check = true :=
  Or.inr (by decide +kernel)

def cell8341 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 13, 15], ![84, 276, 300, 324, 372], 13089970/10^8, 194479192/10^8⟩
theorem cell8341_ok : cell8341.linearCheck = true ∨ cell8341.check = true :=
  Or.inr (by decide +kernel)

def cell8342 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 14, 14], ![84, 276, 300, 348, 348], 13089970/10^8, 200618882/10^8⟩
theorem cell8342_ok : cell8342.linearCheck = true ∨ cell8342.check = true :=
  Or.inr (by decide +kernel)

def cell8343 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 14, 15], ![84, 276, 300, 348, 372], 13089970/10^8, 187766608/10^8⟩
theorem cell8343_ok : cell8343.linearCheck = true ∨ cell8343.check = true :=
  Or.inr (by decide +kernel)

def cell8344 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 14, 16], ![84, 276, 300, 348, 396], 13089970/10^8, 171742770/10^8⟩
theorem cell8344_ok : cell8344.linearCheck = true ∨ cell8344.check = true :=
  Or.inl (by decide +kernel)

def cell8345 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 14, 17], ![84, 276, 300, 348, 420], 13089970/10^8, 152834420/10^8⟩
theorem cell8345_ok : cell8345.linearCheck = true ∨ cell8345.check = true :=
  Or.inl (by decide +kernel)

def cell8346 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 15, 15], ![84, 276, 300, 372, 372], 13089970/10^8, 177841585/10^8⟩
theorem cell8346_ok : cell8346.linearCheck = true ∨ cell8346.check = true :=
  Or.inl (by decide +kernel)

def cell8347 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 15, 16], ![84, 276, 300, 372, 396], 13089970/10^8, 164873995/10^8⟩
theorem cell8347_ok : cell8347.linearCheck = true ∨ cell8347.check = true :=
  Or.inl (by decide +kernel)

def cell8348 : QuadraticCell :=
  ⟨24, ![3, 11, 12, 15, 17], ![84, 276, 300, 372, 420], 13089970/10^8, 149085811/10^8⟩
theorem cell8348_ok : cell8348.linearCheck = true ∨ cell8348.check = true :=
  Or.inl (by decide +kernel)

def cell8349 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 13, 14], ![84, 276, 324, 324, 348], 13089970/10^8, 207327604/10^8⟩
theorem cell8349_ok : cell8349.linearCheck = true ∨ cell8349.check = true :=
  Or.inr (by decide +kernel)

def cell8350 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 13, 15], ![84, 276, 324, 324, 372], 13089970/10^8, 194568593/10^8⟩
theorem cell8350_ok : cell8350.linearCheck = true ∨ cell8350.check = true :=
  Or.inr (by decide +kernel)

def cell8351 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 14, 14], ![84, 276, 324, 348, 348], 13089970/10^8, 201044469/10^8⟩
theorem cell8351_ok : cell8351.linearCheck = true ∨ cell8351.check = true :=
  Or.inr (by decide +kernel)

def cell8352 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 14, 15], ![84, 276, 324, 348, 372], 13089970/10^8, 191331141/10^8⟩
theorem cell8352_ok : cell8352.linearCheck = true ∨ cell8352.check = true :=
  Or.inr (by decide +kernel)

def cell8353 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 14, 16], ![84, 276, 324, 348, 396], 13089970/10^8, 178355400/10^8⟩
theorem cell8353_ok : cell8353.linearCheck = true ∨ cell8353.check = true :=
  Or.inl (by decide +kernel)

def cell8354 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 14, 17], ![84, 276, 324, 348, 420], 13089970/10^8, 162341964/10^8⟩
theorem cell8354_ok : cell8354.linearCheck = true ∨ cell8354.check = true :=
  Or.inl (by decide +kernel)

def cell8355 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 15, 15], ![84, 276, 324, 372, 372], 13089970/10^8, 184822347/10^8⟩
theorem cell8355_ok : cell8355.linearCheck = true ∨ cell8355.check = true :=
  Or.inr (by decide +kernel)

def cell8356 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 15, 16], ![84, 276, 324, 372, 396], 13089970/10^8, 175153841/10^8⟩
theorem cell8356_ok : cell8356.linearCheck = true ∨ cell8356.check = true :=
  Or.inl (by decide +kernel)

def cell8357 : QuadraticCell :=
  ⟨24, ![3, 11, 13, 15, 17], ![84, 276, 324, 372, 420], 13089970/10^8, 162491527/10^8⟩
theorem cell8357_ok : cell8357.linearCheck = true ∨ cell8357.check = true :=
  Or.inl (by decide +kernel)

def cell8358 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 14, 16], ![84, 276, 348, 348, 396], 13089970/10^8, 181946827/10^8⟩
theorem cell8358_ok : cell8358.linearCheck = true ∨ cell8358.check = true :=
  Or.inr (by decide +kernel)

def cell8359 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 14, 17], ![84, 276, 348, 348, 420], 13089970/10^8, 169152817/10^8⟩
theorem cell8359_ok : cell8359.linearCheck = true ∨ cell8359.check = true :=
  Or.inl (by decide +kernel)

def cell8360 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 14, 18], ![84, 276, 348, 348, 444], 13089970/10^8, 153464796/10^8⟩
theorem cell8360_ok : cell8360.linearCheck = true ∨ cell8360.check = true :=
  Or.inl (by decide +kernel)

def cell8361 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 14, 19], ![84, 276, 348, 348, 468], 13089970/10^8, 135151273/10^8⟩
theorem cell8361_ok : cell8361.linearCheck = true ∨ cell8361.check = true :=
  Or.inl (by decide +kernel)

def cell8362 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 15, 16], ![84, 276, 348, 372, 396], 13089970/10^8, 182453808/10^8⟩
theorem cell8362_ok : cell8362.linearCheck = true ∨ cell8362.check = true :=
  Or.inr (by decide +kernel)

def cell8363 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 15, 17], ![84, 276, 348, 372, 420], 13089970/10^8, 173140935/10^8⟩
theorem cell8363_ok : cell8363.linearCheck = true ∨ cell8363.check = true :=
  Or.inl (by decide +kernel)

def cell8364 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 15, 18], ![84, 276, 348, 372, 444], 13089970/10^8, 160873599/10^8⟩
theorem cell8364_ok : cell8364.linearCheck = true ∨ cell8364.check = true :=
  Or.inl (by decide +kernel)

def cell8365 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 15, 19], ![84, 276, 348, 372, 468], 13089970/10^8, 145863708/10^8⟩
theorem cell8365_ok : cell8365.linearCheck = true ∨ cell8365.check = true :=
  Or.inl (by decide +kernel)

def cell8366 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 16, 18], ![84, 276, 348, 396, 444], 13089970/10^8, 165650545/10^8⟩
theorem cell8366_ok : cell8366.linearCheck = true ∨ cell8366.check = true :=
  Or.inl (by decide +kernel)

def cell8367 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 16, 19], ![84, 276, 348, 396, 468], 13089970/10^8, 154271750/10^8⟩
theorem cell8367_ok : cell8367.linearCheck = true ∨ cell8367.check = true :=
  Or.inl (by decide +kernel)

def cell8368 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 17, 18], ![84, 276, 348, 420, 444], 13089970/10^8, 167703642/10^8⟩
theorem cell8368_ok : cell8368.linearCheck = true ∨ cell8368.check = true :=
  Or.inl (by decide +kernel)

def cell8369 : QuadraticCell :=
  ⟨24, ![3, 11, 14, 17, 19], ![84, 276, 348, 420, 468], 13089970/10^8, 160201577/10^8⟩
theorem cell8369_ok : cell8369.linearCheck = true ∨ cell8369.check = true :=
  Or.inl (by decide +kernel)

def cell8370 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 15, 16], ![84, 276, 372, 372, 396], 13089970/10^8, 186647001/10^8⟩
theorem cell8370_ok : cell8370.linearCheck = true ∨ cell8370.check = true :=
  Or.inr (by decide +kernel)

def cell8371 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 15, 17], ![84, 276, 372, 372, 420], 13089970/10^8, 180847611/10^8⟩
theorem cell8371_ok : cell8371.linearCheck = true ∨ cell8371.check = true :=
  Or.inr (by decide +kernel)

def cell8372 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 15, 18], ![84, 276, 372, 372, 444], 13089970/10^8, 171965557/10^8⟩
theorem cell8372_ok : cell8372.linearCheck = true ∨ cell8372.check = true :=
  Or.inl (by decide +kernel)

def cell8373 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 15, 19], ![84, 276, 372, 372, 468], 13089970/10^8, 160154747/10^8⟩
theorem cell8373_ok : cell8373.linearCheck = true ∨ cell8373.check = true :=
  Or.inl (by decide +kernel)

def cell8374 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 16, 18], ![84, 276, 372, 396, 444], 13089970/10^8, 180134578/10^8⟩
theorem cell8374_ok : cell8374.linearCheck = true ∨ cell8374.check = true :=
  Or.inr (by decide +kernel)

def cell8375 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 16, 19], ![84, 276, 372, 396, 468], 13089970/10^8, 171725419/10^8⟩
theorem cell8375_ok : cell8375.linearCheck = true ∨ cell8375.check = true :=
  Or.inl (by decide +kernel)

def cell8376 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 17, 18], ![84, 276, 372, 420, 444], 13089970/10^8, 185238329/10^8⟩
theorem cell8376_ok : cell8376.linearCheck = true ∨ cell8376.check = true :=
  Or.inr (by decide +kernel)

def cell8377 : QuadraticCell :=
  ⟨24, ![3, 11, 15, 17, 19], ![84, 276, 372, 420, 468], 13089970/10^8, 180373933/10^8⟩
theorem cell8377_ok : cell8377.linearCheck = true ∨ cell8377.check = true :=
  Or.inr (by decide +kernel)

def cell8378 : QuadraticCell :=
  ⟨24, ![3, 11, 16, 16, 18], ![84, 276, 396, 396, 444], 13089970/10^8, 191540456/10^8⟩
theorem cell8378_ok : cell8378.linearCheck = true ∨ cell8378.check = true :=
  Or.inr (by decide +kernel)

def cell8379 : QuadraticCell :=
  ⟨24, ![3, 11, 16, 16, 19], ![84, 276, 396, 396, 468], 13089970/10^8, 186259665/10^8⟩
theorem cell8379_ok : cell8379.linearCheck = true ∨ cell8379.check = true :=
  Or.inr (by decide +kernel)

def cell8380 : QuadraticCell :=
  ⟨24, ![3, 11, 16, 17, 18], ![84, 276, 396, 420, 444], 13089970/10^8, 199672341/10^8⟩
theorem cell8380_ok : cell8380.linearCheck = true ∨ cell8380.check = true :=
  Or.inr (by decide +kernel)

def cell8381 : QuadraticCell :=
  ⟨24, ![3, 11, 16, 17, 19], ![84, 276, 396, 420, 468], 13089970/10^8, 197621669/10^8⟩
theorem cell8381_ok : cell8381.linearCheck = true ∨ cell8381.check = true :=
  Or.inr (by decide +kernel)

def cell8382 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 14, 14], ![84, 300, 300, 348, 348], 13089970/10^8, 207711407/10^8⟩
theorem cell8382_ok : cell8382.linearCheck = true ∨ cell8382.check = true :=
  Or.inr (by decide +kernel)

def cell8383 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 14, 15], ![84, 300, 300, 348, 372], 13089970/10^8, 197778045/10^8⟩
theorem cell8383_ok : cell8383.linearCheck = true ∨ cell8383.check = true :=
  Or.inr (by decide +kernel)

def cell8384 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 14, 16], ![84, 300, 300, 348, 396], 13089970/10^8, 184490971/10^8⟩
theorem cell8384_ok : cell8384.linearCheck = true ∨ cell8384.check = true :=
  Or.inr (by decide +kernel)

def cell8385 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 14, 17], ![84, 300, 300, 348, 420], 13089970/10^8, 168084684/10^8⟩
theorem cell8385_ok : cell8385.linearCheck = true ∨ cell8385.check = true :=
  Or.inl (by decide +kernel)

def cell8386 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 15, 15], ![84, 300, 300, 372, 372], 13089970/10^8, 190922100/10^8⟩
theorem cell8386_ok : cell8386.linearCheck = true ∨ cell8386.check = true :=
  Or.inr (by decide +kernel)

def cell8387 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 15, 16], ![84, 300, 300, 372, 396], 13089970/10^8, 180799715/10^8⟩
theorem cell8387_ok : cell8387.linearCheck = true ∨ cell8387.check = true :=
  Or.inr (by decide +kernel)

def cell8388 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 15, 17], ![84, 300, 300, 372, 420], 13089970/10^8, 167584138/10^8⟩
theorem cell8388_ok : cell8388.linearCheck = true ∨ cell8388.check = true :=
  Or.inl (by decide +kernel)

def cell8389 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 16, 16], ![84, 300, 300, 396, 396], 13089970/10^8, 174036756/10^8⟩
theorem cell8389_ok : cell8389.linearCheck = true ∨ cell8389.check = true :=
  Or.inl (by decide +kernel)

def cell8390 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 16, 17], ![84, 300, 300, 396, 420], 13089970/10^8, 164320491/10^8⟩
theorem cell8390_ok : cell8390.linearCheck = true ∨ cell8390.check = true :=
  Or.inl (by decide +kernel)

def cell8391 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 16, 18], ![84, 300, 300, 396, 444], 13089970/10^8, 151821849/10^8⟩
theorem cell8391_ok : cell8391.linearCheck = true ∨ cell8391.check = true :=
  Or.inl (by decide +kernel)

def cell8392 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 16, 19], ![84, 300, 300, 396, 468], 13089970/10^8, 136762641/10^8⟩
theorem cell8392_ok : cell8392.linearCheck = true ∨ cell8392.check = true :=
  Or.inl (by decide +kernel)

def cell8393 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 17, 17], ![84, 300, 300, 420, 420], 13089970/10^8, 158355999/10^8⟩
theorem cell8393_ok : cell8393.linearCheck = true ∨ cell8393.check = true :=
  Or.inl (by decide +kernel)

def cell8394 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 17, 18], ![84, 300, 300, 420, 444], 13089970/10^8, 149805866/10^8⟩
theorem cell8394_ok : cell8394.linearCheck = true ∨ cell8394.check = true :=
  Or.inl (by decide +kernel)

def cell8395 : QuadraticCell :=
  ⟨24, ![3, 12, 12, 17, 19], ![84, 300, 300, 420, 468], 13089970/10^8, 138839143/10^8⟩
theorem cell8395_ok : cell8395.linearCheck = true ∨ cell8395.check = true :=
  Or.inl (by decide +kernel)

def cell8396 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 14, 14], ![84, 300, 324, 348, 348], 13089970/10^8, 211261677/10^8⟩
theorem cell8396_ok : cell8396.linearCheck = true ∨ cell8396.check = true :=
  Or.inr (by decide +kernel)

def cell8397 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 14, 15], ![84, 300, 324, 348, 372], 13089970/10^8, 204411317/10^8⟩
theorem cell8397_ok : cell8397.linearCheck = true ∨ cell8397.check = true :=
  Or.inr (by decide +kernel)

def cell8398 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 14, 16], ![84, 300, 324, 348, 396], 13089970/10^8, 194083779/10^8⟩
theorem cell8398_ok : cell8398.linearCheck = true ∨ cell8398.check = true :=
  Or.inr (by decide +kernel)

def cell8399 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 14, 17], ![84, 300, 324, 348, 420], 13089970/10^8, 180459245/10^8⟩
theorem cell8399_ok : cell8399.linearCheck = true ∨ cell8399.check = true :=
  Or.inr (by decide +kernel)

def cell8400 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 15, 15], ![84, 300, 324, 372, 372], 13089970/10^8, 200747214/10^8⟩
theorem cell8400_ok : cell8400.linearCheck = true ∨ cell8400.check = true :=
  Or.inr (by decide +kernel)

def cell8401 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 15, 16], ![84, 300, 324, 372, 396], 13089970/10^8, 193650447/10^8⟩
theorem cell8401_ok : cell8401.linearCheck = true ∨ cell8401.check = true :=
  Or.inr (by decide +kernel)

def cell8402 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 15, 17], ![84, 300, 324, 372, 420], 13089970/10^8, 183242696/10^8⟩
theorem cell8402_ok : cell8402.linearCheck = true ∨ cell8402.check = true :=
  Or.inr (by decide +kernel)

def cell8403 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 16, 16], ![84, 300, 324, 396, 396], 13089970/10^8, 189906593/10^8⟩
theorem cell8403_ok : cell8403.linearCheck = true ∨ cell8403.check = true :=
  Or.inr (by decide +kernel)

def cell8404 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 16, 17], ![84, 300, 324, 396, 420], 13089970/10^8, 182916454/10^8⟩
theorem cell8404_ok : cell8404.linearCheck = true ∨ cell8404.check = true :=
  Or.inr (by decide +kernel)

def cell8405 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 16, 18], ![84, 300, 324, 396, 444], 13089970/10^8, 172800003/10^8⟩
theorem cell8405_ok : cell8405.linearCheck = true ∨ cell8405.check = true :=
  Or.inl (by decide +kernel)

def cell8406 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 16, 19], ![84, 300, 324, 396, 468], 13089970/10^8, 159730984/10^8⟩
theorem cell8406_ok : cell8406.linearCheck = true ∨ cell8406.check = true :=
  Or.inl (by decide +kernel)

def cell8407 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 17, 17], ![84, 300, 324, 420, 420], 13089970/10^8, 179486243/10^8⟩
theorem cell8407_ok : cell8407.linearCheck = true ∨ cell8407.check = true :=
  Or.inl (by decide +kernel)

def cell8408 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 17, 18], ![84, 300, 324, 420, 444], 13089970/10^8, 173012277/10^8⟩
theorem cell8408_ok : cell8408.linearCheck = true ∨ cell8408.check = true :=
  Or.inl (by decide +kernel)

def cell8409 : QuadraticCell :=
  ⟨24, ![3, 12, 13, 17, 19], ![84, 300, 324, 420, 468], 13089970/10^8, 163608552/10^8⟩
theorem cell8409_ok : cell8409.linearCheck = true ∨ cell8409.check = true :=
  Or.inl (by decide +kernel)

def cell8410 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 14, 16], ![84, 300, 348, 348, 396], 13089970/10^8, 200356872/10^8⟩
theorem cell8410_ok : cell8410.linearCheck = true ∨ cell8410.check = true :=
  Or.inr (by decide +kernel)

def cell8411 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 14, 17], ![84, 300, 348, 348, 420], 13089970/10^8, 189746319/10^8⟩
theorem cell8411_ok : cell8411.linearCheck = true ∨ cell8411.check = true :=
  Or.inr (by decide +kernel)

def cell8412 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 14, 18], ![84, 300, 348, 348, 444], 13089970/10^8, 175904615/10^8⟩
theorem cell8412_ok : cell8412.linearCheck = true ∨ cell8412.check = true :=
  Or.inl (by decide +kernel)

def cell8413 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 14, 19], ![84, 300, 348, 348, 468], 13089970/10^8, 159072609/10^8⟩
theorem cell8413_ok : cell8413.linearCheck = true ∨ cell8413.check = true :=
  Or.inl (by decide +kernel)

def cell8414 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 15, 16], ![84, 300, 348, 372, 396], 13089970/10^8, 203202814/10^8⟩
theorem cell8414_ok : cell8414.linearCheck = true ∨ cell8414.check = true :=
  Or.inr (by decide +kernel)

def cell8415 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 15, 17], ![84, 300, 348, 372, 420], 13089970/10^8, 195786968/10^8⟩
theorem cell8415_ok : cell8415.linearCheck = true ∨ cell8415.check = true :=
  Or.inr (by decide +kernel)

def cell8416 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 15, 18], ![84, 300, 348, 372, 444], 13089970/10^8, 185027209/10^8⟩
theorem cell8416_ok : cell8416.linearCheck = true ∨ cell8416.check = true :=
  Or.inr (by decide +kernel)

def cell8417 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 15, 19], ![84, 300, 348, 372, 468], 13089970/10^8, 171108775/10^8⟩
theorem cell8417_ok : cell8417.linearCheck = true ∨ cell8417.check = true :=
  Or.inl (by decide +kernel)

def cell8418 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 16, 16], ![84, 300, 348, 396, 396], 13089970/10^8, 202572866/10^8⟩
theorem cell8418_ok : cell8418.linearCheck = true ∨ cell8418.check = true :=
  Or.inr (by decide +kernel)

def cell8419 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 16, 17], ![84, 300, 348, 396, 420], 13089970/10^8, 198477818/10^8⟩
theorem cell8419_ok : cell8419.linearCheck = true ∨ cell8419.check = true :=
  Or.inr (by decide +kernel)

def cell8420 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 16, 18], ![84, 300, 348, 396, 444], 13089970/10^8, 190987800/10^8⟩
theorem cell8420_ok : cell8420.linearCheck = true ∨ cell8420.check = true :=
  Or.inr (by decide +kernel)

def cell8421 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 16, 19], ![84, 300, 348, 396, 468], 13089970/10^8, 180231095/10^8⟩
theorem cell8421_ok : cell8421.linearCheck = true ∨ cell8421.check = true :=
  Or.inr (by decide +kernel)

def cell8422 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 17, 17], ![84, 300, 348, 420, 420], 13089970/10^8, 197772823/10^8⟩
theorem cell8422_ok : cell8422.linearCheck = true ∨ cell8422.check = true :=
  Or.inr (by decide +kernel)

def cell8423 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 17, 18], ![84, 300, 348, 420, 444], 13089970/10^8, 193684046/10^8⟩
theorem cell8423_ok : cell8423.linearCheck = true ∨ cell8423.check = true :=
  Or.inr (by decide +kernel)

def cell8424 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 17, 19], ![84, 300, 348, 420, 468], 13089970/10^8, 186281459/10^8⟩
theorem cell8424_ok : cell8424.linearCheck = true ∨ cell8424.check = true :=
  Or.inr (by decide +kernel)

def cell8425 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 18, 18], ![84, 300, 348, 444, 444], 13089970/10^8, 193069669/10^8⟩
theorem cell8425_ok : cell8425.linearCheck = true ∨ cell8425.check = true :=
  Or.inr (by decide +kernel)

def cell8426 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 18, 19], ![84, 300, 348, 444, 468], 13089970/10^8, 189155211/10^8⟩
theorem cell8426_ok : cell8426.linearCheck = true ∨ cell8426.check = true :=
  Or.inr (by decide +kernel)

def cell8427 : QuadraticCell :=
  ⟨24, ![3, 12, 14, 19, 19], ![84, 300, 348, 468, 468], 13089970/10^8, 188802695/10^8⟩
theorem cell8427_ok : cell8427.linearCheck = true ∨ cell8427.check = true :=
  Or.inr (by decide +kernel)

def cell8428 : QuadraticCell :=
  ⟨24, ![3, 12, 15, 15, 16], ![84, 300, 372, 372, 396], 13089970/10^8, 209291322/10^8⟩
theorem cell8428_ok : cell8428.linearCheck = true ∨ cell8428.check = true :=
  Or.inr (by decide +kernel)

def cell8429 : QuadraticCell :=
  ⟨24, ![3, 12, 15, 15, 17], ![84, 300, 372, 372, 420], 13089970/10^8, 204998476/10^8⟩
theorem cell8429_ok : cell8429.linearCheck = true ∨ cell8429.check = true :=
  Or.inr (by decide +kernel)

def cell8430 : QuadraticCell :=
  ⟨24, ![3, 12, 15, 15, 18], ![84, 300, 372, 372, 444], 13089970/10^8, 197207174/10^8⟩
theorem cell8430_ok : cell8430.linearCheck = true ∨ cell8430.check = true :=
  Or.inr (by decide +kernel)

def cell8431 : QuadraticCell :=
  ⟨24, ![3, 12, 15, 15, 19], ![84, 300, 372, 372, 468], 13089970/10^8, 186051868/10^8⟩
theorem cell8431_ok : cell8431.linearCheck = true ∨ cell8431.check = true :=
  Or.inr (by decide +kernel)

def cell8432 : QuadraticCell :=
  ⟨24, ![3, 12, 15, 16, 16], ![84, 300, 372, 396, 396], 13089970/10^8, 211810683/10^8⟩
theorem cell8432_ok : cell8432.linearCheck = true ∨ cell8432.check = true :=
  Or.inr (by decide +kernel)

def cell8433 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 14, 14], ![84, 324, 324, 348, 348], 13089970/10^8, 217903489/10^8⟩
theorem cell8433_ok : cell8433.linearCheck = true ∨ cell8433.check = true :=
  Or.inr (by decide +kernel)

def cell8434 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 14, 15], ![84, 324, 324, 348, 372], 13089970/10^8, 214043885/10^8⟩
theorem cell8434_ok : cell8434.linearCheck = true ∨ cell8434.check = true :=
  Or.inr (by decide +kernel)

def cell8435 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 14, 16], ![84, 324, 324, 348, 396], 13089970/10^8, 206550417/10^8⟩
theorem cell8435_ok : cell8435.linearCheck = true ∨ cell8435.check = true :=
  Or.inr (by decide +kernel)

def cell8436 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 14, 17], ![84, 324, 324, 348, 420], 13089970/10^8, 195554556/10^8⟩
theorem cell8436_ok : cell8436.linearCheck = true ∨ cell8436.check = true :=
  Or.inr (by decide +kernel)

def cell8437 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 15, 15], ![84, 324, 324, 372, 372], 13089970/10^8, 213332150/10^8⟩
theorem cell8437_ok : cell8437.linearCheck = true ∨ cell8437.check = true :=
  Or.inr (by decide +kernel)

def cell8438 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 15, 16], ![84, 324, 324, 372, 396], 13089970/10^8, 208986653/10^8⟩
theorem cell8438_ok : cell8438.linearCheck = true ∨ cell8438.check = true :=
  Or.inr (by decide +kernel)

def cell8439 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 15, 17], ![84, 324, 324, 372, 420], 13089970/10^8, 201082806/10^8⟩
theorem cell8439_ok : cell8439.linearCheck = true ∨ cell8439.check = true :=
  Or.inr (by decide +kernel)

def cell8440 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 16, 16], ![84, 324, 324, 396, 396], 13089970/10^8, 207853802/10^8⟩
theorem cell8440_ok : cell8440.linearCheck = true ∨ cell8440.check = true :=
  Or.inr (by decide +kernel)

def cell8441 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 16, 17], ![84, 324, 324, 396, 420], 13089970/10^8, 203171360/10^8⟩
theorem cell8441_ok : cell8441.linearCheck = true ∨ cell8441.check = true :=
  Or.inr (by decide +kernel)

def cell8442 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 16, 18], ![84, 324, 324, 396, 444], 13089970/10^8, 195019935/10^8⟩
theorem cell8442_ok : cell8442.linearCheck = true ∨ cell8442.check = true :=
  Or.inr (by decide +kernel)

def cell8443 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 16, 19], ![84, 324, 324, 396, 468], 13089970/10^8, 183539972/10^8⟩
theorem cell8443_ok : cell8443.linearCheck = true ∨ cell8443.check = true :=
  Or.inr (by decide +kernel)

def cell8444 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 17, 17], ![84, 324, 324, 420, 420], 13089970/10^8, 201784457/10^8⟩
theorem cell8444_ok : cell8444.linearCheck = true ∨ cell8444.check = true :=
  Or.inr (by decide +kernel)

def cell8445 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 17, 18], ![84, 324, 324, 420, 444], 13089970/10^8, 196945844/10^8⟩
theorem cell8445_ok : cell8445.linearCheck = true ∨ cell8445.check = true :=
  Or.inr (by decide +kernel)

def cell8446 : QuadraticCell :=
  ⟨24, ![3, 13, 13, 17, 19], ![84, 324, 324, 420, 468], 13089970/10^8, 188738379/10^8⟩
theorem cell8446_ok : cell8446.linearCheck = true ∨ cell8446.check = true :=
  Or.inr (by decide +kernel)

def cell8447 : QuadraticCell :=
  ⟨24, ![3, 13, 14, 14, 17], ![84, 324, 348, 348, 420], 13089970/10^8, 207355337/10^8⟩
theorem cell8447_ok : cell8447.linearCheck = true ∨ cell8447.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell8064, cell8065, cell8066, cell8067, cell8068, cell8069, cell8070, cell8071, cell8072, cell8073, cell8074, cell8075]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8064_ok
  · exact cell8065_ok
  · exact cell8066_ok
  · exact cell8067_ok
  · exact cell8068_ok
  · exact cell8069_ok
  · exact cell8070_ok
  · exact cell8071_ok
  · exact cell8072_ok
  · exact cell8073_ok
  · exact cell8074_ok
  · exact cell8075_ok

def part1 : List QuadraticCell := [cell8076, cell8077, cell8078, cell8079, cell8080, cell8081, cell8082, cell8083, cell8084, cell8085, cell8086, cell8087]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8076_ok
  · exact cell8077_ok
  · exact cell8078_ok
  · exact cell8079_ok
  · exact cell8080_ok
  · exact cell8081_ok
  · exact cell8082_ok
  · exact cell8083_ok
  · exact cell8084_ok
  · exact cell8085_ok
  · exact cell8086_ok
  · exact cell8087_ok

def part2 : List QuadraticCell := [cell8088, cell8089, cell8090, cell8091, cell8092, cell8093, cell8094, cell8095, cell8096, cell8097, cell8098, cell8099]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8088_ok
  · exact cell8089_ok
  · exact cell8090_ok
  · exact cell8091_ok
  · exact cell8092_ok
  · exact cell8093_ok
  · exact cell8094_ok
  · exact cell8095_ok
  · exact cell8096_ok
  · exact cell8097_ok
  · exact cell8098_ok
  · exact cell8099_ok

def part3 : List QuadraticCell := [cell8100, cell8101, cell8102, cell8103, cell8104, cell8105, cell8106, cell8107, cell8108, cell8109, cell8110, cell8111]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8100_ok
  · exact cell8101_ok
  · exact cell8102_ok
  · exact cell8103_ok
  · exact cell8104_ok
  · exact cell8105_ok
  · exact cell8106_ok
  · exact cell8107_ok
  · exact cell8108_ok
  · exact cell8109_ok
  · exact cell8110_ok
  · exact cell8111_ok

def part4 : List QuadraticCell := [cell8112, cell8113, cell8114, cell8115, cell8116, cell8117, cell8118, cell8119, cell8120, cell8121, cell8122, cell8123]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8112_ok
  · exact cell8113_ok
  · exact cell8114_ok
  · exact cell8115_ok
  · exact cell8116_ok
  · exact cell8117_ok
  · exact cell8118_ok
  · exact cell8119_ok
  · exact cell8120_ok
  · exact cell8121_ok
  · exact cell8122_ok
  · exact cell8123_ok

def part5 : List QuadraticCell := [cell8124, cell8125, cell8126, cell8127, cell8128, cell8129, cell8130, cell8131, cell8132, cell8133, cell8134, cell8135]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8124_ok
  · exact cell8125_ok
  · exact cell8126_ok
  · exact cell8127_ok
  · exact cell8128_ok
  · exact cell8129_ok
  · exact cell8130_ok
  · exact cell8131_ok
  · exact cell8132_ok
  · exact cell8133_ok
  · exact cell8134_ok
  · exact cell8135_ok

def part6 : List QuadraticCell := [cell8136, cell8137, cell8138, cell8139, cell8140, cell8141, cell8142, cell8143, cell8144, cell8145, cell8146, cell8147]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8136_ok
  · exact cell8137_ok
  · exact cell8138_ok
  · exact cell8139_ok
  · exact cell8140_ok
  · exact cell8141_ok
  · exact cell8142_ok
  · exact cell8143_ok
  · exact cell8144_ok
  · exact cell8145_ok
  · exact cell8146_ok
  · exact cell8147_ok

def part7 : List QuadraticCell := [cell8148, cell8149, cell8150, cell8151, cell8152, cell8153, cell8154, cell8155, cell8156, cell8157, cell8158, cell8159]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8148_ok
  · exact cell8149_ok
  · exact cell8150_ok
  · exact cell8151_ok
  · exact cell8152_ok
  · exact cell8153_ok
  · exact cell8154_ok
  · exact cell8155_ok
  · exact cell8156_ok
  · exact cell8157_ok
  · exact cell8158_ok
  · exact cell8159_ok

def part8 : List QuadraticCell := [cell8160, cell8161, cell8162, cell8163, cell8164, cell8165, cell8166, cell8167, cell8168, cell8169, cell8170, cell8171]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8160_ok
  · exact cell8161_ok
  · exact cell8162_ok
  · exact cell8163_ok
  · exact cell8164_ok
  · exact cell8165_ok
  · exact cell8166_ok
  · exact cell8167_ok
  · exact cell8168_ok
  · exact cell8169_ok
  · exact cell8170_ok
  · exact cell8171_ok

def part9 : List QuadraticCell := [cell8172, cell8173, cell8174, cell8175, cell8176, cell8177, cell8178, cell8179, cell8180, cell8181, cell8182, cell8183]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8172_ok
  · exact cell8173_ok
  · exact cell8174_ok
  · exact cell8175_ok
  · exact cell8176_ok
  · exact cell8177_ok
  · exact cell8178_ok
  · exact cell8179_ok
  · exact cell8180_ok
  · exact cell8181_ok
  · exact cell8182_ok
  · exact cell8183_ok

def part10 : List QuadraticCell := [cell8184, cell8185, cell8186, cell8187, cell8188, cell8189, cell8190, cell8191, cell8192, cell8193, cell8194, cell8195]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8184_ok
  · exact cell8185_ok
  · exact cell8186_ok
  · exact cell8187_ok
  · exact cell8188_ok
  · exact cell8189_ok
  · exact cell8190_ok
  · exact cell8191_ok
  · exact cell8192_ok
  · exact cell8193_ok
  · exact cell8194_ok
  · exact cell8195_ok

def part11 : List QuadraticCell := [cell8196, cell8197, cell8198, cell8199, cell8200, cell8201, cell8202, cell8203, cell8204, cell8205, cell8206, cell8207]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8196_ok
  · exact cell8197_ok
  · exact cell8198_ok
  · exact cell8199_ok
  · exact cell8200_ok
  · exact cell8201_ok
  · exact cell8202_ok
  · exact cell8203_ok
  · exact cell8204_ok
  · exact cell8205_ok
  · exact cell8206_ok
  · exact cell8207_ok

def part12 : List QuadraticCell := [cell8208, cell8209, cell8210, cell8211, cell8212, cell8213, cell8214, cell8215, cell8216, cell8217, cell8218, cell8219]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8208_ok
  · exact cell8209_ok
  · exact cell8210_ok
  · exact cell8211_ok
  · exact cell8212_ok
  · exact cell8213_ok
  · exact cell8214_ok
  · exact cell8215_ok
  · exact cell8216_ok
  · exact cell8217_ok
  · exact cell8218_ok
  · exact cell8219_ok

def part13 : List QuadraticCell := [cell8220, cell8221, cell8222, cell8223, cell8224, cell8225, cell8226, cell8227, cell8228, cell8229, cell8230, cell8231]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8220_ok
  · exact cell8221_ok
  · exact cell8222_ok
  · exact cell8223_ok
  · exact cell8224_ok
  · exact cell8225_ok
  · exact cell8226_ok
  · exact cell8227_ok
  · exact cell8228_ok
  · exact cell8229_ok
  · exact cell8230_ok
  · exact cell8231_ok

def part14 : List QuadraticCell := [cell8232, cell8233, cell8234, cell8235, cell8236, cell8237, cell8238, cell8239, cell8240, cell8241, cell8242, cell8243]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8232_ok
  · exact cell8233_ok
  · exact cell8234_ok
  · exact cell8235_ok
  · exact cell8236_ok
  · exact cell8237_ok
  · exact cell8238_ok
  · exact cell8239_ok
  · exact cell8240_ok
  · exact cell8241_ok
  · exact cell8242_ok
  · exact cell8243_ok

def part15 : List QuadraticCell := [cell8244, cell8245, cell8246, cell8247, cell8248, cell8249, cell8250, cell8251, cell8252, cell8253, cell8254, cell8255]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8244_ok
  · exact cell8245_ok
  · exact cell8246_ok
  · exact cell8247_ok
  · exact cell8248_ok
  · exact cell8249_ok
  · exact cell8250_ok
  · exact cell8251_ok
  · exact cell8252_ok
  · exact cell8253_ok
  · exact cell8254_ok
  · exact cell8255_ok

def part16 : List QuadraticCell := [cell8256, cell8257, cell8258, cell8259, cell8260, cell8261, cell8262, cell8263, cell8264, cell8265, cell8266, cell8267]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8256_ok
  · exact cell8257_ok
  · exact cell8258_ok
  · exact cell8259_ok
  · exact cell8260_ok
  · exact cell8261_ok
  · exact cell8262_ok
  · exact cell8263_ok
  · exact cell8264_ok
  · exact cell8265_ok
  · exact cell8266_ok
  · exact cell8267_ok

def part17 : List QuadraticCell := [cell8268, cell8269, cell8270, cell8271, cell8272, cell8273, cell8274, cell8275, cell8276, cell8277, cell8278, cell8279]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8268_ok
  · exact cell8269_ok
  · exact cell8270_ok
  · exact cell8271_ok
  · exact cell8272_ok
  · exact cell8273_ok
  · exact cell8274_ok
  · exact cell8275_ok
  · exact cell8276_ok
  · exact cell8277_ok
  · exact cell8278_ok
  · exact cell8279_ok

def part18 : List QuadraticCell := [cell8280, cell8281, cell8282, cell8283, cell8284, cell8285, cell8286, cell8287, cell8288, cell8289, cell8290, cell8291]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8280_ok
  · exact cell8281_ok
  · exact cell8282_ok
  · exact cell8283_ok
  · exact cell8284_ok
  · exact cell8285_ok
  · exact cell8286_ok
  · exact cell8287_ok
  · exact cell8288_ok
  · exact cell8289_ok
  · exact cell8290_ok
  · exact cell8291_ok

def part19 : List QuadraticCell := [cell8292, cell8293, cell8294, cell8295, cell8296, cell8297, cell8298, cell8299, cell8300, cell8301, cell8302, cell8303]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8292_ok
  · exact cell8293_ok
  · exact cell8294_ok
  · exact cell8295_ok
  · exact cell8296_ok
  · exact cell8297_ok
  · exact cell8298_ok
  · exact cell8299_ok
  · exact cell8300_ok
  · exact cell8301_ok
  · exact cell8302_ok
  · exact cell8303_ok

def part20 : List QuadraticCell := [cell8304, cell8305, cell8306, cell8307, cell8308, cell8309, cell8310, cell8311, cell8312, cell8313, cell8314, cell8315]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8304_ok
  · exact cell8305_ok
  · exact cell8306_ok
  · exact cell8307_ok
  · exact cell8308_ok
  · exact cell8309_ok
  · exact cell8310_ok
  · exact cell8311_ok
  · exact cell8312_ok
  · exact cell8313_ok
  · exact cell8314_ok
  · exact cell8315_ok

def part21 : List QuadraticCell := [cell8316, cell8317, cell8318, cell8319, cell8320, cell8321, cell8322, cell8323, cell8324, cell8325, cell8326, cell8327]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8316_ok
  · exact cell8317_ok
  · exact cell8318_ok
  · exact cell8319_ok
  · exact cell8320_ok
  · exact cell8321_ok
  · exact cell8322_ok
  · exact cell8323_ok
  · exact cell8324_ok
  · exact cell8325_ok
  · exact cell8326_ok
  · exact cell8327_ok

def part22 : List QuadraticCell := [cell8328, cell8329, cell8330, cell8331, cell8332, cell8333, cell8334, cell8335, cell8336, cell8337, cell8338, cell8339]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8328_ok
  · exact cell8329_ok
  · exact cell8330_ok
  · exact cell8331_ok
  · exact cell8332_ok
  · exact cell8333_ok
  · exact cell8334_ok
  · exact cell8335_ok
  · exact cell8336_ok
  · exact cell8337_ok
  · exact cell8338_ok
  · exact cell8339_ok

def part23 : List QuadraticCell := [cell8340, cell8341, cell8342, cell8343, cell8344, cell8345, cell8346, cell8347, cell8348, cell8349, cell8350, cell8351]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8340_ok
  · exact cell8341_ok
  · exact cell8342_ok
  · exact cell8343_ok
  · exact cell8344_ok
  · exact cell8345_ok
  · exact cell8346_ok
  · exact cell8347_ok
  · exact cell8348_ok
  · exact cell8349_ok
  · exact cell8350_ok
  · exact cell8351_ok

def part24 : List QuadraticCell := [cell8352, cell8353, cell8354, cell8355, cell8356, cell8357, cell8358, cell8359, cell8360, cell8361, cell8362, cell8363]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8352_ok
  · exact cell8353_ok
  · exact cell8354_ok
  · exact cell8355_ok
  · exact cell8356_ok
  · exact cell8357_ok
  · exact cell8358_ok
  · exact cell8359_ok
  · exact cell8360_ok
  · exact cell8361_ok
  · exact cell8362_ok
  · exact cell8363_ok

def part25 : List QuadraticCell := [cell8364, cell8365, cell8366, cell8367, cell8368, cell8369, cell8370, cell8371, cell8372, cell8373, cell8374, cell8375]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8364_ok
  · exact cell8365_ok
  · exact cell8366_ok
  · exact cell8367_ok
  · exact cell8368_ok
  · exact cell8369_ok
  · exact cell8370_ok
  · exact cell8371_ok
  · exact cell8372_ok
  · exact cell8373_ok
  · exact cell8374_ok
  · exact cell8375_ok

def part26 : List QuadraticCell := [cell8376, cell8377, cell8378, cell8379, cell8380, cell8381, cell8382, cell8383, cell8384, cell8385, cell8386, cell8387]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8376_ok
  · exact cell8377_ok
  · exact cell8378_ok
  · exact cell8379_ok
  · exact cell8380_ok
  · exact cell8381_ok
  · exact cell8382_ok
  · exact cell8383_ok
  · exact cell8384_ok
  · exact cell8385_ok
  · exact cell8386_ok
  · exact cell8387_ok

def part27 : List QuadraticCell := [cell8388, cell8389, cell8390, cell8391, cell8392, cell8393, cell8394, cell8395, cell8396, cell8397, cell8398, cell8399]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8388_ok
  · exact cell8389_ok
  · exact cell8390_ok
  · exact cell8391_ok
  · exact cell8392_ok
  · exact cell8393_ok
  · exact cell8394_ok
  · exact cell8395_ok
  · exact cell8396_ok
  · exact cell8397_ok
  · exact cell8398_ok
  · exact cell8399_ok

def part28 : List QuadraticCell := [cell8400, cell8401, cell8402, cell8403, cell8404, cell8405, cell8406, cell8407, cell8408, cell8409, cell8410, cell8411]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8400_ok
  · exact cell8401_ok
  · exact cell8402_ok
  · exact cell8403_ok
  · exact cell8404_ok
  · exact cell8405_ok
  · exact cell8406_ok
  · exact cell8407_ok
  · exact cell8408_ok
  · exact cell8409_ok
  · exact cell8410_ok
  · exact cell8411_ok

def part29 : List QuadraticCell := [cell8412, cell8413, cell8414, cell8415, cell8416, cell8417, cell8418, cell8419, cell8420, cell8421, cell8422, cell8423]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8412_ok
  · exact cell8413_ok
  · exact cell8414_ok
  · exact cell8415_ok
  · exact cell8416_ok
  · exact cell8417_ok
  · exact cell8418_ok
  · exact cell8419_ok
  · exact cell8420_ok
  · exact cell8421_ok
  · exact cell8422_ok
  · exact cell8423_ok

def part30 : List QuadraticCell := [cell8424, cell8425, cell8426, cell8427, cell8428, cell8429, cell8430, cell8431, cell8432, cell8433, cell8434, cell8435]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8424_ok
  · exact cell8425_ok
  · exact cell8426_ok
  · exact cell8427_ok
  · exact cell8428_ok
  · exact cell8429_ok
  · exact cell8430_ok
  · exact cell8431_ok
  · exact cell8432_ok
  · exact cell8433_ok
  · exact cell8434_ok
  · exact cell8435_ok

def part31 : List QuadraticCell := [cell8436, cell8437, cell8438, cell8439, cell8440, cell8441, cell8442, cell8443, cell8444, cell8445, cell8446, cell8447]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8436_ok
  · exact cell8437_ok
  · exact cell8438_ok
  · exact cell8439_ok
  · exact cell8440_ok
  · exact cell8441_ok
  · exact cell8442_ok
  · exact cell8443_ok
  · exact cell8444_ok
  · exact cell8445_ok
  · exact cell8446_ok
  · exact cell8447_ok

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
end Profiles24_8064_8448
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_8064_8448.all_physical
