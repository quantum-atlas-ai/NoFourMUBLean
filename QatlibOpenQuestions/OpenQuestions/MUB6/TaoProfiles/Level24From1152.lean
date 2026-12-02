module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_1152_1536

def cell1152 : QuadraticCell :=
  ⟨24, ![0, 3, 8, 16, 18], ![12, 84, 204, 396, 444], 13089970/10^8, 175053183/10^8⟩
theorem cell1152_ok : cell1152.linearCheck = true ∨ cell1152.check = true :=
  Or.inl (by decide +kernel)

def cell1153 : QuadraticCell :=
  ⟨24, ![0, 3, 8, 17, 17], ![12, 84, 204, 420, 420], 13089970/10^8, 175066608/10^8⟩
theorem cell1153_ok : cell1153.linearCheck = true ∨ cell1153.check = true :=
  Or.inl (by decide +kernel)

def cell1154 : QuadraticCell :=
  ⟨24, ![0, 3, 8, 19, 21], ![12, 84, 204, 468, 516], 13089970/10^8, 317285582/10^8⟩
theorem cell1154_ok : cell1154.linearCheck = true ∨ cell1154.check = true :=
  Or.inl (by decide +kernel)

def cell1155 : QuadraticCell :=
  ⟨24, ![0, 3, 8, 20, 20], ![12, 84, 204, 492, 492], 13089970/10^8, 321162123/10^8⟩
theorem cell1155_ok : cell1155.linearCheck = true ∨ cell1155.check = true :=
  Or.inl (by decide +kernel)

def cell1156 : QuadraticCell :=
  ⟨24, ![0, 3, 8, 20, 21], ![12, 84, 204, 492, 516], 13089970/10^8, 340815880/10^8⟩
theorem cell1156_ok : cell1156.linearCheck = true ∨ cell1156.check = true :=
  Or.inl (by decide +kernel)

def cell1157 : QuadraticCell :=
  ⟨24, ![0, 3, 8, 21, 21], ![12, 84, 204, 516, 516], 13089970/10^8, 361287677/10^8⟩
theorem cell1157_ok : cell1157.linearCheck = true ∨ cell1157.check = true :=
  Or.inl (by decide +kernel)

def cell1158 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 13], ![12, 84, 228, 228, 324], 13089970/10^8, 176100090/10^8⟩
theorem cell1158_ok : cell1158.linearCheck = true ∨ cell1158.check = true :=
  Or.inl (by decide +kernel)

def cell1159 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 14], ![12, 84, 228, 228, 348], 13089970/10^8, 154837099/10^8⟩
theorem cell1159_ok : cell1159.linearCheck = true ∨ cell1159.check = true :=
  Or.inl (by decide +kernel)

def cell1160 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 15], ![12, 84, 228, 228, 372], 13089970/10^8, 140749751/10^8⟩
theorem cell1160_ok : cell1160.linearCheck = true ∨ cell1160.check = true :=
  Or.inl (by decide +kernel)

def cell1161 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 16], ![12, 84, 228, 228, 396], 13089970/10^8, 137123703/10^8⟩
theorem cell1161_ok : cell1161.linearCheck = true ∨ cell1161.check = true :=
  Or.inl (by decide +kernel)

def cell1162 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 17], ![12, 84, 228, 228, 420], 13089970/10^8, 144984289/10^8⟩
theorem cell1162_ok : cell1162.linearCheck = true ∨ cell1162.check = true :=
  Or.inl (by decide +kernel)

def cell1163 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 18], ![12, 84, 228, 228, 444], 13089970/10^8, 162209660/10^8⟩
theorem cell1163_ok : cell1163.linearCheck = true ∨ cell1163.check = true :=
  Or.inl (by decide +kernel)

def cell1164 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 9, 19], ![12, 84, 228, 228, 468], 13089970/10^8, 185248185/10^8⟩
theorem cell1164_ok : cell1164.linearCheck = true ∨ cell1164.check = true :=
  Or.inr (by decide +kernel)

def cell1165 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 10, 14], ![12, 84, 228, 252, 348], 13089970/10^8, 130963298/10^8⟩
theorem cell1165_ok : cell1165.linearCheck = true ∨ cell1165.check = true :=
  Or.inl (by decide +kernel)

def cell1166 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 10, 15], ![12, 84, 228, 252, 372], 13089970/10^8, 115499405/10^8⟩
theorem cell1166_ok : cell1166.linearCheck = true ∨ cell1166.check = true :=
  Or.inl (by decide +kernel)

def cell1167 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 10, 18], ![12, 84, 228, 252, 444], 13089970/10^8, 137139887/10^8⟩
theorem cell1167_ok : cell1167.linearCheck = true ∨ cell1167.check = true :=
  Or.inl (by decide +kernel)

def cell1168 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 10, 19], ![12, 84, 228, 252, 468], 13089970/10^8, 160774693/10^8⟩
theorem cell1168_ok : cell1168.linearCheck = true ∨ cell1168.check = true :=
  Or.inl (by decide +kernel)

def cell1169 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 10, 20], ![12, 84, 228, 252, 492], 13089970/10^8, 186657224/10^8⟩
theorem cell1169_ok : cell1169.linearCheck = true ∨ cell1169.check = true :=
  Or.inr (by decide +kernel)

def cell1170 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 11, 14], ![12, 84, 228, 276, 348], 13089970/10^8, 105463636/10^8⟩
theorem cell1170_ok : cell1170.linearCheck = true ∨ cell1170.check = true :=
  Or.inl (by decide +kernel)

def cell1171 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 11, 15], ![12, 84, 228, 276, 372], 13089970/10^8, 89402400/10^8⟩
theorem cell1171_ok : cell1171.linearCheck = true ∨ cell1171.check = true :=
  Or.inl (by decide +kernel)

def cell1172 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 11, 18], ![12, 84, 228, 276, 444], 13089970/10^8, 116017348/10^8⟩
theorem cell1172_ok : cell1172.linearCheck = true ∨ cell1172.check = true :=
  Or.inl (by decide +kernel)

def cell1173 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 11, 19], ![12, 84, 228, 276, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell1173_ok : cell1173.linearCheck = true ∨ cell1173.check = true :=
  Or.inl (by decide +kernel)

def cell1174 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 11, 20], ![12, 84, 228, 276, 492], 13089970/10^8, 166878246/10^8⟩
theorem cell1174_ok : cell1174.linearCheck = true ∨ cell1174.check = true :=
  Or.inl (by decide +kernel)

def cell1175 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 11, 21], ![12, 84, 228, 276, 516], 13089970/10^8, 192350846/10^8⟩
theorem cell1175_ok : cell1175.linearCheck = true ∨ cell1175.check = true :=
  Or.inr (by decide +kernel)

def cell1176 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 12, 12], ![12, 84, 228, 300, 300], 13089970/10^8, 128371589/10^8⟩
theorem cell1176_ok : cell1176.linearCheck = true ∨ cell1176.check = true :=
  Or.inl (by decide +kernel)

def cell1177 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 12, 13], ![12, 84, 228, 300, 324], 13089970/10^8, 102518599/10^8⟩
theorem cell1177_ok : cell1177.linearCheck = true ∨ cell1177.check = true :=
  Or.inl (by decide +kernel)

def cell1178 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 12, 20], ![12, 84, 228, 300, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell1178_ok : cell1178.linearCheck = true ∨ cell1178.check = true :=
  Or.inl (by decide +kernel)

def cell1179 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 12, 21], ![12, 84, 228, 300, 516], 13089970/10^8, 179374549/10^8⟩
theorem cell1179_ok : cell1179.linearCheck = true ∨ cell1179.check = true :=
  Or.inl (by decide +kernel)

def cell1180 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 13, 13], ![12, 84, 228, 324, 324], 13089970/10^8, 76836376/10^8⟩
theorem cell1180_ok : cell1180.linearCheck = true ∨ cell1180.check = true :=
  Or.inl (by decide +kernel)

def cell1181 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 13, 20], ![12, 84, 228, 324, 492], 13089970/10^8, 153376642/10^8⟩
theorem cell1181_ok : cell1181.linearCheck = true ∨ cell1181.check = true :=
  Or.inl (by decide +kernel)

def cell1182 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 13, 21], ![12, 84, 228, 324, 516], 13089970/10^8, 176152339/10^8⟩
theorem cell1182_ok : cell1182.linearCheck = true ∨ cell1182.check = true :=
  Or.inl (by decide +kernel)

def cell1183 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 13, 22], ![12, 84, 228, 324, 540], 13089970/10^8, 196301481/10^8⟩
theorem cell1183_ok : cell1183.linearCheck = true ∨ cell1183.check = true :=
  Or.inr (by decide +kernel)

def cell1184 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 16, 16], ![12, 84, 228, 396, 396], 13089970/10^8, 108811429/10^8⟩
theorem cell1184_ok : cell1184.linearCheck = true ∨ cell1184.check = true :=
  Or.inl (by decide +kernel)

def cell1185 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 16, 17], ![12, 84, 228, 396, 420], 13089970/10^8, 134905882/10^8⟩
theorem cell1185_ok : cell1185.linearCheck = true ∨ cell1185.check = true :=
  Or.inl (by decide +kernel)

def cell1186 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 16, 18], ![12, 84, 228, 396, 444], 13089970/10^8, 160110130/10^8⟩
theorem cell1186_ok : cell1186.linearCheck = true ∨ cell1186.check = true :=
  Or.inl (by decide +kernel)

def cell1187 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 16, 19], ![12, 84, 228, 396, 468], 13089970/10^8, 183412568/10^8⟩
theorem cell1187_ok : cell1187.linearCheck = true ∨ cell1187.check = true :=
  Or.inr (by decide +kernel)

def cell1188 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 17, 17], ![12, 84, 228, 420, 420], 13089970/10^8, 161003831/10^8⟩
theorem cell1188_ok : cell1188.linearCheck = true ∨ cell1188.check = true :=
  Or.inl (by decide +kernel)

def cell1189 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 17, 18], ![12, 84, 228, 420, 444], 13089970/10^8, 186210675/10^8⟩
theorem cell1189_ok : cell1189.linearCheck = true ∨ cell1189.check = true :=
  Or.inr (by decide +kernel)

def cell1190 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 20, 21], ![12, 84, 228, 492, 516], 13089970/10^8, 321162123/10^8⟩
theorem cell1190_ok : cell1190.linearCheck = true ∨ cell1190.check = true :=
  Or.inl (by decide +kernel)

def cell1191 : QuadraticCell :=
  ⟨24, ![0, 3, 9, 21, 21], ![12, 84, 228, 516, 516], 13089970/10^8, 340815880/10^8⟩
theorem cell1191_ok : cell1191.linearCheck = true ∨ cell1191.check = true :=
  Or.inl (by decide +kernel)

def cell1192 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 10, 20], ![12, 84, 252, 252, 492], 13089970/10^8, 162957460/10^8⟩
theorem cell1192_ok : cell1192.linearCheck = true ∨ cell1192.check = true :=
  Or.inl (by decide +kernel)

def cell1193 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 10, 21], ![12, 84, 252, 252, 516], 13089970/10^8, 188598705/10^8⟩
theorem cell1193_ok : cell1193.linearCheck = true ∨ cell1193.check = true :=
  Or.inr (by decide +kernel)

def cell1194 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 11, 20], ![12, 84, 252, 276, 492], 13089970/10^8, 144495982/10^8⟩
theorem cell1194_ok : cell1194.linearCheck = true ∨ cell1194.check = true :=
  Or.inl (by decide +kernel)

def cell1195 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 11, 21], ![12, 84, 252, 276, 516], 13089970/10^8, 169449292/10^8⟩
theorem cell1195_ok : cell1195.linearCheck = true ∨ cell1195.check = true :=
  Or.inl (by decide +kernel)

def cell1196 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 11, 22], ![12, 84, 252, 276, 540], 13089970/10^8, 192350846/10^8⟩
theorem cell1196_ok : cell1196.linearCheck = true ∨ cell1196.check = true :=
  Or.inr (by decide +kernel)

def cell1197 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 12, 22], ![12, 84, 252, 300, 540], 13089970/10^8, 179374549/10^8⟩
theorem cell1197_ok : cell1197.linearCheck = true ∨ cell1197.check = true :=
  Or.inl (by decide +kernel)

def cell1198 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 12, 23], ![12, 84, 252, 300, 564], 13089970/10^8, 197564263/10^8⟩
theorem cell1198_ok : cell1198.linearCheck = true ∨ cell1198.check = true :=
  Or.inr (by decide +kernel)

def cell1199 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 13, 22], ![12, 84, 252, 324, 540], 13089970/10^8, 176152339/10^8⟩
theorem cell1199_ok : cell1199.linearCheck = true ∨ cell1199.check = true :=
  Or.inl (by decide +kernel)

def cell1200 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 13, 23], ![12, 84, 252, 324, 564], 13089970/10^8, 191587295/10^8⟩
theorem cell1200_ok : cell1200.linearCheck = true ∨ cell1200.check = true :=
  Or.inr (by decide +kernel)

def cell1201 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 14, 20], ![12, 84, 252, 348, 492], 13089970/10^8, 149479197/10^8⟩
theorem cell1201_ok : cell1201.linearCheck = true ∨ cell1201.check = true :=
  Or.inl (by decide +kernel)

def cell1202 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 14, 21], ![12, 84, 252, 348, 516], 13089970/10^8, 167868984/10^8⟩
theorem cell1202_ok : cell1202.linearCheck = true ∨ cell1202.check = true :=
  Or.inl (by decide +kernel)

def cell1203 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 14, 22], ![12, 84, 252, 348, 540], 13089970/10^8, 183412568/10^8⟩
theorem cell1203_ok : cell1203.linearCheck = true ∨ cell1203.check = true :=
  Or.inr (by decide +kernel)

def cell1204 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 14, 23], ![12, 84, 252, 348, 564], 13089970/10^8, 195837821/10^8⟩
theorem cell1204_ok : cell1204.linearCheck = true ∨ cell1204.check = true :=
  Or.inr (by decide +kernel)

def cell1205 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 15, 20], ![12, 84, 252, 372, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell1205_ok : cell1205.linearCheck = true ∨ cell1205.check = true :=
  Or.inl (by decide +kernel)

def cell1206 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 15, 21], ![12, 84, 252, 372, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell1206_ok : cell1206.linearCheck = true ∨ cell1206.check = true :=
  Or.inr (by decide +kernel)

def cell1207 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 15, 22], ![12, 84, 252, 372, 540], 13089970/10^8, 199571785/10^8⟩
theorem cell1207_ok : cell1207.linearCheck = true ∨ cell1207.check = true :=
  Or.inr (by decide +kernel)

def cell1208 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 16, 16], ![12, 84, 252, 396, 396], 13089970/10^8, 105959481/10^8⟩
theorem cell1208_ok : cell1208.linearCheck = true ∨ cell1208.check = true :=
  Or.inl (by decide +kernel)

def cell1209 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 16, 17], ![12, 84, 252, 396, 420], 13089970/10^8, 131279548/10^8⟩
theorem cell1209_ok : cell1209.linearCheck = true ∨ cell1209.check = true :=
  Or.inl (by decide +kernel)

def cell1210 : QuadraticCell :=
  ⟨24, ![0, 3, 10, 17, 17], ![12, 84, 252, 420, 420], 13089970/10^8, 156857243/10^8⟩
theorem cell1210_ok : cell1210.linearCheck = true ∨ cell1210.check = true :=
  Or.inl (by decide +kernel)

def cell1211 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 11, 20], ![12, 84, 276, 276, 492], 13089970/10^8, 128709015/10^8⟩
theorem cell1211_ok : cell1211.linearCheck = true ∨ cell1211.check = true :=
  Or.inl (by decide +kernel)

def cell1212 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 11, 21], ![12, 84, 276, 276, 516], 13089970/10^8, 152379855/10^8⟩
theorem cell1212_ok : cell1212.linearCheck = true ∨ cell1212.check = true :=
  Or.inl (by decide +kernel)

def cell1213 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 11, 22], ![12, 84, 276, 276, 540], 13089970/10^8, 173749477/10^8⟩
theorem cell1213_ok : cell1213.linearCheck = true ∨ cell1213.check = true :=
  Or.inl (by decide +kernel)

def cell1214 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 11, 23], ![12, 84, 276, 276, 564], 13089970/10^8, 192350846/10^8⟩
theorem cell1214_ok : cell1214.linearCheck = true ∨ cell1214.check = true :=
  Or.inr (by decide +kernel)

def cell1215 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 12, 22], ![12, 84, 276, 300, 540], 13089970/10^8, 163345605/10^8⟩
theorem cell1215_ok : cell1215.linearCheck = true ∨ cell1215.check = true :=
  Or.inl (by decide +kernel)

def cell1216 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 12, 23], ![12, 84, 276, 300, 564], 13089970/10^8, 179374549/10^8⟩
theorem cell1216_ok : cell1216.linearCheck = true ∨ cell1216.check = true :=
  Or.inl (by decide +kernel)

def cell1217 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 13, 22], ![12, 84, 276, 324, 540], 13089970/10^8, 163452036/10^8⟩
theorem cell1217_ok : cell1217.linearCheck = true ∨ cell1217.check = true :=
  Or.inl (by decide +kernel)

def cell1218 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 13, 23], ![12, 84, 276, 324, 564], 13089970/10^8, 176152339/10^8⟩
theorem cell1218_ok : cell1218.linearCheck = true ∨ cell1218.check = true :=
  Or.inl (by decide +kernel)

def cell1219 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 14, 20], ![12, 84, 276, 348, 492], 13089970/10^8, 146600151/10^8⟩
theorem cell1219_ok : cell1219.linearCheck = true ∨ cell1219.check = true :=
  Or.inl (by decide +kernel)

def cell1220 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 14, 21], ![12, 84, 276, 348, 516], 13089970/10^8, 161700976/10^8⟩
theorem cell1220_ok : cell1220.linearCheck = true ∨ cell1220.check = true :=
  Or.inl (by decide +kernel)

def cell1221 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 14, 22], ![12, 84, 276, 348, 540], 13089970/10^8, 174042682/10^8⟩
theorem cell1221_ok : cell1221.linearCheck = true ∨ cell1221.check = true :=
  Or.inl (by decide +kernel)

def cell1222 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 14, 23], ![12, 84, 276, 348, 564], 13089970/10^8, 183412568/10^8⟩
theorem cell1222_ok : cell1222.linearCheck = true ∨ cell1222.check = true :=
  Or.inr (by decide +kernel)

def cell1223 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 15, 20], ![12, 84, 276, 372, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell1223_ok : cell1223.linearCheck = true ∨ cell1223.check = true :=
  Or.inl (by decide +kernel)

def cell1224 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 15, 21], ![12, 84, 276, 372, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell1224_ok : cell1224.linearCheck = true ∨ cell1224.check = true :=
  Or.inr (by decide +kernel)

def cell1225 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 15, 22], ![12, 84, 276, 372, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell1225_ok : cell1225.linearCheck = true ∨ cell1225.check = true :=
  Or.inr (by decide +kernel)

def cell1226 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 15, 23], ![12, 84, 276, 372, 564], 13089970/10^8, 199571785/10^8⟩
theorem cell1226_ok : cell1226.linearCheck = true ∨ cell1226.check = true :=
  Or.inr (by decide +kernel)

def cell1227 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 16, 16], ![12, 84, 276, 396, 396], 13089970/10^8, 115789634/10^8⟩
theorem cell1227_ok : cell1227.linearCheck = true ∨ cell1227.check = true :=
  Or.inl (by decide +kernel)

def cell1228 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 16, 17], ![12, 84, 276, 396, 420], 13089970/10^8, 139334660/10^8⟩
theorem cell1228_ok : cell1228.linearCheck = true ∨ cell1228.check = true :=
  Or.inl (by decide +kernel)

def cell1229 : QuadraticCell :=
  ⟨24, ![0, 3, 11, 17, 17], ![12, 84, 276, 420, 420], 13089970/10^8, 163658249/10^8⟩
theorem cell1229_ok : cell1229.linearCheck = true ∨ cell1229.check = true :=
  Or.inl (by decide +kernel)

def cell1230 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 12, 20], ![12, 84, 300, 300, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell1230_ok : cell1230.linearCheck = true ∨ cell1230.check = true :=
  Or.inl (by decide +kernel)

def cell1231 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 12, 21], ![12, 84, 300, 300, 516], 13089970/10^8, 141170560/10^8⟩
theorem cell1231_ok : cell1231.linearCheck = true ∨ cell1231.check = true :=
  Or.inl (by decide +kernel)

def cell1232 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 12, 22], ![12, 84, 300, 300, 540], 13089970/10^8, 156645011/10^8⟩
theorem cell1232_ok : cell1232.linearCheck = true ∨ cell1232.check = true :=
  Or.inl (by decide +kernel)

def cell1233 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 12, 23], ![12, 84, 300, 300, 564], 13089970/10^8, 169453760/10^8⟩
theorem cell1233_ok : cell1233.linearCheck = true ∨ cell1233.check = true :=
  Or.inl (by decide +kernel)

def cell1234 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 13, 20], ![12, 84, 300, 324, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell1234_ok : cell1234.linearCheck = true ∨ cell1234.check = true :=
  Or.inl (by decide +kernel)

def cell1235 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 13, 21], ![12, 84, 300, 324, 516], 13089970/10^8, 149144886/10^8⟩
theorem cell1235_ok : cell1235.linearCheck = true ∨ cell1235.check = true :=
  Or.inl (by decide +kernel)

def cell1236 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 13, 22], ![12, 84, 300, 324, 540], 13089970/10^8, 160900485/10^8⟩
theorem cell1236_ok : cell1236.linearCheck = true ∨ cell1236.check = true :=
  Or.inl (by decide +kernel)

def cell1237 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 13, 23], ![12, 84, 300, 324, 564], 13089970/10^8, 169957404/10^8⟩
theorem cell1237_ok : cell1237.linearCheck = true ∨ cell1237.check = true :=
  Or.inl (by decide +kernel)

def cell1238 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 14, 18], ![12, 84, 300, 348, 444], 13089970/10^8, 124330341/10^8⟩
theorem cell1238_ok : cell1238.linearCheck = true ∨ cell1238.check = true :=
  Or.inl (by decide +kernel)

def cell1239 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 14, 19], ![12, 84, 300, 348, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell1239_ok : cell1239.linearCheck = true ∨ cell1239.check = true :=
  Or.inl (by decide +kernel)

def cell1240 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 14, 20], ![12, 84, 300, 348, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell1240_ok : cell1240.linearCheck = true ∨ cell1240.check = true :=
  Or.inl (by decide +kernel)

def cell1241 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 14, 21], ![12, 84, 300, 348, 516], 13089970/10^8, 166374071/10^8⟩
theorem cell1241_ok : cell1241.linearCheck = true ∨ cell1241.check = true :=
  Or.inl (by decide +kernel)

def cell1242 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 14, 22], ![12, 84, 300, 348, 540], 13089970/10^8, 175053183/10^8⟩
theorem cell1242_ok : cell1242.linearCheck = true ∨ cell1242.check = true :=
  Or.inl (by decide +kernel)

def cell1243 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 14, 23], ![12, 84, 300, 348, 564], 13089970/10^8, 180766167/10^8⟩
theorem cell1243_ok : cell1243.linearCheck = true ∨ cell1243.check = true :=
  Or.inr (by decide +kernel)

def cell1244 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 15, 18], ![12, 84, 300, 372, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell1244_ok : cell1244.linearCheck = true ∨ cell1244.check = true :=
  Or.inl (by decide +kernel)

def cell1245 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 15, 19], ![12, 84, 300, 372, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell1245_ok : cell1245.linearCheck = true ∨ cell1245.check = true :=
  Or.inl (by decide +kernel)

def cell1246 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 15, 20], ![12, 84, 300, 372, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell1246_ok : cell1246.linearCheck = true ∨ cell1246.check = true :=
  Or.inl (by decide +kernel)

def cell1247 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 15, 21], ![12, 84, 300, 372, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell1247_ok : cell1247.linearCheck = true ∨ cell1247.check = true :=
  Or.inr (by decide +kernel)

def cell1248 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 15, 22], ![12, 84, 300, 372, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell1248_ok : cell1248.linearCheck = true ∨ cell1248.check = true :=
  Or.inr (by decide +kernel)

def cell1249 : QuadraticCell :=
  ⟨24, ![0, 3, 12, 15, 23], ![12, 84, 300, 372, 564], 13089970/10^8, 199571785/10^8⟩
theorem cell1249_ok : cell1249.linearCheck = true ∨ cell1249.check = true :=
  Or.inr (by decide +kernel)

def cell1250 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 13, 20], ![12, 84, 324, 324, 492], 13089970/10^8, 150196928/10^8⟩
theorem cell1250_ok : cell1250.linearCheck = true ∨ cell1250.check = true :=
  Or.inl (by decide +kernel)

def cell1251 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 13, 21], ![12, 84, 324, 324, 516], 13089970/10^8, 161003831/10^8⟩
theorem cell1251_ok : cell1251.linearCheck = true ∨ cell1251.check = true :=
  Or.inl (by decide +kernel)

def cell1252 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 13, 22], ![12, 84, 324, 324, 540], 13089970/10^8, 169124923/10^8⟩
theorem cell1252_ok : cell1252.linearCheck = true ∨ cell1252.check = true :=
  Or.inl (by decide +kernel)

def cell1253 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 13, 23], ![12, 84, 324, 324, 564], 13089970/10^8, 174411665/10^8⟩
theorem cell1253_ok : cell1253.linearCheck = true ∨ cell1253.check = true :=
  Or.inl (by decide +kernel)

def cell1254 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 14, 18], ![12, 84, 324, 348, 444], 13089970/10^8, 146583903/10^8⟩
theorem cell1254_ok : cell1254.linearCheck = true ∨ cell1254.check = true :=
  Or.inl (by decide +kernel)

def cell1255 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 14, 19], ![12, 84, 324, 348, 468], 13089970/10^8, 160774693/10^8⟩
theorem cell1255_ok : cell1255.linearCheck = true ∨ cell1255.check = true :=
  Or.inl (by decide +kernel)

def cell1256 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 14, 20], ![12, 84, 324, 348, 492], 13089970/10^8, 172233964/10^8⟩
theorem cell1256_ok : cell1256.linearCheck = true ∨ cell1256.check = true :=
  Or.inl (by decide +kernel)

def cell1257 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 14, 21], ![12, 84, 324, 348, 516], 13089970/10^8, 180761979/10^8⟩
theorem cell1257_ok : cell1257.linearCheck = true ∨ cell1257.check = true :=
  Or.inr (by decide +kernel)

def cell1258 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 14, 22], ![12, 84, 324, 348, 540], 13089970/10^8, 186210675/10^8⟩
theorem cell1258_ok : cell1258.linearCheck = true ∨ cell1258.check = true :=
  Or.inr (by decide +kernel)

def cell1259 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 14, 23], ![12, 84, 324, 348, 564], 13089970/10^8, 188485654/10^8⟩
theorem cell1259_ok : cell1259.linearCheck = true ∨ cell1259.check = true :=
  Or.inr (by decide +kernel)

def cell1260 : QuadraticCell :=
  ⟨24, ![0, 3, 13, 15, 18], ![12, 84, 324, 372, 444], 13089970/10^8, 172683800/10^8⟩
theorem cell1260_ok : cell1260.linearCheck = true ∨ cell1260.check = true :=
  Or.inl (by decide +kernel)

def cell1261 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 14, 18], ![12, 84, 348, 348, 444], 13089970/10^8, 172053675/10^8⟩
theorem cell1261_ok : cell1261.linearCheck = true ∨ cell1261.check = true :=
  Or.inl (by decide +kernel)

def cell1262 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 18, 22], ![12, 84, 348, 444, 540], 13089970/10^8, 305095129/10^8⟩
theorem cell1262_ok : cell1262.linearCheck = true ∨ cell1262.check = true :=
  Or.inr (by decide +kernel)

def cell1263 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 18, 23], ![12, 84, 348, 444, 564], 13089970/10^8, 303793050/10^8⟩
theorem cell1263_ok : cell1263.linearCheck = true ∨ cell1263.check = true :=
  Or.inr (by decide +kernel)

def cell1264 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 19, 20], ![12, 84, 348, 468, 492], 13089970/10^8, 312991957/10^8⟩
theorem cell1264_ok : cell1264.linearCheck = true ∨ cell1264.check = true :=
  Or.inl (by decide +kernel)

def cell1265 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 19, 21], ![12, 84, 348, 468, 516], 13089970/10^8, 322179966/10^8⟩
theorem cell1265_ok : cell1265.linearCheck = true ∨ cell1265.check = true :=
  Or.inl (by decide +kernel)

def cell1266 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 19, 22], ![12, 84, 348, 468, 540], 13089970/10^8, 326746409/10^8⟩
theorem cell1266_ok : cell1266.linearCheck = true ∨ cell1266.check = true :=
  Or.inl (by decide +kernel)

def cell1267 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 19, 23], ![12, 84, 348, 468, 564], 13089970/10^8, 326575992/10^8⟩
theorem cell1267_ok : cell1267.linearCheck = true ∨ cell1267.check = true :=
  Or.inl (by decide +kernel)

def cell1268 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 20, 20], ![12, 84, 348, 492, 492], 13089970/10^8, 328082102/10^8⟩
theorem cell1268_ok : cell1268.linearCheck = true ∨ cell1268.check = true :=
  Or.inl (by decide +kernel)

def cell1269 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 20, 21], ![12, 84, 348, 492, 516], 13089970/10^8, 338807255/10^8⟩
theorem cell1269_ok : cell1269.linearCheck = true ∨ cell1269.check = true :=
  Or.inl (by decide +kernel)

def cell1270 : QuadraticCell :=
  ⟨24, ![0, 3, 14, 21, 21], ![12, 84, 348, 516, 516], 13089970/10^8, 351149275/10^8⟩
theorem cell1270_ok : cell1270.linearCheck = true ∨ cell1270.check = true :=
  Or.inl (by decide +kernel)

def cell1271 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 18, 20], ![12, 84, 372, 444, 492], 13089970/10^8, 319272858/10^8⟩
theorem cell1271_ok : cell1271.linearCheck = true ∨ cell1271.check = true :=
  Or.inl (by decide +kernel)

def cell1272 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 18, 21], ![12, 84, 372, 444, 516], 13089970/10^8, 326482403/10^8⟩
theorem cell1272_ok : cell1272.linearCheck = true ∨ cell1272.check = true :=
  Or.inl (by decide +kernel)

def cell1273 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 18, 22], ![12, 84, 372, 444, 540], 13089970/10^8, 328994711/10^8⟩
theorem cell1273_ok : cell1273.linearCheck = true ∨ cell1273.check = true :=
  Or.inl (by decide +kernel)

def cell1274 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 18, 23], ![12, 84, 372, 444, 564], 13089970/10^8, 326746409/10^8⟩
theorem cell1274_ok : cell1274.linearCheck = true ∨ cell1274.check = true :=
  Or.inl (by decide +kernel)

def cell1275 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 19, 19], ![12, 84, 372, 468, 468], 13089970/10^8, 324790696/10^8⟩
theorem cell1275_ok : cell1275.linearCheck = true ∨ cell1275.check = true :=
  Or.inl (by decide +kernel)

def cell1276 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 19, 20], ![12, 84, 372, 468, 492], 13089970/10^8, 337864902/10^8⟩
theorem cell1276_ok : cell1276.linearCheck = true ∨ cell1276.check = true :=
  Or.inl (by decide +kernel)

def cell1277 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 19, 21], ![12, 84, 372, 468, 516], 13089970/10^8, 346393789/10^8⟩
theorem cell1277_ok : cell1277.linearCheck = true ∨ cell1277.check = true :=
  Or.inl (by decide +kernel)

def cell1278 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 19, 22], ![12, 84, 372, 468, 540], 13089970/10^8, 350141658/10^8⟩
theorem cell1278_ok : cell1278.linearCheck = true ∨ cell1278.check = true :=
  Or.inl (by decide +kernel)

def cell1279 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 19, 23], ![12, 84, 372, 468, 564], 13089970/10^8, 349007680/10^8⟩
theorem cell1279_ok : cell1279.linearCheck = true ∨ cell1279.check = true :=
  Or.inl (by decide +kernel)

def cell1280 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 20, 20], ![12, 84, 372, 492, 492], 13089970/10^8, 352390912/10^8⟩
theorem cell1280_ok : cell1280.linearCheck = true ∨ cell1280.check = true :=
  Or.inl (by decide +kernel)

def cell1281 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 20, 21], ![12, 84, 372, 492, 516], 13089970/10^8, 362397358/10^8⟩
theorem cell1281_ok : cell1281.linearCheck = true ∨ cell1281.check = true :=
  Or.inl (by decide +kernel)

def cell1282 : QuadraticCell :=
  ⟨24, ![0, 3, 15, 21, 21], ![12, 84, 372, 516, 516], 13089970/10^8, 373961632/10^8⟩
theorem cell1282_ok : cell1282.linearCheck = true ∨ cell1282.check = true :=
  Or.inl (by decide +kernel)

def cell1283 : QuadraticCell :=
  ⟨24, ![0, 3, 16, 17, 20], ![12, 84, 396, 420, 492], 13089970/10^8, 323305063/10^8⟩
theorem cell1283_ok : cell1283.linearCheck = true ∨ cell1283.check = true :=
  Or.inl (by decide +kernel)

def cell1284 : QuadraticCell :=
  ⟨24, ![0, 3, 16, 17, 21], ![12, 84, 396, 420, 516], 13089970/10^8, 329500780/10^8⟩
theorem cell1284_ok : cell1284.linearCheck = true ∨ cell1284.check = true :=
  Or.inl (by decide +kernel)

def cell1285 : QuadraticCell :=
  ⟨24, ![0, 3, 16, 17, 22], ![12, 84, 396, 420, 540], 13089970/10^8, 330962295/10^8⟩
theorem cell1285_ok : cell1285.linearCheck = true ∨ cell1285.check = true :=
  Or.inl (by decide +kernel)

def cell1286 : QuadraticCell :=
  ⟨24, ![0, 3, 16, 17, 23], ![12, 84, 396, 420, 564], 13089970/10^8, 327652580/10^8⟩
theorem cell1286_ok : cell1286.linearCheck = true ∨ cell1286.check = true :=
  Or.inl (by decide +kernel)

def cell1287 : QuadraticCell :=
  ⟨24, ![0, 3, 17, 17, 20], ![12, 84, 420, 420, 492], 13089970/10^8, 348158808/10^8⟩
theorem cell1287_ok : cell1287.linearCheck = true ∨ cell1287.check = true :=
  Or.inl (by decide +kernel)

def cell1288 : QuadraticCell :=
  ⟨24, ![0, 3, 17, 17, 21], ![12, 84, 420, 420, 516], 13089970/10^8, 354881162/10^8⟩
theorem cell1288_ok : cell1288.linearCheck = true ∨ cell1288.check = true :=
  Or.inl (by decide +kernel)

def cell1289 : QuadraticCell :=
  ⟨24, ![0, 3, 17, 17, 22], ![12, 84, 420, 420, 540], 13089970/10^8, 356733342/10^8⟩
theorem cell1289_ok : cell1289.linearCheck = true ∨ cell1289.check = true :=
  Or.inl (by decide +kernel)

def cell1290 : QuadraticCell :=
  ⟨24, ![0, 3, 17, 17, 23], ![12, 84, 420, 420, 564], 13089970/10^8, 353664884/10^8⟩
theorem cell1290_ok : cell1290.linearCheck = true ∨ cell1290.check = true :=
  Or.inl (by decide +kernel)

def cell1291 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 4, 16], ![12, 108, 108, 108, 396], 13089970/10^8, 339317306/10^8⟩
theorem cell1291_ok : cell1291.linearCheck = true ∨ cell1291.check = true :=
  Or.inl (by decide +kernel)

def cell1292 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 4, 17], ![12, 108, 108, 108, 420], 13089970/10^8, 356437159/10^8⟩
theorem cell1292_ok : cell1292.linearCheck = true ∨ cell1292.check = true :=
  Or.inl (by decide +kernel)

def cell1293 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 5, 16], ![12, 108, 108, 132, 396], 13089970/10^8, 323400660/10^8⟩
theorem cell1293_ok : cell1293.linearCheck = true ∨ cell1293.check = true :=
  Or.inl (by decide +kernel)

def cell1294 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 5, 17], ![12, 108, 108, 132, 420], 13089970/10^8, 339317306/10^8⟩
theorem cell1294_ok : cell1294.linearCheck = true ∨ cell1294.check = true :=
  Or.inl (by decide +kernel)

def cell1295 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 6, 10], ![12, 108, 108, 156, 252], 13089970/10^8, 375990196/10^8⟩
theorem cell1295_ok : cell1295.linearCheck = true ∨ cell1295.check = true :=
  Or.inl (by decide +kernel)

def cell1296 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 6, 11], ![12, 108, 108, 156, 276], 13089970/10^8, 350489560/10^8⟩
theorem cell1296_ok : cell1296.linearCheck = true ∨ cell1296.check = true :=
  Or.inl (by decide +kernel)

def cell1297 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 6, 12], ![12, 108, 108, 156, 300], 13089970/10^8, 327624525/10^8⟩
theorem cell1297_ok : cell1297.linearCheck = true ∨ cell1297.check = true :=
  Or.inl (by decide +kernel)

def cell1298 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 6, 13], ![12, 108, 108, 156, 324], 13089970/10^8, 309693344/10^8⟩
theorem cell1298_ok : cell1298.linearCheck = true ∨ cell1298.check = true :=
  Or.inr (by decide +kernel)

def cell1299 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 6, 18], ![12, 108, 108, 156, 444], 13089970/10^8, 339317306/10^8⟩
theorem cell1299_ok : cell1299.linearCheck = true ∨ cell1299.check = true :=
  Or.inl (by decide +kernel)

def cell1300 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 6, 19], ![12, 108, 108, 156, 468], 13089970/10^8, 363859847/10^8⟩
theorem cell1300_ok : cell1300.linearCheck = true ∨ cell1300.check = true :=
  Or.inl (by decide +kernel)

def cell1301 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 7, 10], ![12, 108, 108, 180, 252], 13089970/10^8, 359074495/10^8⟩
theorem cell1301_ok : cell1301.linearCheck = true ∨ cell1301.check = true :=
  Or.inl (by decide +kernel)

def cell1302 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 7, 11], ![12, 108, 108, 180, 276], 13089970/10^8, 333302086/10^8⟩
theorem cell1302_ok : cell1302.linearCheck = true ∨ cell1302.check = true :=
  Or.inl (by decide +kernel)

def cell1303 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 7, 12], ![12, 108, 108, 180, 300], 13089970/10^8, 309738502/10^8⟩
theorem cell1303_ok : cell1303.linearCheck = true ∨ cell1303.check = true :=
  Or.inr (by decide +kernel)

def cell1304 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 7, 18], ![12, 108, 108, 180, 444], 13089970/10^8, 315026105/10^8⟩
theorem cell1304_ok : cell1304.linearCheck = true ∨ cell1304.check = true :=
  Or.inl (by decide +kernel)

def cell1305 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 7, 19], ![12, 108, 108, 180, 468], 13089970/10^8, 339317306/10^8⟩
theorem cell1305_ok : cell1305.linearCheck = true ∨ cell1305.check = true :=
  Or.inl (by decide +kernel)

def cell1306 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 8, 10], ![12, 108, 108, 204, 252], 13089970/10^8, 338353979/10^8⟩
theorem cell1306_ok : cell1306.linearCheck = true ∨ cell1306.check = true :=
  Or.inl (by decide +kernel)

def cell1307 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 8, 11], ![12, 108, 108, 204, 276], 13089970/10^8, 312414733/10^8⟩
theorem cell1307_ok : cell1307.linearCheck = true ∨ cell1307.check = true :=
  Or.inl (by decide +kernel)

def cell1308 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 8, 19], ![12, 108, 108, 204, 468], 13089970/10^8, 313350072/10^8⟩
theorem cell1308_ok : cell1308.linearCheck = true ∨ cell1308.check = true :=
  Or.inl (by decide +kernel)

def cell1309 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 8, 20], ![12, 108, 108, 204, 492], 13089970/10^8, 339317306/10^8⟩
theorem cell1309_ok : cell1309.linearCheck = true ∨ cell1309.check = true :=
  Or.inl (by decide +kernel)

def cell1310 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 8, 21], ![12, 108, 108, 204, 516], 13089970/10^8, 365101259/10^8⟩
theorem cell1310_ok : cell1310.linearCheck = true ∨ cell1310.check = true :=
  Or.inl (by decide +kernel)

def cell1311 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 9, 10], ![12, 108, 108, 228, 252], 13089970/10^8, 314642990/10^8⟩
theorem cell1311_ok : cell1311.linearCheck = true ∨ cell1311.check = true :=
  Or.inl (by decide +kernel)

def cell1312 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 9, 20], ![12, 108, 108, 228, 492], 13089970/10^8, 313586520/10^8⟩
theorem cell1312_ok : cell1312.linearCheck = true ∨ cell1312.check = true :=
  Or.inl (by decide +kernel)

def cell1313 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 9, 21], ![12, 108, 108, 228, 516], 13089970/10^8, 339317306/10^8⟩
theorem cell1313_ok : cell1313.linearCheck = true ∨ cell1313.check = true :=
  Or.inl (by decide +kernel)

def cell1314 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 10, 15], ![12, 108, 108, 252, 372], 13089970/10^8, 198897258/10^8⟩
theorem cell1314_ok : cell1314.linearCheck = true ∨ cell1314.check = true :=
  Or.inr (by decide +kernel)

def cell1315 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 10, 21], ![12, 108, 108, 252, 516], 13089970/10^8, 315715156/10^8⟩
theorem cell1315_ok : cell1315.linearCheck = true ∨ cell1315.check = true :=
  Or.inl (by decide +kernel)

def cell1316 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 11, 13], ![12, 108, 108, 276, 324], 13089970/10^8, 192031738/10^8⟩
theorem cell1316_ok : cell1316.linearCheck = true ∨ cell1316.check = true :=
  Or.inr (by decide +kernel)

def cell1317 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 11, 14], ![12, 108, 108, 276, 348], 13089970/10^8, 178744520/10^8⟩
theorem cell1317_ok : cell1317.linearCheck = true ∨ cell1317.check = true :=
  Or.inl (by decide +kernel)

def cell1318 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 11, 15], ![12, 108, 108, 276, 372], 13089970/10^8, 175161815/10^8⟩
theorem cell1318_ok : cell1318.linearCheck = true ∨ cell1318.check = true :=
  Or.inl (by decide +kernel)

def cell1319 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 11, 16], ![12, 108, 108, 276, 396], 13089970/10^8, 182095500/10^8⟩
theorem cell1319_ok : cell1319.linearCheck = true ∨ cell1319.check = true :=
  Or.inr (by decide +kernel)

def cell1320 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 12, 12], ![12, 108, 108, 300, 300], 13089970/10^8, 188357214/10^8⟩
theorem cell1320_ok : cell1320.linearCheck = true ∨ cell1320.check = true :=
  Or.inr (by decide +kernel)

def cell1321 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 12, 13], ![12, 108, 108, 300, 324], 13089970/10^8, 168954063/10^8⟩
theorem cell1321_ok : cell1321.linearCheck = true ∨ cell1321.check = true :=
  Or.inl (by decide +kernel)

def cell1322 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 12, 14], ![12, 108, 108, 300, 348], 13089970/10^8, 157477790/10^8⟩
theorem cell1322_ok : cell1322.linearCheck = true ∨ cell1322.check = true :=
  Or.inl (by decide +kernel)

def cell1323 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 12, 15], ![12, 108, 108, 300, 372], 13089970/10^8, 156509027/10^8⟩
theorem cell1323_ok : cell1323.linearCheck = true ∨ cell1323.check = true :=
  Or.inl (by decide +kernel)

def cell1324 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 12, 16], ![12, 108, 108, 300, 396], 13089970/10^8, 166293923/10^8⟩
theorem cell1324_ok : cell1324.linearCheck = true ∨ cell1324.check = true :=
  Or.inl (by decide +kernel)

def cell1325 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 12, 17], ![12, 108, 108, 300, 420], 13089970/10^8, 184552920/10^8⟩
theorem cell1325_ok : cell1325.linearCheck = true ∨ cell1325.check = true :=
  Or.inr (by decide +kernel)

def cell1326 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 13, 13], ![12, 108, 108, 324, 324], 13089970/10^8, 151576640/10^8⟩
theorem cell1326_ok : cell1326.linearCheck = true ∨ cell1326.check = true :=
  Or.inl (by decide +kernel)

def cell1327 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 13, 14], ![12, 108, 108, 324, 348], 13089970/10^8, 143337998/10^8⟩
theorem cell1327_ok : cell1327.linearCheck = true ∨ cell1327.check = true :=
  Or.inl (by decide +kernel)

def cell1328 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 13, 15], ![12, 108, 108, 324, 372], 13089970/10^8, 146362450/10^8⟩
theorem cell1328_ok : cell1328.linearCheck = true ∨ cell1328.check = true :=
  Or.inl (by decide +kernel)

def cell1329 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 13, 16], ![12, 108, 108, 324, 396], 13089970/10^8, 159825915/10^8⟩
theorem cell1329_ok : cell1329.linearCheck = true ∨ cell1329.check = true :=
  Or.inl (by decide +kernel)

def cell1330 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 13, 17], ![12, 108, 108, 324, 420], 13089970/10^8, 180643069/10^8⟩
theorem cell1330_ok : cell1330.linearCheck = true ∨ cell1330.check = true :=
  Or.inr (by decide +kernel)

def cell1331 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 14, 16], ![12, 108, 108, 348, 396], 13089970/10^8, 164239103/10^8⟩
theorem cell1331_ok : cell1331.linearCheck = true ∨ cell1331.check = true :=
  Or.inl (by decide +kernel)

def cell1332 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 14, 17], ![12, 108, 108, 348, 420], 13089970/10^8, 187151920/10^8⟩
theorem cell1332_ok : cell1332.linearCheck = true ∨ cell1332.check = true :=
  Or.inr (by decide +kernel)

def cell1333 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 15, 16], ![12, 108, 108, 372, 396], 13089970/10^8, 178456396/10^8⟩
theorem cell1333_ok : cell1333.linearCheck = true ∨ cell1333.check = true :=
  Or.inl (by decide +kernel)

def cell1334 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 16, 21], ![12, 108, 108, 396, 516], 13089970/10^8, 319867766/10^8⟩
theorem cell1334_ok : cell1334.linearCheck = true ∨ cell1334.check = true :=
  Or.inl (by decide +kernel)

def cell1335 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 16, 22], ![12, 108, 108, 396, 540], 13089970/10^8, 336571931/10^8⟩
theorem cell1335_ok : cell1335.linearCheck = true ∨ cell1335.check = true :=
  Or.inl (by decide +kernel)

def cell1336 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 16, 23], ![12, 108, 108, 396, 564], 13089970/10^8, 349007680/10^8⟩
theorem cell1336_ok : cell1336.linearCheck = true ∨ cell1336.check = true :=
  Or.inl (by decide +kernel)

def cell1337 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 17, 20], ![12, 108, 108, 420, 492], 13089970/10^8, 324082800/10^8⟩
theorem cell1337_ok : cell1337.linearCheck = true ∨ cell1337.check = true :=
  Or.inl (by decide +kernel)

def cell1338 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 17, 21], ![12, 108, 108, 420, 516], 13089970/10^8, 344047580/10^8⟩
theorem cell1338_ok : cell1338.linearCheck = true ∨ cell1338.check = true :=
  Or.inl (by decide +kernel)

def cell1339 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 17, 22], ![12, 108, 108, 420, 540], 13089970/10^8, 360120502/10^8⟩
theorem cell1339_ok : cell1339.linearCheck = true ∨ cell1339.check = true :=
  Or.inl (by decide +kernel)

def cell1340 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 17, 23], ![12, 108, 108, 420, 564], 13089970/10^8, 371769380/10^8⟩
theorem cell1340_ok : cell1340.linearCheck = true ∨ cell1340.check = true :=
  Or.inl (by decide +kernel)

def cell1341 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 18, 19], ![12, 108, 108, 444, 468], 13089970/10^8, 327062741/10^8⟩
theorem cell1341_ok : cell1341.linearCheck = true ∨ cell1341.check = true :=
  Or.inl (by decide +kernel)

def cell1342 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 18, 20], ![12, 108, 108, 444, 492], 13089970/10^8, 350144940/10^8⟩
theorem cell1342_ok : cell1342.linearCheck = true ∨ cell1342.check = true :=
  Or.inl (by decide +kernel)

def cell1343 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 18, 21], ![12, 108, 108, 444, 516], 13089970/10^8, 370005835/10^8⟩
theorem cell1343_ok : cell1343.linearCheck = true ∨ cell1343.check = true :=
  Or.inl (by decide +kernel)

def cell1344 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 19, 19], ![12, 108, 108, 468, 468], 13089970/10^8, 352459630/10^8⟩
theorem cell1344_ok : cell1344.linearCheck = true ∨ cell1344.check = true :=
  Or.inl (by decide +kernel)

def cell1345 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 19, 20], ![12, 108, 108, 468, 492], 13089970/10^8, 375733626/10^8⟩
theorem cell1345_ok : cell1345.linearCheck = true ∨ cell1345.check = true :=
  Or.inl (by decide +kernel)

def cell1346 : QuadraticCell :=
  ⟨24, ![0, 4, 4, 19, 21], ![12, 108, 108, 468, 516], 13089970/10^8, 395801669/10^8⟩
theorem cell1346_ok : cell1346.linearCheck = true ∨ cell1346.check = true :=
  Or.inl (by decide +kernel)

def cell1347 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 5, 16], ![12, 108, 132, 132, 396], 13089970/10^8, 308873286/10^8⟩
theorem cell1347_ok : cell1347.linearCheck = true ∨ cell1347.check = true :=
  Or.inr (by decide +kernel)

def cell1348 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 5, 17], ![12, 108, 132, 132, 420], 13089970/10^8, 323400660/10^8⟩
theorem cell1348_ok : cell1348.linearCheck = true ∨ cell1348.check = true :=
  Or.inl (by decide +kernel)

def cell1349 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 6, 10], ![12, 108, 132, 156, 252], 13089970/10^8, 371476473/10^8⟩
theorem cell1349_ok : cell1349.linearCheck = true ∨ cell1349.check = true :=
  Or.inl (by decide +kernel)

def cell1350 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 6, 11], ![12, 108, 132, 156, 276], 13089970/10^8, 345642986/10^8⟩
theorem cell1350_ok : cell1350.linearCheck = true ∨ cell1350.check = true :=
  Or.inl (by decide +kernel)

def cell1351 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 6, 12], ![12, 108, 132, 156, 300], 13089970/10^8, 321886952/10^8⟩
theorem cell1351_ok : cell1351.linearCheck = true ∨ cell1351.check = true :=
  Or.inl (by decide +kernel)

def cell1352 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 6, 13], ![12, 108, 132, 156, 324], 13089970/10^8, 302492751/10^8⟩
theorem cell1352_ok : cell1352.linearCheck = true ∨ cell1352.check = true :=
  Or.inr (by decide +kernel)

def cell1353 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 6, 18], ![12, 108, 132, 156, 444], 13089970/10^8, 323400660/10^8⟩
theorem cell1353_ok : cell1353.linearCheck = true ∨ cell1353.check = true :=
  Or.inl (by decide +kernel)

def cell1354 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 6, 19], ![12, 108, 132, 156, 468], 13089970/10^8, 347369223/10^8⟩
theorem cell1354_ok : cell1354.linearCheck = true ∨ cell1354.check = true :=
  Or.inl (by decide +kernel)

def cell1355 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 7, 10], ![12, 108, 132, 180, 252], 13089970/10^8, 356007021/10^8⟩
theorem cell1355_ok : cell1355.linearCheck = true ∨ cell1355.check = true :=
  Or.inl (by decide +kernel)

def cell1356 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 7, 11], ![12, 108, 132, 180, 276], 13089970/10^8, 329995131/10^8⟩
theorem cell1356_ok : cell1356.linearCheck = true ∨ cell1356.check = true :=
  Or.inl (by decide +kernel)

def cell1357 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 7, 12], ![12, 108, 132, 180, 300], 13089970/10^8, 305600530/10^8⟩
theorem cell1357_ok : cell1357.linearCheck = true ∨ cell1357.check = true :=
  Or.inr (by decide +kernel)

def cell1358 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 7, 19], ![12, 108, 132, 180, 468], 13089970/10^8, 323400660/10^8⟩
theorem cell1358_ok : cell1358.linearCheck = true ∨ cell1358.check = true :=
  Or.inl (by decide +kernel)

def cell1359 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 8, 10], ![12, 108, 132, 204, 252], 13089970/10^8, 336531847/10^8⟩
theorem cell1359_ok : cell1359.linearCheck = true ∨ cell1359.check = true :=
  Or.inl (by decide +kernel)

def cell1360 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 8, 11], ![12, 108, 132, 204, 276], 13089970/10^8, 310440389/10^8⟩
theorem cell1360_ok : cell1360.linearCheck = true ∨ cell1360.check = true :=
  Or.inl (by decide +kernel)

def cell1361 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 8, 20], ![12, 108, 132, 204, 492], 13089970/10^8, 323400660/10^8⟩
theorem cell1361_ok : cell1361.linearCheck = true ∨ cell1361.check = true :=
  Or.inl (by decide +kernel)

def cell1362 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 8, 21], ![12, 108, 132, 204, 516], 13089970/10^8, 349384028/10^8⟩
theorem cell1362_ok : cell1362.linearCheck = true ∨ cell1362.check = true :=
  Or.inl (by decide +kernel)

def cell1363 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 9, 10], ![12, 108, 132, 228, 252], 13089970/10^8, 313770560/10^8⟩
theorem cell1363_ok : cell1363.linearCheck = true ∨ cell1363.check = true :=
  Or.inl (by decide +kernel)

def cell1364 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 9, 21], ![12, 108, 132, 228, 516], 13089970/10^8, 323400660/10^8⟩
theorem cell1364_ok : cell1364.linearCheck = true ∨ cell1364.check = true :=
  Or.inl (by decide +kernel)

def cell1365 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 10, 14], ![12, 108, 132, 252, 348], 13089970/10^8, 198282754/10^8⟩
theorem cell1365_ok : cell1365.linearCheck = true ∨ cell1365.check = true :=
  Or.inr (by decide +kernel)

def cell1366 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 10, 15], ![12, 108, 132, 252, 372], 13089970/10^8, 190226868/10^8⟩
theorem cell1366_ok : cell1366.linearCheck = true ∨ cell1366.check = true :=
  Or.inr (by decide +kernel)

def cell1367 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 10, 16], ![12, 108, 132, 252, 396], 13089970/10^8, 192338462/10^8⟩
theorem cell1367_ok : cell1367.linearCheck = true ∨ cell1367.check = true :=
  Or.inr (by decide +kernel)

def cell1368 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 11, 13], ![12, 108, 132, 276, 324], 13089970/10^8, 188802695/10^8⟩
theorem cell1368_ok : cell1368.linearCheck = true ∨ cell1368.check = true :=
  Or.inr (by decide +kernel)

def cell1369 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 11, 14], ![12, 108, 132, 276, 348], 13089970/10^8, 172499592/10^8⟩
theorem cell1369_ok : cell1369.linearCheck = true ∨ cell1369.check = true :=
  Or.inl (by decide +kernel)

def cell1370 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 11, 15], ![12, 108, 132, 276, 372], 13089970/10^8, 165250729/10^8⟩
theorem cell1370_ok : cell1370.linearCheck = true ∨ cell1370.check = true :=
  Or.inl (by decide +kernel)

def cell1371 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 11, 16], ![12, 108, 132, 276, 396], 13089970/10^8, 168725778/10^8⟩
theorem cell1371_ok : cell1371.linearCheck = true ∨ cell1371.check = true :=
  Or.inl (by decide +kernel)

def cell1372 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 11, 17], ![12, 108, 132, 276, 420], 13089970/10^8, 182095500/10^8⟩
theorem cell1372_ok : cell1372.linearCheck = true ∨ cell1372.check = true :=
  Or.inr (by decide +kernel)

def cell1373 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 12], ![12, 108, 132, 300, 300], 13089970/10^8, 185950077/10^8⟩
theorem cell1373_ok : cell1373.linearCheck = true ∨ cell1373.check = true :=
  Or.inr (by decide +kernel)

def cell1374 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 13], ![12, 108, 132, 300, 324], 13089970/10^8, 164204089/10^8⟩
theorem cell1374_ok : cell1374.linearCheck = true ∨ cell1374.check = true :=
  Or.inl (by decide +kernel)

def cell1375 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 14], ![12, 108, 132, 300, 348], 13089970/10^8, 149174389/10^8⟩
theorem cell1375_ok : cell1375.linearCheck = true ∨ cell1375.check = true :=
  Or.inl (by decide +kernel)

def cell1376 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 15], ![12, 108, 132, 300, 372], 13089970/10^8, 144112650/10^8⟩
theorem cell1376_ok : cell1376.linearCheck = true ∨ cell1376.check = true :=
  Or.inl (by decide +kernel)

def cell1377 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 16], ![12, 108, 132, 300, 396], 13089970/10^8, 150367962/10^8⟩
theorem cell1377_ok : cell1377.linearCheck = true ∨ cell1377.check = true :=
  Or.inl (by decide +kernel)

def cell1378 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 17], ![12, 108, 132, 300, 420], 13089970/10^8, 166293923/10^8⟩
theorem cell1378_ok : cell1378.linearCheck = true ∨ cell1378.check = true :=
  Or.inl (by decide +kernel)

def cell1379 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 12, 18], ![12, 108, 132, 300, 444], 13089970/10^8, 188558236/10^8⟩
theorem cell1379_ok : cell1379.linearCheck = true ∨ cell1379.check = true :=
  Or.inr (by decide +kernel)

def cell1380 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 13, 13], ![12, 108, 132, 324, 324], 13089970/10^8, 143914911/10^8⟩
theorem cell1380_ok : cell1380.linearCheck = true ∨ cell1380.check = true :=
  Or.inl (by decide +kernel)

def cell1381 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 13, 14], ![12, 108, 132, 324, 348], 13089970/10^8, 131598033/10^8⟩
theorem cell1381_ok : cell1381.linearCheck = true ∨ cell1381.check = true :=
  Or.inl (by decide +kernel)

def cell1382 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 13, 15], ![12, 108, 132, 324, 372], 13089970/10^8, 130437202/10^8⟩
theorem cell1382_ok : cell1382.linearCheck = true ∨ cell1382.check = true :=
  Or.inl (by decide +kernel)

def cell1383 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 13, 16], ![12, 108, 132, 324, 396], 13089970/10^8, 140782438/10^8⟩
theorem cell1383_ok : cell1383.linearCheck = true ∨ cell1383.check = true :=
  Or.inl (by decide +kernel)

def cell1384 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 13, 17], ![12, 108, 132, 324, 420], 13089970/10^8, 159825915/10^8⟩
theorem cell1384_ok : cell1384.linearCheck = true ∨ cell1384.check = true :=
  Or.inl (by decide +kernel)

def cell1385 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 13, 18], ![12, 108, 132, 324, 444], 13089970/10^8, 183841302/10^8⟩
theorem cell1385_ok : cell1385.linearCheck = true ∨ cell1385.check = true :=
  Or.inr (by decide +kernel)

def cell1386 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 14, 16], ![12, 108, 132, 348, 396], 13089970/10^8, 142429251/10^8⟩
theorem cell1386_ok : cell1386.linearCheck = true ∨ cell1386.check = true :=
  Or.inl (by decide +kernel)

def cell1387 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 14, 17], ![12, 108, 132, 348, 420], 13089970/10^8, 164239103/10^8⟩
theorem cell1387_ok : cell1387.linearCheck = true ∨ cell1387.check = true :=
  Or.inl (by decide +kernel)

def cell1388 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 14, 18], ![12, 108, 132, 348, 444], 13089970/10^8, 189497408/10^8⟩
theorem cell1388_ok : cell1388.linearCheck = true ∨ cell1388.check = true :=
  Or.inr (by decide +kernel)

def cell1389 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 15, 16], ![12, 108, 132, 372, 396], 13089970/10^8, 154848086/10^8⟩
theorem cell1389_ok : cell1389.linearCheck = true ∨ cell1389.check = true :=
  Or.inl (by decide +kernel)

def cell1390 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 15, 17], ![12, 108, 132, 372, 420], 13089970/10^8, 178456396/10^8⟩
theorem cell1390_ok : cell1390.linearCheck = true ∨ cell1390.check = true :=
  Or.inl (by decide +kernel)

def cell1391 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 16, 16], ![12, 108, 132, 396, 396], 13089970/10^8, 175053183/10^8⟩
theorem cell1391_ok : cell1391.linearCheck = true ∨ cell1391.check = true :=
  Or.inl (by decide +kernel)

def cell1392 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 16, 22], ![12, 108, 132, 396, 540], 13089970/10^8, 313428652/10^8⟩
theorem cell1392_ok : cell1392.linearCheck = true ∨ cell1392.check = true :=
  Or.inl (by decide +kernel)

def cell1393 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 16, 23], ![12, 108, 132, 396, 564], 13089970/10^8, 326746409/10^8⟩
theorem cell1393_ok : cell1393.linearCheck = true ∨ cell1393.check = true :=
  Or.inl (by decide +kernel)

def cell1394 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 17, 21], ![12, 108, 132, 420, 516], 13089970/10^8, 319867766/10^8⟩
theorem cell1394_ok : cell1394.linearCheck = true ∨ cell1394.check = true :=
  Or.inl (by decide +kernel)

def cell1395 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 17, 22], ![12, 108, 132, 420, 540], 13089970/10^8, 336571931/10^8⟩
theorem cell1395_ok : cell1395.linearCheck = true ∨ cell1395.check = true :=
  Or.inl (by decide +kernel)

def cell1396 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 17, 23], ![12, 108, 132, 420, 564], 13089970/10^8, 349007680/10^8⟩
theorem cell1396_ok : cell1396.linearCheck = true ∨ cell1396.check = true :=
  Or.inl (by decide +kernel)

def cell1397 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 18, 20], ![12, 108, 132, 444, 492], 13089970/10^8, 325442909/10^8⟩
theorem cell1397_ok : cell1397.linearCheck = true ∨ cell1397.check = true :=
  Or.inl (by decide +kernel)

def cell1398 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 18, 21], ![12, 108, 132, 444, 516], 13089970/10^8, 345737535/10^8⟩
theorem cell1398_ok : cell1398.linearCheck = true ∨ cell1398.check = true :=
  Or.inl (by decide +kernel)

def cell1399 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 19, 19], ![12, 108, 132, 468, 468], 13089970/10^8, 327601585/10^8⟩
theorem cell1399_ok : cell1399.linearCheck = true ∨ cell1399.check = true :=
  Or.inl (by decide +kernel)

def cell1400 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 19, 20], ![12, 108, 132, 468, 492], 13089970/10^8, 351150968/10^8⟩
theorem cell1400_ok : cell1400.linearCheck = true ∨ cell1400.check = true :=
  Or.inl (by decide +kernel)

def cell1401 : QuadraticCell :=
  ⟨24, ![0, 4, 5, 19, 21], ![12, 108, 132, 468, 516], 13089970/10^8, 371629819/10^8⟩
theorem cell1401_ok : cell1401.linearCheck = true ∨ cell1401.check = true :=
  Or.inl (by decide +kernel)

def cell1402 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 6, 10], ![12, 108, 156, 156, 252], 13089970/10^8, 362083465/10^8⟩
theorem cell1402_ok : cell1402.linearCheck = true ∨ cell1402.check = true :=
  Or.inl (by decide +kernel)

def cell1403 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 6, 11], ![12, 108, 156, 156, 276], 13089970/10^8, 336052825/10^8⟩
theorem cell1403_ok : cell1403.linearCheck = true ∨ cell1403.check = true :=
  Or.inl (by decide +kernel)

def cell1404 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 6, 12], ![12, 108, 156, 156, 300], 13089970/10^8, 311566425/10^8⟩
theorem cell1404_ok : cell1404.linearCheck = true ∨ cell1404.check = true :=
  Or.inl (by decide +kernel)

def cell1405 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 6, 19], ![12, 108, 156, 156, 468], 13089970/10^8, 327037330/10^8⟩
theorem cell1405_ok : cell1405.linearCheck = true ∨ cell1405.check = true :=
  Or.inl (by decide +kernel)

def cell1406 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 7, 10], ![12, 108, 156, 180, 252], 13089970/10^8, 348090777/10^8⟩
theorem cell1406_ok : cell1406.linearCheck = true ∨ cell1406.check = true :=
  Or.inl (by decide +kernel)

def cell1407 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 7, 11], ![12, 108, 156, 180, 276], 13089970/10^8, 321987172/10^8⟩
theorem cell1407_ok : cell1407.linearCheck = true ∨ cell1407.check = true :=
  Or.inl (by decide +kernel)

def cell1408 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 8, 8], ![12, 108, 156, 204, 204], 13089970/10^8, 377469348/10^8⟩
theorem cell1408_ok : cell1408.linearCheck = true ∨ cell1408.check = true :=
  Or.inl (by decide +kernel)

def cell1409 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 8, 9], ![12, 108, 156, 204, 228], 13089970/10^8, 354916413/10^8⟩
theorem cell1409_ok : cell1409.linearCheck = true ∨ cell1409.check = true :=
  Or.inl (by decide +kernel)

def cell1410 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 8, 10], ![12, 108, 156, 204, 252], 13089970/10^8, 329939750/10^8⟩
theorem cell1410_ok : cell1410.linearCheck = true ∨ cell1410.check = true :=
  Or.inl (by decide +kernel)

def cell1411 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 8, 21], ![12, 108, 156, 204, 516], 13089970/10^8, 329711994/10^8⟩
theorem cell1411_ok : cell1411.linearCheck = true ∨ cell1411.check = true :=
  Or.inl (by decide +kernel)

def cell1412 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 9, 9], ![12, 108, 156, 228, 228], 13089970/10^8, 332883130/10^8⟩
theorem cell1412_ok : cell1412.linearCheck = true ∨ cell1412.check = true :=
  Or.inl (by decide +kernel)

def cell1413 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 9, 10], ![12, 108, 156, 228, 252], 13089970/10^8, 308256844/10^8⟩
theorem cell1413_ok : cell1413.linearCheck = true ∨ cell1413.check = true :=
  Or.inr (by decide +kernel)

def cell1414 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 10, 14], ![12, 108, 156, 252, 348], 13089970/10^8, 189436977/10^8⟩
theorem cell1414_ok : cell1414.linearCheck = true ∨ cell1414.check = true :=
  Or.inr (by decide +kernel)

def cell1415 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 10, 15], ![12, 108, 156, 252, 372], 13089970/10^8, 178305400/10^8⟩
theorem cell1415_ok : cell1415.linearCheck = true ∨ cell1415.check = true :=
  Or.inl (by decide +kernel)

def cell1416 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 10, 16], ![12, 108, 156, 252, 396], 13089970/10^8, 177257651/10^8⟩
theorem cell1416_ok : cell1416.linearCheck = true ∨ cell1416.check = true :=
  Or.inl (by decide +kernel)

def cell1417 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 10, 17], ![12, 108, 156, 252, 420], 13089970/10^8, 186531854/10^8⟩
theorem cell1417_ok : cell1417.linearCheck = true ∨ cell1417.check = true :=
  Or.inr (by decide +kernel)

def cell1418 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 10, 23], ![12, 108, 156, 252, 564], 13089970/10^8, 325919236/10^8⟩
theorem cell1418_ok : cell1418.linearCheck = true ∨ cell1418.check = true :=
  Or.inl (by decide +kernel)

def cell1419 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 11, 13], ![12, 108, 156, 276, 324], 13089970/10^8, 182348624/10^8⟩
theorem cell1419_ok : cell1419.linearCheck = true ∨ cell1419.check = true :=
  Or.inr (by decide +kernel)

def cell1420 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 11, 14], ![12, 108, 156, 276, 348], 13089970/10^8, 163337653/10^8⟩
theorem cell1420_ok : cell1420.linearCheck = true ∨ cell1420.check = true :=
  Or.inl (by decide +kernel)

def cell1421 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 11, 15], ![12, 108, 156, 276, 372], 13089970/10^8, 152535635/10^8⟩
theorem cell1421_ok : cell1421.linearCheck = true ∨ cell1421.check = true :=
  Or.inl (by decide +kernel)

def cell1422 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 11, 16], ![12, 108, 156, 276, 396], 13089970/10^8, 152470786/10^8⟩
theorem cell1422_ok : cell1422.linearCheck = true ∨ cell1422.check = true :=
  Or.inl (by decide +kernel)

def cell1423 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 11, 17], ![12, 108, 156, 276, 420], 13089970/10^8, 163160040/10^8⟩
theorem cell1423_ok : cell1423.linearCheck = true ∨ cell1423.check = true :=
  Or.inl (by decide +kernel)

def cell1424 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 11, 18], ![12, 108, 156, 276, 444], 13089970/10^8, 182095500/10^8⟩
theorem cell1424_ok : cell1424.linearCheck = true ∨ cell1424.check = true :=
  Or.inr (by decide +kernel)

def cell1425 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 12, 12], ![12, 108, 156, 300, 300], 13089970/10^8, 180373933/10^8⟩
theorem cell1425_ok : cell1425.linearCheck = true ∨ cell1425.check = true :=
  Or.inr (by decide +kernel)

def cell1426 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 12, 13], ![12, 108, 156, 300, 324], 13089970/10^8, 156740377/10^8⟩
theorem cell1426_ok : cell1426.linearCheck = true ∨ cell1426.check = true :=
  Or.inl (by decide +kernel)

def cell1427 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 12, 18], ![12, 108, 156, 300, 444], 13089970/10^8, 166293923/10^8⟩
theorem cell1427_ok : cell1427.linearCheck = true ∨ cell1427.check = true :=
  Or.inl (by decide +kernel)

def cell1428 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 12, 19], ![12, 108, 156, 300, 468], 13089970/10^8, 191197985/10^8⟩
theorem cell1428_ok : cell1428.linearCheck = true ∨ cell1428.check = true :=
  Or.inr (by decide +kernel)

def cell1429 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 13, 13], ![12, 108, 156, 324, 324], 13089970/10^8, 134027247/10^8⟩
theorem cell1429_ok : cell1429.linearCheck = true ∨ cell1429.check = true :=
  Or.inl (by decide +kernel)

def cell1430 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 13, 18], ![12, 108, 156, 324, 444], 13089970/10^8, 159825915/10^8⟩
theorem cell1430_ok : cell1430.linearCheck = true ∨ cell1430.check = true :=
  Or.inl (by decide +kernel)

def cell1431 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 13, 19], ![12, 108, 156, 324, 468], 13089970/10^8, 185599903/10^8⟩
theorem cell1431_ok : cell1431.linearCheck = true ∨ cell1431.check = true :=
  Or.inr (by decide +kernel)

def cell1432 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 14, 18], ![12, 108, 156, 348, 444], 13089970/10^8, 164239103/10^8⟩
theorem cell1432_ok : cell1432.linearCheck = true ∨ cell1432.check = true :=
  Or.inl (by decide +kernel)

def cell1433 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 14, 19], ![12, 108, 156, 348, 468], 13089970/10^8, 190342443/10^8⟩
theorem cell1433_ok : cell1433.linearCheck = true ∨ cell1433.check = true :=
  Or.inr (by decide +kernel)

def cell1434 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 15, 18], ![12, 108, 156, 372, 444], 13089970/10^8, 178456396/10^8⟩
theorem cell1434_ok : cell1434.linearCheck = true ∨ cell1434.check = true :=
  Or.inl (by decide +kernel)

def cell1435 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 17, 22], ![12, 108, 156, 420, 540], 13089970/10^8, 311035516/10^8⟩
theorem cell1435_ok : cell1435.linearCheck = true ∨ cell1435.check = true :=
  Or.inl (by decide +kernel)

def cell1436 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 17, 23], ![12, 108, 156, 420, 564], 13089970/10^8, 323907435/10^8⟩
theorem cell1436_ok : cell1436.linearCheck = true ∨ cell1436.check = true :=
  Or.inl (by decide +kernel)

def cell1437 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 18, 21], ![12, 108, 156, 444, 516], 13089970/10^8, 319867766/10^8⟩
theorem cell1437_ok : cell1437.linearCheck = true ∨ cell1437.check = true :=
  Or.inl (by decide +kernel)

def cell1438 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 18, 22], ![12, 108, 156, 444, 540], 13089970/10^8, 336571931/10^8⟩
theorem cell1438_ok : cell1438.linearCheck = true ∨ cell1438.check = true :=
  Or.inl (by decide +kernel)

def cell1439 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 18, 23], ![12, 108, 156, 444, 564], 13089970/10^8, 349007680/10^8⟩
theorem cell1439_ok : cell1439.linearCheck = true ∨ cell1439.check = true :=
  Or.inl (by decide +kernel)

def cell1440 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 19, 20], ![12, 108, 156, 468, 492], 13089970/10^8, 325169471/10^8⟩
theorem cell1440_ok : cell1440.linearCheck = true ∨ cell1440.check = true :=
  Or.inl (by decide +kernel)

def cell1441 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 19, 21], ![12, 108, 156, 468, 516], 13089970/10^8, 345793495/10^8⟩
theorem cell1441_ok : cell1441.linearCheck = true ∨ cell1441.check = true :=
  Or.inl (by decide +kernel)

def cell1442 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 19, 22], ![12, 108, 156, 468, 540], 13089970/10^8, 362632296/10^8⟩
theorem cell1442_ok : cell1442.linearCheck = true ∨ cell1442.check = true :=
  Or.inl (by decide +kernel)

def cell1443 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 19, 23], ![12, 108, 156, 468, 564], 13089970/10^8, 375112465/10^8⟩
theorem cell1443_ok : cell1443.linearCheck = true ∨ cell1443.check = true :=
  Or.inl (by decide +kernel)

def cell1444 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 20, 20], ![12, 108, 156, 492, 492], 13089970/10^8, 349144657/10^8⟩
theorem cell1444_ok : cell1444.linearCheck = true ∨ cell1444.check = true :=
  Or.inl (by decide +kernel)

def cell1445 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 20, 21], ![12, 108, 156, 492, 516], 13089970/10^8, 370211390/10^8⟩
theorem cell1445_ok : cell1445.linearCheck = true ∨ cell1445.check = true :=
  Or.inl (by decide +kernel)

def cell1446 : QuadraticCell :=
  ⟨24, ![0, 4, 6, 21, 21], ![12, 108, 156, 516, 516], 13089970/10^8, 391885088/10^8⟩
theorem cell1446_ok : cell1446.linearCheck = true ∨ cell1446.check = true :=
  Or.inl (by decide +kernel)

def cell1447 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 7, 10], ![12, 108, 180, 180, 252], 13089970/10^8, 335548670/10^8⟩
theorem cell1447_ok : cell1447.linearCheck = true ∨ cell1447.check = true :=
  Or.inl (by decide +kernel)

def cell1448 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 7, 11], ![12, 108, 180, 180, 276], 13089970/10^8, 309488195/10^8⟩
theorem cell1448_ok : cell1448.linearCheck = true ∨ cell1448.check = true :=
  Or.inr (by decide +kernel)

def cell1449 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 8, 8], ![12, 108, 180, 204, 204], 13089970/10^8, 364802998/10^8⟩
theorem cell1449_ok : cell1449.linearCheck = true ∨ cell1449.check = true :=
  Or.inl (by decide +kernel)

def cell1450 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 8, 9], ![12, 108, 180, 204, 228], 13089970/10^8, 343138664/10^8⟩
theorem cell1450_ok : cell1450.linearCheck = true ∨ cell1450.check = true :=
  Or.inl (by decide +kernel)

def cell1451 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 8, 10], ![12, 108, 180, 204, 252], 13089970/10^8, 318751446/10^8⟩
theorem cell1451_ok : cell1451.linearCheck = true ∨ cell1451.check = true :=
  Or.inl (by decide +kernel)

def cell1452 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 9, 9], ![12, 108, 180, 228, 228], 13089970/10^8, 322133552/10^8⟩
theorem cell1452_ok : cell1452.linearCheck = true ∨ cell1452.check = true :=
  Or.inl (by decide +kernel)

def cell1453 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 9, 15], ![12, 108, 180, 228, 372], 13089970/10^8, 188802695/10^8⟩
theorem cell1453_ok : cell1453.linearCheck = true ∨ cell1453.check = true :=
  Or.inr (by decide +kernel)

def cell1454 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 9, 16], ![12, 108, 180, 228, 396], 13089970/10^8, 185230001/10^8⟩
theorem cell1454_ok : cell1454.linearCheck = true ∨ cell1454.check = true :=
  Or.inr (by decide +kernel)

def cell1455 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 9, 17], ![12, 108, 180, 228, 420], 13089970/10^8, 191980231/10^8⟩
theorem cell1455_ok : cell1455.linearCheck = true ∨ cell1455.check = true :=
  Or.inr (by decide +kernel)

def cell1456 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 10, 14], ![12, 108, 180, 252, 348], 13089970/10^8, 177353390/10^8⟩
theorem cell1456_ok : cell1456.linearCheck = true ∨ cell1456.check = true :=
  Or.inl (by decide +kernel)

def cell1457 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 10, 15], ![12, 108, 180, 252, 372], 13089970/10^8, 163337653/10^8⟩
theorem cell1457_ok : cell1457.linearCheck = true ∨ cell1457.check = true :=
  Or.inl (by decide +kernel)

def cell1458 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 10, 16], ![12, 108, 180, 252, 396], 13089970/10^8, 159194487/10^8⟩
theorem cell1458_ok : cell1458.linearCheck = true ∨ cell1458.check = true :=
  Or.inl (by decide +kernel)

def cell1459 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 10, 17], ![12, 108, 180, 252, 420], 13089970/10^8, 165940889/10^8⟩
theorem cell1459_ok : cell1459.linearCheck = true ∨ cell1459.check = true :=
  Or.inl (by decide +kernel)

def cell1460 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 10, 18], ![12, 108, 180, 252, 444], 13089970/10^8, 181962051/10^8⟩
theorem cell1460_ok : cell1460.linearCheck = true ∨ cell1460.check = true :=
  Or.inr (by decide +kernel)

def cell1461 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 13], ![12, 108, 180, 276, 324], 13089970/10^8, 172780562/10^8⟩
theorem cell1461_ok : cell1461.linearCheck = true ∨ cell1461.check = true :=
  Or.inl (by decide +kernel)

def cell1462 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 14], ![12, 108, 180, 276, 348], 13089970/10^8, 151421692/10^8⟩
theorem cell1462_ok : cell1462.linearCheck = true ∨ cell1462.check = true :=
  Or.inl (by decide +kernel)

def cell1463 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 15], ![12, 108, 180, 276, 372], 13089970/10^8, 137240579/10^8⟩
theorem cell1463_ok : cell1463.linearCheck = true ∨ cell1463.check = true :=
  Or.inl (by decide +kernel)

def cell1464 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 16], ![12, 108, 180, 276, 396], 13089970/10^8, 133609258/10^8⟩
theorem cell1464_ok : cell1464.linearCheck = true ∨ cell1464.check = true :=
  Or.inl (by decide +kernel)

def cell1465 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 17], ![12, 108, 180, 276, 420], 13089970/10^8, 141580111/10^8⟩
theorem cell1465_ok : cell1465.linearCheck = true ∨ cell1465.check = true :=
  Or.inl (by decide +kernel)

def cell1466 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 18], ![12, 108, 180, 276, 444], 13089970/10^8, 158952746/10^8⟩
theorem cell1466_ok : cell1466.linearCheck = true ∨ cell1466.check = true :=
  Or.inl (by decide +kernel)

def cell1467 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 11, 19], ![12, 108, 180, 276, 468], 13089970/10^8, 182095500/10^8⟩
theorem cell1467_ok : cell1467.linearCheck = true ∨ cell1467.check = true :=
  Or.inr (by decide +kernel)

def cell1468 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 12, 12], ![12, 108, 180, 300, 300], 13089970/10^8, 171725419/10^8⟩
theorem cell1468_ok : cell1468.linearCheck = true ∨ cell1468.check = true :=
  Or.inl (by decide +kernel)

def cell1469 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 12, 13], ![12, 108, 180, 300, 324], 13089970/10^8, 146705179/10^8⟩
theorem cell1469_ok : cell1469.linearCheck = true ∨ cell1469.check = true :=
  Or.inl (by decide +kernel)

def cell1470 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 12, 18], ![12, 108, 180, 300, 444], 13089970/10^8, 141822547/10^8⟩
theorem cell1470_ok : cell1470.linearCheck = true ∨ cell1470.check = true :=
  Or.inl (by decide +kernel)

def cell1471 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 12, 19], ![12, 108, 180, 300, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell1471_ok : cell1471.linearCheck = true ∨ cell1471.check = true :=
  Or.inl (by decide +kernel)

def cell1472 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 13, 13], ![12, 108, 180, 324, 324], 13089970/10^8, 122139946/10^8⟩
theorem cell1472_ok : cell1472.linearCheck = true ∨ cell1472.check = true :=
  Or.inl (by decide +kernel)

def cell1473 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 13, 18], ![12, 108, 180, 324, 444], 13089970/10^8, 134180063/10^8⟩
theorem cell1473_ok : cell1473.linearCheck = true ∨ cell1473.check = true :=
  Or.inl (by decide +kernel)

def cell1474 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 13, 19], ![12, 108, 180, 324, 468], 13089970/10^8, 159825915/10^8⟩
theorem cell1474_ok : cell1474.linearCheck = true ∨ cell1474.check = true :=
  Or.inl (by decide +kernel)

def cell1475 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 13, 20], ![12, 108, 180, 324, 492], 13089970/10^8, 185840632/10^8⟩
theorem cell1475_ok : cell1475.linearCheck = true ∨ cell1475.check = true :=
  Or.inr (by decide +kernel)

def cell1476 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 14, 18], ![12, 108, 180, 348, 444], 13089970/10^8, 138136481/10^8⟩
theorem cell1476_ok : cell1476.linearCheck = true ∨ cell1476.check = true :=
  Or.inl (by decide +kernel)

def cell1477 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 14, 19], ![12, 108, 180, 348, 468], 13089970/10^8, 164239103/10^8⟩
theorem cell1477_ok : cell1477.linearCheck = true ∨ cell1477.check = true :=
  Or.inl (by decide +kernel)

def cell1478 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 14, 20], ![12, 108, 180, 348, 492], 13089970/10^8, 189649414/10^8⟩
theorem cell1478_ok : cell1478.linearCheck = true ∨ cell1478.check = true :=
  Or.inr (by decide +kernel)

def cell1479 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 15, 18], ![12, 108, 180, 372, 444], 13089970/10^8, 152552962/10^8⟩
theorem cell1479_ok : cell1479.linearCheck = true ∨ cell1479.check = true :=
  Or.inl (by decide +kernel)

def cell1480 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 15, 19], ![12, 108, 180, 372, 468], 13089970/10^8, 178456396/10^8⟩
theorem cell1480_ok : cell1480.linearCheck = true ∨ cell1480.check = true :=
  Or.inl (by decide +kernel)

def cell1481 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 16, 18], ![12, 108, 180, 396, 444], 13089970/10^8, 174042682/10^8⟩
theorem cell1481_ok : cell1481.linearCheck = true ∨ cell1481.check = true :=
  Or.inl (by decide +kernel)

def cell1482 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 18, 22], ![12, 108, 180, 444, 540], 13089970/10^8, 310519104/10^8⟩
theorem cell1482_ok : cell1482.linearCheck = true ∨ cell1482.check = true :=
  Or.inl (by decide +kernel)

def cell1483 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 18, 23], ![12, 108, 180, 444, 564], 13089970/10^8, 322902968/10^8⟩
theorem cell1483_ok : cell1483.linearCheck = true ∨ cell1483.check = true :=
  Or.inl (by decide +kernel)

def cell1484 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 19, 21], ![12, 108, 180, 468, 516], 13089970/10^8, 319867766/10^8⟩
theorem cell1484_ok : cell1484.linearCheck = true ∨ cell1484.check = true :=
  Or.inl (by decide +kernel)

def cell1485 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 19, 22], ![12, 108, 180, 468, 540], 13089970/10^8, 336571931/10^8⟩
theorem cell1485_ok : cell1485.linearCheck = true ∨ cell1485.check = true :=
  Or.inl (by decide +kernel)

def cell1486 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 19, 23], ![12, 108, 180, 468, 564], 13089970/10^8, 349007680/10^8⟩
theorem cell1486_ok : cell1486.linearCheck = true ∨ cell1486.check = true :=
  Or.inl (by decide +kernel)

def cell1487 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 20, 20], ![12, 108, 180, 492, 492], 13089970/10^8, 323277089/10^8⟩
theorem cell1487_ok : cell1487.linearCheck = true ∨ cell1487.check = true :=
  Or.inl (by decide +kernel)

def cell1488 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 20, 21], ![12, 108, 180, 492, 516], 13089970/10^8, 344212426/10^8⟩
theorem cell1488_ok : cell1488.linearCheck = true ∨ cell1488.check = true :=
  Or.inl (by decide +kernel)

def cell1489 : QuadraticCell :=
  ⟨24, ![0, 4, 7, 21, 21], ![12, 108, 180, 516, 516], 13089970/10^8, 365813175/10^8⟩
theorem cell1489_ok : cell1489.linearCheck = true ∨ cell1489.check = true :=
  Or.inl (by decide +kernel)

def cell1490 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 8, 15], ![12, 108, 204, 204, 372], 13089970/10^8, 192726402/10^8⟩
theorem cell1490_ok : cell1490.linearCheck = true ∨ cell1490.check = true :=
  Or.inr (by decide +kernel)

def cell1491 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 8, 16], ![12, 108, 204, 204, 396], 13089970/10^8, 188357214/10^8⟩
theorem cell1491_ok : cell1491.linearCheck = true ∨ cell1491.check = true :=
  Or.inr (by decide +kernel)

def cell1492 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 9, 14], ![12, 108, 204, 228, 348], 13089970/10^8, 185637631/10^8⟩
theorem cell1492_ok : cell1492.linearCheck = true ∨ cell1492.check = true :=
  Or.inr (by decide +kernel)

def cell1493 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 9, 15], ![12, 108, 204, 228, 372], 13089970/10^8, 170237395/10^8⟩
theorem cell1493_ok : cell1493.linearCheck = true ∨ cell1493.check = true :=
  Or.inl (by decide +kernel)

def cell1494 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 9, 16], ![12, 108, 204, 228, 396], 13089970/10^8, 164204089/10^8⟩
theorem cell1494_ok : cell1494.linearCheck = true ∨ cell1494.check = true :=
  Or.inl (by decide +kernel)

def cell1495 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 9, 17], ![12, 108, 204, 228, 420], 13089970/10^8, 168954063/10^8⟩
theorem cell1495_ok : cell1495.linearCheck = true ∨ cell1495.check = true :=
  Or.inl (by decide +kernel)

def cell1496 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 9, 18], ![12, 108, 204, 228, 444], 13089970/10^8, 183358677/10^8⟩
theorem cell1496_ok : cell1496.linearCheck = true ∨ cell1496.check = true :=
  Or.inr (by decide +kernel)

def cell1497 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 10, 13], ![12, 108, 204, 252, 324], 13089970/10^8, 184959510/10^8⟩
theorem cell1497_ok : cell1497.linearCheck = true ∨ cell1497.check = true :=
  Or.inr (by decide +kernel)

def cell1498 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 10, 14], ![12, 108, 204, 252, 348], 13089970/10^8, 162239525/10^8⟩
theorem cell1498_ok : cell1498.linearCheck = true ∨ cell1498.check = true :=
  Or.inl (by decide +kernel)

def cell1499 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 10, 15], ![12, 108, 204, 252, 372], 13089970/10^8, 145581131/10^8⟩
theorem cell1499_ok : cell1499.linearCheck = true ∨ cell1499.check = true :=
  Or.inl (by decide +kernel)

def cell1500 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 10, 18], ![12, 108, 204, 252, 444], 13089970/10^8, 157477790/10^8⟩
theorem cell1500_ok : cell1500.linearCheck = true ∨ cell1500.check = true :=
  Or.inl (by decide +kernel)

def cell1501 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 10, 19], ![12, 108, 204, 252, 468], 13089970/10^8, 179044711/10^8⟩
theorem cell1501_ok : cell1501.linearCheck = true ∨ cell1501.check = true :=
  Or.inl (by decide +kernel)

def cell1502 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 12], ![12, 108, 204, 276, 300], 13089970/10^8, 186051868/10^8⟩
theorem cell1502_ok : cell1502.linearCheck = true ∨ cell1502.check = true :=
  Or.inr (by decide +kernel)

def cell1503 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 13], ![12, 108, 204, 276, 324], 13089970/10^8, 160263297/10^8⟩
theorem cell1503_ok : cell1503.linearCheck = true ∨ cell1503.check = true :=
  Or.inl (by decide +kernel)

def cell1504 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 14], ![12, 108, 204, 276, 348], 13089970/10^8, 136966167/10^8⟩
theorem cell1504_ok : cell1504.linearCheck = true ∨ cell1504.check = true :=
  Or.inl (by decide +kernel)

def cell1505 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 15], ![12, 108, 204, 276, 372], 13089970/10^8, 119638692/10^8⟩
theorem cell1505_ok : cell1505.linearCheck = true ∨ cell1505.check = true :=
  Or.inl (by decide +kernel)

def cell1506 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 18], ![12, 108, 204, 276, 444], 13089970/10^8, 133861141/10^8⟩
theorem cell1506_ok : cell1506.linearCheck = true ∨ cell1506.check = true :=
  Or.inl (by decide +kernel)

def cell1507 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 19], ![12, 108, 204, 276, 468], 13089970/10^8, 156509027/10^8⟩
theorem cell1507_ok : cell1507.linearCheck = true ∨ cell1507.check = true :=
  Or.inl (by decide +kernel)

def cell1508 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 11, 20], ![12, 108, 204, 276, 492], 13089970/10^8, 182095500/10^8⟩
theorem cell1508_ok : cell1508.linearCheck = true ∨ cell1508.check = true :=
  Or.inr (by decide +kernel)

def cell1509 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 12, 12], ![12, 108, 204, 300, 300], 13089970/10^8, 160154747/10^8⟩
theorem cell1509_ok : cell1509.linearCheck = true ∨ cell1509.check = true :=
  Or.inl (by decide +kernel)

def cell1510 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 12, 13], ![12, 108, 204, 300, 324], 13089970/10^8, 134294806/10^8⟩
theorem cell1510_ok : cell1510.linearCheck = true ∨ cell1510.check = true :=
  Or.inl (by decide +kernel)

def cell1511 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 12, 20], ![12, 108, 204, 300, 492], 13089970/10^8, 166293923/10^8⟩
theorem cell1511_ok : cell1511.linearCheck = true ∨ cell1511.check = true :=
  Or.inl (by decide +kernel)

def cell1512 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 12, 21], ![12, 108, 204, 300, 516], 13089970/10^8, 191965126/10^8⟩
theorem cell1512_ok : cell1512.linearCheck = true ∨ cell1512.check = true :=
  Or.inr (by decide +kernel)

def cell1513 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 13, 13], ![12, 108, 204, 324, 324], 13089970/10^8, 108552354/10^8⟩
theorem cell1513_ok : cell1513.linearCheck = true ∨ cell1513.check = true :=
  Or.inl (by decide +kernel)

def cell1514 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 13, 20], ![12, 108, 204, 324, 492], 13089970/10^8, 159825915/10^8⟩
theorem cell1514_ok : cell1514.linearCheck = true ∨ cell1514.check = true :=
  Or.inl (by decide +kernel)

def cell1515 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 13, 21], ![12, 108, 204, 324, 516], 13089970/10^8, 184552920/10^8⟩
theorem cell1515_ok : cell1515.linearCheck = true ∨ cell1515.check = true :=
  Or.inr (by decide +kernel)

def cell1516 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 16, 18], ![12, 108, 204, 396, 444], 13089970/10^8, 151471728/10^8⟩
theorem cell1516_ok : cell1516.linearCheck = true ∨ cell1516.check = true :=
  Or.inl (by decide +kernel)

def cell1517 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 16, 19], ![12, 108, 204, 396, 468], 13089970/10^8, 176536687/10^8⟩
theorem cell1517_ok : cell1517.linearCheck = true ∨ cell1517.check = true :=
  Or.inl (by decide +kernel)

def cell1518 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 17, 18], ![12, 108, 204, 420, 444], 13089970/10^8, 177053112/10^8⟩
theorem cell1518_ok : cell1518.linearCheck = true ∨ cell1518.check = true :=
  Or.inl (by decide +kernel)

def cell1519 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 19, 22], ![12, 108, 204, 468, 540], 13089970/10^8, 311923806/10^8⟩
theorem cell1519_ok : cell1519.linearCheck = true ∨ cell1519.check = true :=
  Or.inl (by decide +kernel)

def cell1520 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 19, 23], ![12, 108, 204, 468, 564], 13089970/10^8, 323818458/10^8⟩
theorem cell1520_ok : cell1520.linearCheck = true ∨ cell1520.check = true :=
  Or.inl (by decide +kernel)

def cell1521 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 20, 21], ![12, 108, 204, 492, 516], 13089970/10^8, 319867766/10^8⟩
theorem cell1521_ok : cell1521.linearCheck = true ∨ cell1521.check = true :=
  Or.inl (by decide +kernel)

def cell1522 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 20, 22], ![12, 108, 204, 492, 540], 13089970/10^8, 336571931/10^8⟩
theorem cell1522_ok : cell1522.linearCheck = true ∨ cell1522.check = true :=
  Or.inl (by decide +kernel)

def cell1523 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 21, 21], ![12, 108, 204, 516, 516], 13089970/10^8, 341080558/10^8⟩
theorem cell1523_ok : cell1523.linearCheck = true ∨ cell1523.check = true :=
  Or.inl (by decide +kernel)

def cell1524 : QuadraticCell :=
  ⟨24, ![0, 4, 8, 21, 22], ![12, 108, 204, 516, 540], 13089970/10^8, 358633168/10^8⟩
theorem cell1524_ok : cell1524.linearCheck = true ∨ cell1524.check = true :=
  Or.inl (by decide +kernel)

def cell1525 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 9, 14], ![12, 108, 228, 228, 348], 13089970/10^8, 166317773/10^8⟩
theorem cell1525_ok : cell1525.linearCheck = true ∨ cell1525.check = true :=
  Or.inl (by decide +kernel)

def cell1526 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 9, 15], ![12, 108, 228, 228, 372], 13089970/10^8, 148933012/10^8⟩
theorem cell1526_ok : cell1526.linearCheck = true ∨ cell1526.check = true :=
  Or.inl (by decide +kernel)

def cell1527 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 9, 16], ![12, 108, 228, 228, 396], 13089970/10^8, 140749751/10^8⟩
theorem cell1527_ok : cell1527.linearCheck = true ∨ cell1527.check = true :=
  Or.inl (by decide +kernel)

def cell1528 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 9, 17], ![12, 108, 228, 228, 420], 13089970/10^8, 143914911/10^8⟩
theorem cell1528_ok : cell1528.linearCheck = true ∨ cell1528.check = true :=
  Or.inl (by decide +kernel)

def cell1529 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 9, 18], ![12, 108, 228, 228, 444], 13089970/10^8, 157552110/10^8⟩
theorem cell1529_ok : cell1529.linearCheck = true ∨ cell1529.check = true :=
  Or.inl (by decide +kernel)

def cell1530 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 9, 19], ![12, 108, 228, 228, 468], 13089970/10^8, 178504399/10^8⟩
theorem cell1530_ok : cell1530.linearCheck = true ∨ cell1530.check = true :=
  Or.inl (by decide +kernel)

def cell1531 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 10, 13], ![12, 108, 228, 252, 324], 13089970/10^8, 168446000/10^8⟩
theorem cell1531_ok : cell1531.linearCheck = true ∨ cell1531.check = true :=
  Or.inl (by decide +kernel)

def cell1532 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 10, 14], ![12, 108, 228, 252, 348], 13089970/10^8, 144355326/10^8⟩
theorem cell1532_ok : cell1532.linearCheck = true ∨ cell1532.check = true :=
  Or.inl (by decide +kernel)

def cell1533 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 10, 15], ![12, 108, 228, 252, 372], 13089970/10^8, 125342181/10^8⟩
theorem cell1533_ok : cell1533.linearCheck = true ∨ cell1533.check = true :=
  Or.inl (by decide +kernel)

def cell1534 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 10, 18], ![12, 108, 228, 252, 444], 13089970/10^8, 131598033/10^8⟩
theorem cell1534_ok : cell1534.linearCheck = true ∨ cell1534.check = true :=
  Or.inl (by decide +kernel)

def cell1535 : QuadraticCell :=
  ⟨24, ![0, 4, 9, 10, 19], ![12, 108, 228, 252, 468], 13089970/10^8, 152955655/10^8⟩
theorem cell1535_ok : cell1535.linearCheck = true ∨ cell1535.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell1152, cell1153, cell1154, cell1155, cell1156, cell1157, cell1158, cell1159, cell1160, cell1161, cell1162, cell1163]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1152_ok
  · exact cell1153_ok
  · exact cell1154_ok
  · exact cell1155_ok
  · exact cell1156_ok
  · exact cell1157_ok
  · exact cell1158_ok
  · exact cell1159_ok
  · exact cell1160_ok
  · exact cell1161_ok
  · exact cell1162_ok
  · exact cell1163_ok

def part1 : List QuadraticCell := [cell1164, cell1165, cell1166, cell1167, cell1168, cell1169, cell1170, cell1171, cell1172, cell1173, cell1174, cell1175]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1164_ok
  · exact cell1165_ok
  · exact cell1166_ok
  · exact cell1167_ok
  · exact cell1168_ok
  · exact cell1169_ok
  · exact cell1170_ok
  · exact cell1171_ok
  · exact cell1172_ok
  · exact cell1173_ok
  · exact cell1174_ok
  · exact cell1175_ok

def part2 : List QuadraticCell := [cell1176, cell1177, cell1178, cell1179, cell1180, cell1181, cell1182, cell1183, cell1184, cell1185, cell1186, cell1187]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1176_ok
  · exact cell1177_ok
  · exact cell1178_ok
  · exact cell1179_ok
  · exact cell1180_ok
  · exact cell1181_ok
  · exact cell1182_ok
  · exact cell1183_ok
  · exact cell1184_ok
  · exact cell1185_ok
  · exact cell1186_ok
  · exact cell1187_ok

def part3 : List QuadraticCell := [cell1188, cell1189, cell1190, cell1191, cell1192, cell1193, cell1194, cell1195, cell1196, cell1197, cell1198, cell1199]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1188_ok
  · exact cell1189_ok
  · exact cell1190_ok
  · exact cell1191_ok
  · exact cell1192_ok
  · exact cell1193_ok
  · exact cell1194_ok
  · exact cell1195_ok
  · exact cell1196_ok
  · exact cell1197_ok
  · exact cell1198_ok
  · exact cell1199_ok

def part4 : List QuadraticCell := [cell1200, cell1201, cell1202, cell1203, cell1204, cell1205, cell1206, cell1207, cell1208, cell1209, cell1210, cell1211]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1200_ok
  · exact cell1201_ok
  · exact cell1202_ok
  · exact cell1203_ok
  · exact cell1204_ok
  · exact cell1205_ok
  · exact cell1206_ok
  · exact cell1207_ok
  · exact cell1208_ok
  · exact cell1209_ok
  · exact cell1210_ok
  · exact cell1211_ok

def part5 : List QuadraticCell := [cell1212, cell1213, cell1214, cell1215, cell1216, cell1217, cell1218, cell1219, cell1220, cell1221, cell1222, cell1223]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1212_ok
  · exact cell1213_ok
  · exact cell1214_ok
  · exact cell1215_ok
  · exact cell1216_ok
  · exact cell1217_ok
  · exact cell1218_ok
  · exact cell1219_ok
  · exact cell1220_ok
  · exact cell1221_ok
  · exact cell1222_ok
  · exact cell1223_ok

def part6 : List QuadraticCell := [cell1224, cell1225, cell1226, cell1227, cell1228, cell1229, cell1230, cell1231, cell1232, cell1233, cell1234, cell1235]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1224_ok
  · exact cell1225_ok
  · exact cell1226_ok
  · exact cell1227_ok
  · exact cell1228_ok
  · exact cell1229_ok
  · exact cell1230_ok
  · exact cell1231_ok
  · exact cell1232_ok
  · exact cell1233_ok
  · exact cell1234_ok
  · exact cell1235_ok

def part7 : List QuadraticCell := [cell1236, cell1237, cell1238, cell1239, cell1240, cell1241, cell1242, cell1243, cell1244, cell1245, cell1246, cell1247]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1236_ok
  · exact cell1237_ok
  · exact cell1238_ok
  · exact cell1239_ok
  · exact cell1240_ok
  · exact cell1241_ok
  · exact cell1242_ok
  · exact cell1243_ok
  · exact cell1244_ok
  · exact cell1245_ok
  · exact cell1246_ok
  · exact cell1247_ok

def part8 : List QuadraticCell := [cell1248, cell1249, cell1250, cell1251, cell1252, cell1253, cell1254, cell1255, cell1256, cell1257, cell1258, cell1259]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1248_ok
  · exact cell1249_ok
  · exact cell1250_ok
  · exact cell1251_ok
  · exact cell1252_ok
  · exact cell1253_ok
  · exact cell1254_ok
  · exact cell1255_ok
  · exact cell1256_ok
  · exact cell1257_ok
  · exact cell1258_ok
  · exact cell1259_ok

def part9 : List QuadraticCell := [cell1260, cell1261, cell1262, cell1263, cell1264, cell1265, cell1266, cell1267, cell1268, cell1269, cell1270, cell1271]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1260_ok
  · exact cell1261_ok
  · exact cell1262_ok
  · exact cell1263_ok
  · exact cell1264_ok
  · exact cell1265_ok
  · exact cell1266_ok
  · exact cell1267_ok
  · exact cell1268_ok
  · exact cell1269_ok
  · exact cell1270_ok
  · exact cell1271_ok

def part10 : List QuadraticCell := [cell1272, cell1273, cell1274, cell1275, cell1276, cell1277, cell1278, cell1279, cell1280, cell1281, cell1282, cell1283]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1272_ok
  · exact cell1273_ok
  · exact cell1274_ok
  · exact cell1275_ok
  · exact cell1276_ok
  · exact cell1277_ok
  · exact cell1278_ok
  · exact cell1279_ok
  · exact cell1280_ok
  · exact cell1281_ok
  · exact cell1282_ok
  · exact cell1283_ok

def part11 : List QuadraticCell := [cell1284, cell1285, cell1286, cell1287, cell1288, cell1289, cell1290, cell1291, cell1292, cell1293, cell1294, cell1295]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1284_ok
  · exact cell1285_ok
  · exact cell1286_ok
  · exact cell1287_ok
  · exact cell1288_ok
  · exact cell1289_ok
  · exact cell1290_ok
  · exact cell1291_ok
  · exact cell1292_ok
  · exact cell1293_ok
  · exact cell1294_ok
  · exact cell1295_ok

def part12 : List QuadraticCell := [cell1296, cell1297, cell1298, cell1299, cell1300, cell1301, cell1302, cell1303, cell1304, cell1305, cell1306, cell1307]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1296_ok
  · exact cell1297_ok
  · exact cell1298_ok
  · exact cell1299_ok
  · exact cell1300_ok
  · exact cell1301_ok
  · exact cell1302_ok
  · exact cell1303_ok
  · exact cell1304_ok
  · exact cell1305_ok
  · exact cell1306_ok
  · exact cell1307_ok

def part13 : List QuadraticCell := [cell1308, cell1309, cell1310, cell1311, cell1312, cell1313, cell1314, cell1315, cell1316, cell1317, cell1318, cell1319]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1308_ok
  · exact cell1309_ok
  · exact cell1310_ok
  · exact cell1311_ok
  · exact cell1312_ok
  · exact cell1313_ok
  · exact cell1314_ok
  · exact cell1315_ok
  · exact cell1316_ok
  · exact cell1317_ok
  · exact cell1318_ok
  · exact cell1319_ok

def part14 : List QuadraticCell := [cell1320, cell1321, cell1322, cell1323, cell1324, cell1325, cell1326, cell1327, cell1328, cell1329, cell1330, cell1331]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1320_ok
  · exact cell1321_ok
  · exact cell1322_ok
  · exact cell1323_ok
  · exact cell1324_ok
  · exact cell1325_ok
  · exact cell1326_ok
  · exact cell1327_ok
  · exact cell1328_ok
  · exact cell1329_ok
  · exact cell1330_ok
  · exact cell1331_ok

def part15 : List QuadraticCell := [cell1332, cell1333, cell1334, cell1335, cell1336, cell1337, cell1338, cell1339, cell1340, cell1341, cell1342, cell1343]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1332_ok
  · exact cell1333_ok
  · exact cell1334_ok
  · exact cell1335_ok
  · exact cell1336_ok
  · exact cell1337_ok
  · exact cell1338_ok
  · exact cell1339_ok
  · exact cell1340_ok
  · exact cell1341_ok
  · exact cell1342_ok
  · exact cell1343_ok

def part16 : List QuadraticCell := [cell1344, cell1345, cell1346, cell1347, cell1348, cell1349, cell1350, cell1351, cell1352, cell1353, cell1354, cell1355]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1344_ok
  · exact cell1345_ok
  · exact cell1346_ok
  · exact cell1347_ok
  · exact cell1348_ok
  · exact cell1349_ok
  · exact cell1350_ok
  · exact cell1351_ok
  · exact cell1352_ok
  · exact cell1353_ok
  · exact cell1354_ok
  · exact cell1355_ok

def part17 : List QuadraticCell := [cell1356, cell1357, cell1358, cell1359, cell1360, cell1361, cell1362, cell1363, cell1364, cell1365, cell1366, cell1367]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1356_ok
  · exact cell1357_ok
  · exact cell1358_ok
  · exact cell1359_ok
  · exact cell1360_ok
  · exact cell1361_ok
  · exact cell1362_ok
  · exact cell1363_ok
  · exact cell1364_ok
  · exact cell1365_ok
  · exact cell1366_ok
  · exact cell1367_ok

def part18 : List QuadraticCell := [cell1368, cell1369, cell1370, cell1371, cell1372, cell1373, cell1374, cell1375, cell1376, cell1377, cell1378, cell1379]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1368_ok
  · exact cell1369_ok
  · exact cell1370_ok
  · exact cell1371_ok
  · exact cell1372_ok
  · exact cell1373_ok
  · exact cell1374_ok
  · exact cell1375_ok
  · exact cell1376_ok
  · exact cell1377_ok
  · exact cell1378_ok
  · exact cell1379_ok

def part19 : List QuadraticCell := [cell1380, cell1381, cell1382, cell1383, cell1384, cell1385, cell1386, cell1387, cell1388, cell1389, cell1390, cell1391]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1380_ok
  · exact cell1381_ok
  · exact cell1382_ok
  · exact cell1383_ok
  · exact cell1384_ok
  · exact cell1385_ok
  · exact cell1386_ok
  · exact cell1387_ok
  · exact cell1388_ok
  · exact cell1389_ok
  · exact cell1390_ok
  · exact cell1391_ok

def part20 : List QuadraticCell := [cell1392, cell1393, cell1394, cell1395, cell1396, cell1397, cell1398, cell1399, cell1400, cell1401, cell1402, cell1403]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1392_ok
  · exact cell1393_ok
  · exact cell1394_ok
  · exact cell1395_ok
  · exact cell1396_ok
  · exact cell1397_ok
  · exact cell1398_ok
  · exact cell1399_ok
  · exact cell1400_ok
  · exact cell1401_ok
  · exact cell1402_ok
  · exact cell1403_ok

def part21 : List QuadraticCell := [cell1404, cell1405, cell1406, cell1407, cell1408, cell1409, cell1410, cell1411, cell1412, cell1413, cell1414, cell1415]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1404_ok
  · exact cell1405_ok
  · exact cell1406_ok
  · exact cell1407_ok
  · exact cell1408_ok
  · exact cell1409_ok
  · exact cell1410_ok
  · exact cell1411_ok
  · exact cell1412_ok
  · exact cell1413_ok
  · exact cell1414_ok
  · exact cell1415_ok

def part22 : List QuadraticCell := [cell1416, cell1417, cell1418, cell1419, cell1420, cell1421, cell1422, cell1423, cell1424, cell1425, cell1426, cell1427]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1416_ok
  · exact cell1417_ok
  · exact cell1418_ok
  · exact cell1419_ok
  · exact cell1420_ok
  · exact cell1421_ok
  · exact cell1422_ok
  · exact cell1423_ok
  · exact cell1424_ok
  · exact cell1425_ok
  · exact cell1426_ok
  · exact cell1427_ok

def part23 : List QuadraticCell := [cell1428, cell1429, cell1430, cell1431, cell1432, cell1433, cell1434, cell1435, cell1436, cell1437, cell1438, cell1439]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1428_ok
  · exact cell1429_ok
  · exact cell1430_ok
  · exact cell1431_ok
  · exact cell1432_ok
  · exact cell1433_ok
  · exact cell1434_ok
  · exact cell1435_ok
  · exact cell1436_ok
  · exact cell1437_ok
  · exact cell1438_ok
  · exact cell1439_ok

def part24 : List QuadraticCell := [cell1440, cell1441, cell1442, cell1443, cell1444, cell1445, cell1446, cell1447, cell1448, cell1449, cell1450, cell1451]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1440_ok
  · exact cell1441_ok
  · exact cell1442_ok
  · exact cell1443_ok
  · exact cell1444_ok
  · exact cell1445_ok
  · exact cell1446_ok
  · exact cell1447_ok
  · exact cell1448_ok
  · exact cell1449_ok
  · exact cell1450_ok
  · exact cell1451_ok

def part25 : List QuadraticCell := [cell1452, cell1453, cell1454, cell1455, cell1456, cell1457, cell1458, cell1459, cell1460, cell1461, cell1462, cell1463]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1452_ok
  · exact cell1453_ok
  · exact cell1454_ok
  · exact cell1455_ok
  · exact cell1456_ok
  · exact cell1457_ok
  · exact cell1458_ok
  · exact cell1459_ok
  · exact cell1460_ok
  · exact cell1461_ok
  · exact cell1462_ok
  · exact cell1463_ok

def part26 : List QuadraticCell := [cell1464, cell1465, cell1466, cell1467, cell1468, cell1469, cell1470, cell1471, cell1472, cell1473, cell1474, cell1475]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1464_ok
  · exact cell1465_ok
  · exact cell1466_ok
  · exact cell1467_ok
  · exact cell1468_ok
  · exact cell1469_ok
  · exact cell1470_ok
  · exact cell1471_ok
  · exact cell1472_ok
  · exact cell1473_ok
  · exact cell1474_ok
  · exact cell1475_ok

def part27 : List QuadraticCell := [cell1476, cell1477, cell1478, cell1479, cell1480, cell1481, cell1482, cell1483, cell1484, cell1485, cell1486, cell1487]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1476_ok
  · exact cell1477_ok
  · exact cell1478_ok
  · exact cell1479_ok
  · exact cell1480_ok
  · exact cell1481_ok
  · exact cell1482_ok
  · exact cell1483_ok
  · exact cell1484_ok
  · exact cell1485_ok
  · exact cell1486_ok
  · exact cell1487_ok

def part28 : List QuadraticCell := [cell1488, cell1489, cell1490, cell1491, cell1492, cell1493, cell1494, cell1495, cell1496, cell1497, cell1498, cell1499]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1488_ok
  · exact cell1489_ok
  · exact cell1490_ok
  · exact cell1491_ok
  · exact cell1492_ok
  · exact cell1493_ok
  · exact cell1494_ok
  · exact cell1495_ok
  · exact cell1496_ok
  · exact cell1497_ok
  · exact cell1498_ok
  · exact cell1499_ok

def part29 : List QuadraticCell := [cell1500, cell1501, cell1502, cell1503, cell1504, cell1505, cell1506, cell1507, cell1508, cell1509, cell1510, cell1511]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1500_ok
  · exact cell1501_ok
  · exact cell1502_ok
  · exact cell1503_ok
  · exact cell1504_ok
  · exact cell1505_ok
  · exact cell1506_ok
  · exact cell1507_ok
  · exact cell1508_ok
  · exact cell1509_ok
  · exact cell1510_ok
  · exact cell1511_ok

def part30 : List QuadraticCell := [cell1512, cell1513, cell1514, cell1515, cell1516, cell1517, cell1518, cell1519, cell1520, cell1521, cell1522, cell1523]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1512_ok
  · exact cell1513_ok
  · exact cell1514_ok
  · exact cell1515_ok
  · exact cell1516_ok
  · exact cell1517_ok
  · exact cell1518_ok
  · exact cell1519_ok
  · exact cell1520_ok
  · exact cell1521_ok
  · exact cell1522_ok
  · exact cell1523_ok

def part31 : List QuadraticCell := [cell1524, cell1525, cell1526, cell1527, cell1528, cell1529, cell1530, cell1531, cell1532, cell1533, cell1534, cell1535]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1524_ok
  · exact cell1525_ok
  · exact cell1526_ok
  · exact cell1527_ok
  · exact cell1528_ok
  · exact cell1529_ok
  · exact cell1530_ok
  · exact cell1531_ok
  · exact cell1532_ok
  · exact cell1533_ok
  · exact cell1534_ok
  · exact cell1535_ok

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
end Profiles24_1152_1536
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_1152_1536.all_physical
