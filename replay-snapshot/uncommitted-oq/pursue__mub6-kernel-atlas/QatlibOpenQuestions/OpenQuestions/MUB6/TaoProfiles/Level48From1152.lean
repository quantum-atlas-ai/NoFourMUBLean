module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_1152_1536

def cell1152 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 18, 26], ![6, 114, 198, 222, 318], 6544985/10^8, 218267604/10^8⟩
theorem cell1152_ok : cell1152.linearCheck = true ∨ cell1152.check = true :=
  Or.inr (by decide +kernel)

def cell1153 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 18, 27], ![6, 114, 198, 222, 330], 6544985/10^8, 206406699/10^8⟩
theorem cell1153_ok : cell1153.linearCheck = true ∨ cell1153.check = true :=
  Or.inl (by decide +kernel)

def cell1154 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 18, 38], ![6, 114, 198, 222, 462], 6544985/10^8, 204928751/10^8⟩
theorem cell1154_ok : cell1154.linearCheck = true ∨ cell1154.check = true :=
  Or.inl (by decide +kernel)

def cell1155 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 18, 39], ![6, 114, 198, 222, 474], 6544985/10^8, 216673794/10^8⟩
theorem cell1155_ok : cell1155.linearCheck = true ∨ cell1155.check = true :=
  Or.inr (by decide +kernel)

def cell1156 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 19, 26], ![6, 114, 198, 234, 318], 6544985/10^8, 207798543/10^8⟩
theorem cell1156_ok : cell1156.linearCheck = true ∨ cell1156.check = true :=
  Or.inl (by decide +kernel)

def cell1157 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 19, 27], ![6, 114, 198, 234, 330], 6544985/10^8, 195740429/10^8⟩
theorem cell1157_ok : cell1157.linearCheck = true ∨ cell1157.check = true :=
  Or.inl (by decide +kernel)

def cell1158 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 19, 38], ![6, 114, 198, 234, 462], 6544985/10^8, 191868427/10^8⟩
theorem cell1158_ok : cell1158.linearCheck = true ∨ cell1158.check = true :=
  Or.inl (by decide +kernel)

def cell1159 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 19, 39], ![6, 114, 198, 234, 474], 6544985/10^8, 203639079/10^8⟩
theorem cell1159_ok : cell1159.linearCheck = true ∨ cell1159.check = true :=
  Or.inl (by decide +kernel)

def cell1160 : QuadraticCell :=
  ⟨48, ![0, 9, 16, 19, 40], ![6, 114, 198, 234, 486], 6544985/10^8, 216147076/10^8⟩
theorem cell1160_ok : cell1160.linearCheck = true ∨ cell1160.check = true :=
  Or.inr (by decide +kernel)

def cell1161 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 27], ![6, 114, 210, 210, 330], 6544985/10^8, 207631712/10^8⟩
theorem cell1161_ok : cell1161.linearCheck = true ∨ cell1161.check = true :=
  Or.inl (by decide +kernel)

def cell1162 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 28], ![6, 114, 210, 210, 342], 6544985/10^8, 196772528/10^8⟩
theorem cell1162_ok : cell1162.linearCheck = true ∨ cell1162.check = true :=
  Or.inl (by decide +kernel)

def cell1163 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 29], ![6, 114, 210, 210, 354], 6544985/10^8, 187325855/10^8⟩
theorem cell1163_ok : cell1163.linearCheck = true ∨ cell1163.check = true :=
  Or.inl (by decide +kernel)

def cell1164 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 34], ![6, 114, 210, 210, 414], 6544985/10^8, 173371870/10^8⟩
theorem cell1164_ok : cell1164.linearCheck = true ∨ cell1164.check = true :=
  Or.inl (by decide +kernel)

def cell1165 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 35], ![6, 114, 210, 210, 426], 6544985/10^8, 178308645/10^8⟩
theorem cell1165_ok : cell1165.linearCheck = true ∨ cell1165.check = true :=
  Or.inl (by decide +kernel)

def cell1166 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 36], ![6, 114, 210, 210, 438], 6544985/10^8, 185503869/10^8⟩
theorem cell1166_ok : cell1166.linearCheck = true ∨ cell1166.check = true :=
  Or.inl (by decide +kernel)

def cell1167 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 37], ![6, 114, 210, 210, 450], 6544985/10^8, 194592273/10^8⟩
theorem cell1167_ok : cell1167.linearCheck = true ∨ cell1167.check = true :=
  Or.inl (by decide +kernel)

def cell1168 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 38], ![6, 114, 210, 210, 462], 6544985/10^8, 205178627/10^8⟩
theorem cell1168_ok : cell1168.linearCheck = true ∨ cell1168.check = true :=
  Or.inl (by decide +kernel)

def cell1169 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 17, 39], ![6, 114, 210, 210, 474], 6544985/10^8, 216876971/10^8⟩
theorem cell1169_ok : cell1169.linearCheck = true ∨ cell1169.check = true :=
  Or.inr (by decide +kernel)

def cell1170 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 18, 26], ![6, 114, 210, 222, 318], 6544985/10^8, 210243780/10^8⟩
theorem cell1170_ok : cell1170.linearCheck = true ∨ cell1170.check = true :=
  Or.inl (by decide +kernel)

def cell1171 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 18, 27], ![6, 114, 210, 222, 330], 6544985/10^8, 198126209/10^8⟩
theorem cell1171_ok : cell1171.linearCheck = true ∨ cell1171.check = true :=
  Or.inl (by decide +kernel)

def cell1172 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 18, 38], ![6, 114, 210, 222, 462], 6544985/10^8, 192148720/10^8⟩
theorem cell1172_ok : cell1172.linearCheck = true ∨ cell1172.check = true :=
  Or.inl (by decide +kernel)

def cell1173 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 18, 39], ![6, 114, 210, 222, 474], 6544985/10^8, 203819346/10^8⟩
theorem cell1173_ok : cell1173.linearCheck = true ∨ cell1173.check = true :=
  Or.inl (by decide +kernel)

def cell1174 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 18, 40], ![6, 114, 210, 222, 486], 6544985/10^8, 216263470/10^8⟩
theorem cell1174_ok : cell1174.linearCheck = true ∨ cell1174.check = true :=
  Or.inr (by decide +kernel)

def cell1175 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 19, 26], ![6, 114, 210, 234, 318], 6544985/10^8, 200181117/10^8⟩
theorem cell1175_ok : cell1175.linearCheck = true ∨ cell1175.check = true :=
  Or.inl (by decide +kernel)

def cell1176 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 19, 27], ![6, 114, 210, 234, 330], 6544985/10^8, 187869981/10^8⟩
theorem cell1176_ok : cell1176.linearCheck = true ∨ cell1176.check = true :=
  Or.inl (by decide +kernel)

def cell1177 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 19, 38], ![6, 114, 210, 234, 462], 6544985/10^8, 179079245/10^8⟩
theorem cell1177_ok : cell1177.linearCheck = true ∨ cell1177.check = true :=
  Or.inl (by decide +kernel)

def cell1178 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 19, 39], ![6, 114, 210, 234, 474], 6544985/10^8, 190772672/10^8⟩
theorem cell1178_ok : cell1178.linearCheck = true ∨ cell1178.check = true :=
  Or.inl (by decide +kernel)

def cell1179 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 19, 40], ![6, 114, 210, 234, 486], 6544985/10^8, 203237837/10^8⟩
theorem cell1179_ok : cell1179.linearCheck = true ∨ cell1179.check = true :=
  Or.inl (by decide +kernel)

def cell1180 : QuadraticCell :=
  ⟨48, ![0, 9, 17, 19, 41], ![6, 114, 210, 234, 498], 6544985/10^8, 216147076/10^8⟩
theorem cell1180_ok : cell1180.linearCheck = true ∨ cell1180.check = true :=
  Or.inr (by decide +kernel)

def cell1181 : QuadraticCell :=
  ⟨48, ![0, 9, 18, 18, 26], ![6, 114, 222, 222, 318], 6544985/10^8, 201387097/10^8⟩
theorem cell1181_ok : cell1181.linearCheck = true ∨ cell1181.check = true :=
  Or.inl (by decide +kernel)

def cell1182 : QuadraticCell :=
  ⟨48, ![0, 9, 18, 18, 27], ![6, 114, 222, 222, 330], 6544985/10^8, 189048319/10^8⟩
theorem cell1182_ok : cell1182.linearCheck = true ∨ cell1182.check = true :=
  Or.inl (by decide +kernel)

def cell1183 : QuadraticCell :=
  ⟨48, ![0, 9, 18, 19, 26], ![6, 114, 222, 234, 318], 6544985/10^8, 191744813/10^8⟩
theorem cell1183_ok : cell1183.linearCheck = true ∨ cell1183.check = true :=
  Or.inl (by decide +kernel)

def cell1184 : QuadraticCell :=
  ⟨48, ![0, 9, 18, 19, 27], ![6, 114, 222, 234, 330], 6544985/10^8, 179219642/10^8⟩
theorem cell1184_ok : cell1184.linearCheck = true ∨ cell1184.check = true :=
  Or.inl (by decide +kernel)

def cell1185 : QuadraticCell :=
  ⟨48, ![0, 9, 19, 19, 26], ![6, 114, 234, 234, 318], 6544985/10^8, 182531064/10^8⟩
theorem cell1185_ok : cell1185.linearCheck = true ∨ cell1185.check = true :=
  Or.inl (by decide +kernel)

def cell1186 : QuadraticCell :=
  ⟨48, ![0, 9, 19, 19, 27], ![6, 114, 234, 234, 330], 6544985/10^8, 169830206/10^8⟩
theorem cell1186_ok : cell1186.linearCheck = true ∨ cell1186.check = true :=
  Or.inl (by decide +kernel)

def cell1187 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 38], ![6, 114, 342, 366, 462], 6544985/10^8, 169260237/10^8⟩
theorem cell1187_ok : cell1187.linearCheck = true ∨ cell1187.check = true :=
  Or.inl (by decide +kernel)

def cell1188 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 39], ![6, 114, 342, 366, 474], 6544985/10^8, 174229856/10^8⟩
theorem cell1188_ok : cell1188.linearCheck = true ∨ cell1188.check = true :=
  Or.inl (by decide +kernel)

def cell1189 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 40], ![6, 114, 342, 366, 486], 6544985/10^8, 178457559/10^8⟩
theorem cell1189_ok : cell1189.linearCheck = true ∨ cell1189.check = true :=
  Or.inl (by decide +kernel)

def cell1190 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 41], ![6, 114, 342, 366, 498], 6544985/10^8, 181924953/10^8⟩
theorem cell1190_ok : cell1190.linearCheck = true ∨ cell1190.check = true :=
  Or.inl (by decide +kernel)

def cell1191 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 42], ![6, 114, 342, 366, 510], 6544985/10^8, 184616970/10^8⟩
theorem cell1191_ok : cell1191.linearCheck = true ∨ cell1191.check = true :=
  Or.inl (by decide +kernel)

def cell1192 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 43], ![6, 114, 342, 366, 522], 6544985/10^8, 186521926/10^8⟩
theorem cell1192_ok : cell1192.linearCheck = true ∨ cell1192.check = true :=
  Or.inl (by decide +kernel)

def cell1193 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 44], ![6, 114, 342, 366, 534], 6544985/10^8, 187631558/10^8⟩
theorem cell1193_ok : cell1193.linearCheck = true ∨ cell1193.check = true :=
  Or.inl (by decide +kernel)

def cell1194 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 30, 45], ![6, 114, 342, 366, 546], 6544985/10^8, 187941053/10^8⟩
theorem cell1194_ok : cell1194.linearCheck = true ∨ cell1194.check = true :=
  Or.inl (by decide +kernel)

def cell1195 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 38], ![6, 114, 342, 378, 462], 6544985/10^8, 182167021/10^8⟩
theorem cell1195_ok : cell1195.linearCheck = true ∨ cell1195.check = true :=
  Or.inl (by decide +kernel)

def cell1196 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 39], ![6, 114, 342, 378, 474], 6544985/10^8, 187251011/10^8⟩
theorem cell1196_ok : cell1196.linearCheck = true ∨ cell1196.check = true :=
  Or.inl (by decide +kernel)

def cell1197 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 40], ![6, 114, 342, 378, 486], 6544985/10^8, 191533169/10^8⟩
theorem cell1197_ok : cell1197.linearCheck = true ∨ cell1197.check = true :=
  Or.inl (by decide +kernel)

def cell1198 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 41], ![6, 114, 342, 378, 498], 6544985/10^8, 194995160/10^8⟩
theorem cell1198_ok : cell1198.linearCheck = true ∨ cell1198.check = true :=
  Or.inl (by decide +kernel)

def cell1199 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 42], ![6, 114, 342, 378, 510], 6544985/10^8, 197622156/10^8⟩
theorem cell1199_ok : cell1199.linearCheck = true ∨ cell1199.check = true :=
  Or.inl (by decide +kernel)

def cell1200 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 43], ![6, 114, 342, 378, 522], 6544985/10^8, 199402908/10^8⟩
theorem cell1200_ok : cell1200.linearCheck = true ∨ cell1200.check = true :=
  Or.inl (by decide +kernel)

def cell1201 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 44], ![6, 114, 342, 378, 534], 6544985/10^8, 200329792/10^8⟩
theorem cell1201_ok : cell1201.linearCheck = true ∨ cell1201.check = true :=
  Or.inl (by decide +kernel)

def cell1202 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 31, 45], ![6, 114, 342, 378, 546], 6544985/10^8, 200398838/10^8⟩
theorem cell1202_ok : cell1202.linearCheck = true ∨ cell1202.check = true :=
  Or.inl (by decide +kernel)

def cell1203 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 32, 40], ![6, 114, 342, 390, 486], 6544985/10^8, 204461934/10^8⟩
theorem cell1203_ok : cell1203.linearCheck = true ∨ cell1203.check = true :=
  Or.inl (by decide +kernel)

def cell1204 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 32, 41], ![6, 114, 342, 390, 498], 6544985/10^8, 208023548/10^8⟩
theorem cell1204_ok : cell1204.linearCheck = true ∨ cell1204.check = true :=
  Or.inl (by decide +kernel)

def cell1205 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 32, 42], ![6, 114, 342, 390, 510], 6544985/10^8, 210698291/10^8⟩
theorem cell1205_ok : cell1205.linearCheck = true ∨ cell1205.check = true :=
  Or.inl (by decide +kernel)

def cell1206 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 32, 43], ![6, 114, 342, 390, 522], 6544985/10^8, 212474563/10^8⟩
theorem cell1206_ok : cell1206.linearCheck = true ∨ cell1206.check = true :=
  Or.inr (by decide +kernel)

def cell1207 : QuadraticCell :=
  ⟨48, ![0, 9, 28, 33, 40], ![6, 114, 342, 402, 486], 6544985/10^8, 217068383/10^8⟩
theorem cell1207_ok : cell1207.linearCheck = true ∨ cell1207.check = true :=
  Or.inr (by decide +kernel)

def cell1208 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 38], ![6, 114, 354, 366, 462], 6544985/10^8, 182289035/10^8⟩
theorem cell1208_ok : cell1208.linearCheck = true ∨ cell1208.check = true :=
  Or.inl (by decide +kernel)

def cell1209 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 39], ![6, 114, 354, 366, 474], 6544985/10^8, 187149343/10^8⟩
theorem cell1209_ok : cell1209.linearCheck = true ∨ cell1209.check = true :=
  Or.inl (by decide +kernel)

def cell1210 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 40], ![6, 114, 354, 366, 486], 6544985/10^8, 191208266/10^8⟩
theorem cell1210_ok : cell1210.linearCheck = true ∨ cell1210.check = true :=
  Or.inl (by decide +kernel)

def cell1211 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 41], ![6, 114, 354, 366, 498], 6544985/10^8, 194448423/10^8⟩
theorem cell1211_ok : cell1211.linearCheck = true ∨ cell1211.check = true :=
  Or.inl (by decide +kernel)

def cell1212 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 42], ![6, 114, 354, 366, 510], 6544985/10^8, 196855936/10^8⟩
theorem cell1212_ok : cell1212.linearCheck = true ∨ cell1212.check = true :=
  Or.inl (by decide +kernel)

def cell1213 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 43], ![6, 114, 354, 366, 522], 6544985/10^8, 198420496/10^8⟩
theorem cell1213_ok : cell1213.linearCheck = true ∨ cell1213.check = true :=
  Or.inl (by decide +kernel)

def cell1214 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 44], ![6, 114, 354, 366, 534], 6544985/10^8, 199135405/10^8⟩
theorem cell1214_ok : cell1214.linearCheck = true ∨ cell1214.check = true :=
  Or.inl (by decide +kernel)

def cell1215 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 30, 45], ![6, 114, 354, 366, 546], 6544985/10^8, 198997600/10^8⟩
theorem cell1215_ok : cell1215.linearCheck = true ∨ cell1215.check = true :=
  Or.inl (by decide +kernel)

def cell1216 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 38], ![6, 114, 354, 378, 462], 6544985/10^8, 195181027/10^8⟩
theorem cell1216_ok : cell1216.linearCheck = true ∨ cell1216.check = true :=
  Or.inl (by decide +kernel)

def cell1217 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 39], ![6, 114, 354, 378, 474], 6544985/10^8, 200155740/10^8⟩
theorem cell1217_ok : cell1217.linearCheck = true ∨ cell1217.check = true :=
  Or.inl (by decide +kernel)

def cell1218 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 40], ![6, 114, 354, 378, 486], 6544985/10^8, 204276775/10^8⟩
theorem cell1218_ok : cell1218.linearCheck = true ∨ cell1218.check = true :=
  Or.inl (by decide +kernel)

def cell1219 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 41], ![6, 114, 354, 378, 498], 6544985/10^8, 207526284/10^8⟩
theorem cell1219_ok : cell1219.linearCheck = true ∨ cell1219.check = true :=
  Or.inl (by decide +kernel)

def cell1220 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 42], ![6, 114, 354, 378, 510], 6544985/10^8, 209890199/10^8⟩
theorem cell1220_ok : cell1220.linearCheck = true ∨ cell1220.check = true :=
  Or.inl (by decide +kernel)

def cell1221 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 43], ![6, 114, 354, 378, 522], 6544985/10^8, 211358297/10^8⟩
theorem cell1221_ok : cell1221.linearCheck = true ∨ cell1221.check = true :=
  Or.inl (by decide +kernel)

def cell1222 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 44], ![6, 114, 354, 378, 534], 6544985/10^8, 211924229/10^8⟩
theorem cell1222_ok : cell1222.linearCheck = true ∨ cell1222.check = true :=
  Or.inl (by decide +kernel)

def cell1223 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 31, 45], ![6, 114, 354, 378, 546], 6544985/10^8, 211585550/10^8⟩
theorem cell1223_ok : cell1223.linearCheck = true ∨ cell1223.check = true :=
  Or.inl (by decide +kernel)

def cell1224 : QuadraticCell :=
  ⟨48, ![0, 9, 29, 32, 40], ![6, 114, 354, 390, 486], 6544985/10^8, 217174780/10^8⟩
theorem cell1224_ok : cell1224.linearCheck = true ∨ cell1224.check = true :=
  Or.inr (by decide +kernel)

def cell1225 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 38], ![6, 114, 366, 366, 462], 6544985/10^8, 195357249/10^8⟩
theorem cell1225_ok : cell1225.linearCheck = true ∨ cell1225.check = true :=
  Or.inl (by decide +kernel)

def cell1226 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 39], ![6, 114, 366, 366, 474], 6544985/10^8, 200227359/10^8⟩
theorem cell1226_ok : cell1226.linearCheck = true ∨ cell1226.check = true :=
  Or.inl (by decide +kernel)

def cell1227 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 40], ![6, 114, 366, 366, 486], 6544985/10^8, 204243211/10^8⟩
theorem cell1227_ok : cell1227.linearCheck = true ∨ cell1227.check = true :=
  Or.inl (by decide +kernel)

def cell1228 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 41], ![6, 114, 366, 366, 498], 6544985/10^8, 207387425/10^8⟩
theorem cell1228_ok : cell1228.linearCheck = true ∨ cell1228.check = true :=
  Or.inl (by decide +kernel)

def cell1229 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 42], ![6, 114, 366, 366, 510], 6544985/10^8, 209646404/10^8⟩
theorem cell1229_ok : cell1229.linearCheck = true ∨ cell1229.check = true :=
  Or.inl (by decide +kernel)

def cell1230 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 43], ![6, 114, 366, 366, 522], 6544985/10^8, 211010383/10^8⟩
theorem cell1230_ok : cell1230.linearCheck = true ∨ cell1230.check = true :=
  Or.inl (by decide +kernel)

def cell1231 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 44], ![6, 114, 366, 366, 534], 6544985/10^8, 211473470/10^8⟩
theorem cell1231_ok : cell1231.linearCheck = true ∨ cell1231.check = true :=
  Or.inl (by decide +kernel)

def cell1232 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 30, 45], ![6, 114, 366, 366, 546], 6544985/10^8, 211033664/10^8⟩
theorem cell1232_ok : cell1232.linearCheck = true ∨ cell1232.check = true :=
  Or.inl (by decide +kernel)

def cell1233 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 31, 38], ![6, 114, 366, 378, 462], 6544985/10^8, 208254829/10^8⟩
theorem cell1233_ok : cell1233.linearCheck = true ∨ cell1233.check = true :=
  Or.inl (by decide +kernel)

def cell1234 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 31, 39], ![6, 114, 366, 378, 474], 6544985/10^8, 213231604/10^8⟩
theorem cell1234_ok : cell1234.linearCheck = true ∨ cell1234.check = true :=
  Or.inr (by decide +kernel)

def cell1235 : QuadraticCell :=
  ⟨48, ![0, 9, 30, 31, 40], ![6, 114, 366, 378, 486], 6544985/10^8, 217308460/10^8⟩
theorem cell1235_ok : cell1235.linearCheck = true ∨ cell1235.check = true :=
  Or.inr (by decide +kernel)

def cell1236 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 33, 42], ![6, 114, 390, 402, 510], 6544985/10^8, 274712063/10^8⟩
theorem cell1236_ok : cell1236.linearCheck = true ∨ cell1236.check = true :=
  Or.inr (by decide +kernel)

def cell1237 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 33, 43], ![6, 114, 390, 402, 522], 6544985/10^8, 276076778/10^8⟩
theorem cell1237_ok : cell1237.linearCheck = true ∨ cell1237.check = true :=
  Or.inr (by decide +kernel)

def cell1238 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 33, 44], ![6, 114, 390, 402, 534], 6544985/10^8, 276350082/10^8⟩
theorem cell1238_ok : cell1238.linearCheck = true ∨ cell1238.check = true :=
  Or.inr (by decide +kernel)

def cell1239 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 33, 45], ![6, 114, 390, 402, 546], 6544985/10^8, 275530532/10^8⟩
theorem cell1239_ok : cell1239.linearCheck = true ∨ cell1239.check = true :=
  Or.inr (by decide +kernel)

def cell1240 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 34, 42], ![6, 114, 390, 414, 510], 6544985/10^8, 287189906/10^8⟩
theorem cell1240_ok : cell1240.linearCheck = true ∨ cell1240.check = true :=
  Or.inl (by decide +kernel)

def cell1241 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 34, 43], ![6, 114, 390, 414, 522], 6544985/10^8, 288722476/10^8⟩
theorem cell1241_ok : cell1241.linearCheck = true ∨ cell1241.check = true :=
  Or.inl (by decide +kernel)

def cell1242 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 34, 44], ![6, 114, 390, 414, 534], 6544985/10^8, 289137022/10^8⟩
theorem cell1242_ok : cell1242.linearCheck = true ∨ cell1242.check = true :=
  Or.inl (by decide +kernel)

def cell1243 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 34, 45], ![6, 114, 390, 414, 546], 6544985/10^8, 288431259/10^8⟩
theorem cell1243_ok : cell1243.linearCheck = true ∨ cell1243.check = true :=
  Or.inl (by decide +kernel)

def cell1244 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 34, 46], ![6, 114, 390, 414, 558], 6544985/10^8, 286609077/10^8⟩
theorem cell1244_ok : cell1244.linearCheck = true ∨ cell1244.check = true :=
  Or.inl (by decide +kernel)

def cell1245 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 34, 47], ![6, 114, 390, 414, 570], 6544985/10^8, 283680563/10^8⟩
theorem cell1245_ok : cell1245.linearCheck = true ∨ cell1245.check = true :=
  Or.inl (by decide +kernel)

def cell1246 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 35, 42], ![6, 114, 390, 426, 510], 6544985/10^8, 299135966/10^8⟩
theorem cell1246_ok : cell1246.linearCheck = true ∨ cell1246.check = true :=
  Or.inl (by decide +kernel)

def cell1247 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 35, 43], ![6, 114, 390, 426, 522], 6544985/10^8, 300892099/10^8⟩
theorem cell1247_ok : cell1247.linearCheck = true ∨ cell1247.check = true :=
  Or.inl (by decide +kernel)

def cell1248 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 35, 44], ![6, 114, 390, 426, 534], 6544985/10^8, 301507149/10^8⟩
theorem cell1248_ok : cell1248.linearCheck = true ∨ cell1248.check = true :=
  Or.inl (by decide +kernel)

def cell1249 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 35, 45], ![6, 114, 390, 426, 546], 6544985/10^8, 300977580/10^8⟩
theorem cell1249_ok : cell1249.linearCheck = true ∨ cell1249.check = true :=
  Or.inl (by decide +kernel)

def cell1250 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 35, 46], ![6, 114, 390, 426, 558], 6544985/10^8, 299306435/10^8⟩
theorem cell1250_ok : cell1250.linearCheck = true ∨ cell1250.check = true :=
  Or.inl (by decide +kernel)

def cell1251 : QuadraticCell :=
  ⟨48, ![0, 9, 32, 35, 47], ![6, 114, 390, 426, 570], 6544985/10^8, 296503358/10^8⟩
theorem cell1251_ok : cell1251.linearCheck = true ∨ cell1251.check = true :=
  Or.inl (by decide +kernel)

def cell1252 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 33, 40], ![6, 114, 402, 402, 486], 6544985/10^8, 281356275/10^8⟩
theorem cell1252_ok : cell1252.linearCheck = true ∨ cell1252.check = true :=
  Or.inl (by decide +kernel)

def cell1253 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 33, 41], ![6, 114, 402, 402, 498], 6544985/10^8, 285020816/10^8⟩
theorem cell1253_ok : cell1253.linearCheck = true ∨ cell1253.check = true :=
  Or.inl (by decide +kernel)

def cell1254 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 33, 42], ![6, 114, 402, 402, 510], 6544985/10^8, 287588806/10^8⟩
theorem cell1254_ok : cell1254.linearCheck = true ∨ cell1254.check = true :=
  Or.inl (by decide +kernel)

def cell1255 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 33, 43], ![6, 114, 402, 402, 522], 6544985/10^8, 289045948/10^8⟩
theorem cell1255_ok : cell1255.linearCheck = true ∨ cell1255.check = true :=
  Or.inl (by decide +kernel)

def cell1256 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 33, 44], ![6, 114, 402, 402, 534], 6544985/10^8, 289384186/10^8⟩
theorem cell1256_ok : cell1256.linearCheck = true ∨ cell1256.check = true :=
  Or.inl (by decide +kernel)

def cell1257 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 33, 45], ![6, 114, 402, 402, 546], 6544985/10^8, 288601652/10^8⟩
theorem cell1257_ok : cell1257.linearCheck = true ∨ cell1257.check = true :=
  Or.inl (by decide +kernel)

def cell1258 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 34, 42], ![6, 114, 402, 414, 510], 6544985/10^8, 300096523/10^8⟩
theorem cell1258_ok : cell1258.linearCheck = true ∨ cell1258.check = true :=
  Or.inl (by decide +kernel)

def cell1259 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 34, 43], ![6, 114, 402, 414, 522], 6544985/10^8, 301710323/10^8⟩
theorem cell1259_ok : cell1259.linearCheck = true ∨ cell1259.check = true :=
  Or.inl (by decide +kernel)

def cell1260 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 34, 44], ![6, 114, 402, 414, 534], 6544985/10^8, 302180964/10^8⟩
theorem cell1260_ok : cell1260.linearCheck = true ∨ cell1260.check = true :=
  Or.inl (by decide +kernel)

def cell1261 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 34, 45], ![6, 114, 402, 414, 546], 6544985/10^8, 301505736/10^8⟩
theorem cell1261_ok : cell1261.linearCheck = true ∨ cell1261.check = true :=
  Or.inl (by decide +kernel)

def cell1262 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 34, 46], ![6, 114, 402, 414, 558], 6544985/10^8, 299688527/10^8⟩
theorem cell1262_ok : cell1262.linearCheck = true ∨ cell1262.check = true :=
  Or.inl (by decide +kernel)

def cell1263 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 34, 47], ![6, 114, 402, 414, 570], 6544985/10^8, 296739857/10^8⟩
theorem cell1263_ok : cell1263.linearCheck = true ∨ cell1263.check = true :=
  Or.inl (by decide +kernel)

def cell1264 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 35, 42], ![6, 114, 402, 426, 510], 6544985/10^8, 312078119/10^8⟩
theorem cell1264_ok : cell1264.linearCheck = true ∨ cell1264.check = true :=
  Or.inl (by decide +kernel)

def cell1265 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 35, 43], ![6, 114, 402, 426, 522], 6544985/10^8, 313902932/10^8⟩
theorem cell1265_ok : cell1265.linearCheck = true ∨ cell1265.check = true :=
  Or.inl (by decide +kernel)

def cell1266 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 35, 44], ![6, 114, 402, 426, 534], 6544985/10^8, 314563544/10^8⟩
theorem cell1266_ok : cell1266.linearCheck = true ∨ cell1266.check = true :=
  Or.inl (by decide +kernel)

def cell1267 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 35, 45], ![6, 114, 402, 426, 546], 6544985/10^8, 314055992/10^8⟩
theorem cell1267_ok : cell1267.linearCheck = true ∨ cell1267.check = true :=
  Or.inl (by decide +kernel)

def cell1268 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 35, 46], ![6, 114, 402, 426, 558], 6544985/10^8, 312383319/10^8⟩
theorem cell1268_ok : cell1268.linearCheck = true ∨ cell1268.check = true :=
  Or.inl (by decide +kernel)

def cell1269 : QuadraticCell :=
  ⟨48, ![0, 9, 33, 35, 47], ![6, 114, 402, 426, 570], 6544985/10^8, 309555597/10^8⟩
theorem cell1269_ok : cell1269.linearCheck = true ∨ cell1269.check = true :=
  Or.inl (by decide +kernel)

def cell1270 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 14, 24], ![6, 126, 150, 174, 294], 6544985/10^8, 303516879/10^8⟩
theorem cell1270_ok : cell1270.linearCheck = true ∨ cell1270.check = true :=
  Or.inl (by decide +kernel)

def cell1271 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 14, 25], ![6, 126, 150, 174, 306], 6544985/10^8, 291515699/10^8⟩
theorem cell1271_ok : cell1271.linearCheck = true ∨ cell1271.check = true :=
  Or.inl (by decide +kernel)

def cell1272 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 15, 24], ![6, 126, 150, 186, 294], 6544985/10^8, 295653757/10^8⟩
theorem cell1272_ok : cell1272.linearCheck = true ∨ cell1272.check = true :=
  Or.inl (by decide +kernel)

def cell1273 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 15, 25], ![6, 126, 150, 186, 306], 6544985/10^8, 283475961/10^8⟩
theorem cell1273_ok : cell1273.linearCheck = true ∨ cell1273.check = true :=
  Or.inl (by decide +kernel)

def cell1274 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 16, 24], ![6, 126, 150, 198, 294], 6544985/10^8, 286816142/10^8⟩
theorem cell1274_ok : cell1274.linearCheck = true ∨ cell1274.check = true :=
  Or.inl (by decide +kernel)

def cell1275 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 16, 25], ![6, 126, 150, 198, 306], 6544985/10^8, 274484849/10^8⟩
theorem cell1275_ok : cell1275.linearCheck = true ∨ cell1275.check = true :=
  Or.inr (by decide +kernel)

def cell1276 : QuadraticCell :=
  ⟨48, ![0, 10, 12, 17, 24], ![6, 126, 150, 210, 294], 6544985/10^8, 277069738/10^8⟩
theorem cell1276_ok : cell1276.linearCheck = true ∨ cell1276.check = true :=
  Or.inr (by decide +kernel)

def cell1277 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 14, 24], ![6, 126, 162, 174, 294], 6544985/10^8, 298660689/10^8⟩
theorem cell1277_ok : cell1277.linearCheck = true ∨ cell1277.check = true :=
  Or.inl (by decide +kernel)

def cell1278 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 14, 25], ![6, 126, 162, 174, 306], 6544985/10^8, 286456129/10^8⟩
theorem cell1278_ok : cell1278.linearCheck = true ∨ cell1278.check = true :=
  Or.inl (by decide +kernel)

def cell1279 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 15, 24], ![6, 126, 162, 186, 294], 6544985/10^8, 291234271/10^8⟩
theorem cell1279_ok : cell1279.linearCheck = true ∨ cell1279.check = true :=
  Or.inl (by decide +kernel)

def cell1280 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 15, 25], ![6, 126, 162, 186, 306], 6544985/10^8, 278863545/10^8⟩
theorem cell1280_ok : cell1280.linearCheck = true ∨ cell1280.check = true :=
  Or.inl (by decide +kernel)

def cell1281 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 16, 24], ![6, 126, 162, 198, 294], 6544985/10^8, 282817808/10^8⟩
theorem cell1281_ok : cell1281.linearCheck = true ∨ cell1281.check = true :=
  Or.inl (by decide +kernel)

def cell1282 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 16, 25], ![6, 126, 162, 198, 306], 6544985/10^8, 270304172/10^8⟩
theorem cell1282_ok : cell1282.linearCheck = true ∨ cell1282.check = true :=
  Or.inr (by decide +kernel)

def cell1283 : QuadraticCell :=
  ⟨48, ![0, 10, 13, 17, 24], ![6, 126, 162, 210, 294], 6544985/10^8, 273471043/10^8⟩
theorem cell1283_ok : cell1283.linearCheck = true ∨ cell1283.check = true :=
  Or.inr (by decide +kernel)

def cell1284 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 14, 24], ![6, 126, 174, 174, 294], 6544985/10^8, 292720420/10^8⟩
theorem cell1284_ok : cell1284.linearCheck = true ∨ cell1284.check = true :=
  Or.inl (by decide +kernel)

def cell1285 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 14, 25], ![6, 126, 174, 174, 306], 6544985/10^8, 280336972/10^8⟩
theorem cell1285_ok : cell1285.linearCheck = true ∨ cell1285.check = true :=
  Or.inl (by decide +kernel)

def cell1286 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 14, 26], ![6, 126, 174, 174, 318], 6544985/10^8, 268717179/10^8⟩
theorem cell1286_ok : cell1286.linearCheck = true ∨ cell1286.check = true :=
  Or.inr (by decide +kernel)

def cell1287 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 15, 24], ![6, 126, 174, 186, 294], 6544985/10^8, 285733644/10^8⟩
theorem cell1287_ok : cell1287.linearCheck = true ∨ cell1287.check = true :=
  Or.inl (by decide +kernel)

def cell1288 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 15, 25], ![6, 126, 174, 186, 306], 6544985/10^8, 273195642/10^8⟩
theorem cell1288_ok : cell1288.linearCheck = true ∨ cell1288.check = true :=
  Or.inr (by decide +kernel)

def cell1289 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 16, 22], ![6, 126, 174, 198, 270], 6544985/10^8, 303822094/10^8⟩
theorem cell1289_ok : cell1289.linearCheck = true ∨ cell1289.check = true :=
  Or.inl (by decide +kernel)

def cell1290 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 16, 23], ![6, 126, 174, 198, 282], 6544985/10^8, 290744302/10^8⟩
theorem cell1290_ok : cell1290.linearCheck = true ∨ cell1290.check = true :=
  Or.inl (by decide +kernel)

def cell1291 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 16, 24], ![6, 126, 174, 198, 294], 6544985/10^8, 277745878/10^8⟩
theorem cell1291_ok : cell1291.linearCheck = true ∨ cell1291.check = true :=
  Or.inl (by decide +kernel)

def cell1292 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 17, 22], ![6, 126, 174, 210, 270], 6544985/10^8, 294913925/10^8⟩
theorem cell1292_ok : cell1292.linearCheck = true ∨ cell1292.check = true :=
  Or.inl (by decide +kernel)

def cell1293 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 17, 23], ![6, 126, 174, 210, 282], 6544985/10^8, 281852059/10^8⟩
theorem cell1293_ok : cell1293.linearCheck = true ∨ cell1293.check = true :=
  Or.inl (by decide +kernel)

def cell1294 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 17, 28], ![6, 126, 174, 210, 342], 6544985/10^8, 222223953/10^8⟩
theorem cell1294_ok : cell1294.linearCheck = true ∨ cell1294.check = true :=
  Or.inr (by decide +kernel)

def cell1295 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 17, 29], ![6, 126, 174, 210, 354], 6544985/10^8, 213580850/10^8⟩
theorem cell1295_ok : cell1295.linearCheck = true ∨ cell1295.check = true :=
  Or.inr (by decide +kernel)

def cell1296 : QuadraticCell :=
  ⟨48, ![0, 10, 14, 19, 27], ![6, 126, 174, 234, 330], 6544985/10^8, 211125987/10^8⟩
theorem cell1296_ok : cell1296.linearCheck = true ∨ cell1296.check = true :=
  Or.inl (by decide +kernel)

def cell1297 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 15, 24], ![6, 126, 186, 186, 294], 6544985/10^8, 279185230/10^8⟩
theorem cell1297_ok : cell1297.linearCheck = true ∨ cell1297.check = true :=
  Or.inl (by decide +kernel)

def cell1298 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 16, 22], ![6, 126, 186, 198, 270], 6544985/10^8, 297734379/10^8⟩
theorem cell1298_ok : cell1298.linearCheck = true ∨ cell1298.check = true :=
  Or.inl (by decide +kernel)

def cell1299 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 16, 23], ![6, 126, 186, 198, 282], 6544985/10^8, 284677445/10^8⟩
theorem cell1299_ok : cell1299.linearCheck = true ∨ cell1299.check = true :=
  Or.inl (by decide +kernel)

def cell1300 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 16, 24], ![6, 126, 186, 198, 294], 6544985/10^8, 271629762/10^8⟩
theorem cell1300_ok : cell1300.linearCheck = true ∨ cell1300.check = true :=
  Or.inr (by decide +kernel)

def cell1301 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 16, 29], ![6, 126, 186, 198, 354], 6544985/10^8, 216112896/10^8⟩
theorem cell1301_ok : cell1301.linearCheck = true ∨ cell1301.check = true :=
  Or.inr (by decide +kernel)

def cell1302 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 17, 22], ![6, 126, 186, 210, 270], 6544985/10^8, 289210415/10^8⟩
theorem cell1302_ok : cell1302.linearCheck = true ∨ cell1302.check = true :=
  Or.inl (by decide +kernel)

def cell1303 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 17, 23], ![6, 126, 186, 210, 282], 6544985/10^8, 276188571/10^8⟩
theorem cell1303_ok : cell1303.linearCheck = true ∨ cell1303.check = true :=
  Or.inr (by decide +kernel)

def cell1304 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 17, 28], ![6, 126, 186, 210, 342], 6544985/10^8, 215505348/10^8⟩
theorem cell1304_ok : cell1304.linearCheck = true ∨ cell1304.check = true :=
  Or.inr (by decide +kernel)

def cell1305 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 17, 29], ![6, 126, 186, 210, 354], 6544985/10^8, 206366857/10^8⟩
theorem cell1305_ok : cell1305.linearCheck = true ∨ cell1305.check = true :=
  Or.inl (by decide +kernel)

def cell1306 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 18, 27], ![6, 126, 186, 222, 330], 6544985/10^8, 216252269/10^8⟩
theorem cell1306_ok : cell1306.linearCheck = true ∨ cell1306.check = true :=
  Or.inr (by decide +kernel)

def cell1307 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 19, 26], ![6, 126, 186, 234, 318], 6544985/10^8, 217736862/10^8⟩
theorem cell1307_ok : cell1307.linearCheck = true ∨ cell1307.check = true :=
  Or.inr (by decide +kernel)

def cell1308 : QuadraticCell :=
  ⟨48, ![0, 10, 15, 19, 27], ![6, 126, 186, 234, 330], 6544985/10^8, 205646381/10^8⟩
theorem cell1308_ok : cell1308.linearCheck = true ∨ cell1308.check = true :=
  Or.inl (by decide +kernel)

def cell1309 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 16, 22], ![6, 126, 198, 198, 270], 6544985/10^8, 290597448/10^8⟩
theorem cell1309_ok : cell1309.linearCheck = true ∨ cell1309.check = true :=
  Or.inl (by decide +kernel)

def cell1310 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 16, 23], ![6, 126, 198, 198, 282], 6544985/10^8, 277580052/10^8⟩
theorem cell1310_ok : cell1310.linearCheck = true ∨ cell1310.check = true :=
  Or.inr (by decide +kernel)

def cell1311 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 16, 28], ![6, 126, 198, 198, 342], 6544985/10^8, 216805885/10^8⟩
theorem cell1311_ok : cell1311.linearCheck = true ∨ cell1311.check = true :=
  Or.inr (by decide +kernel)

def cell1312 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 16, 29], ![6, 126, 198, 198, 354], 6544985/10^8, 207617076/10^8⟩
theorem cell1312_ok : cell1312.linearCheck = true ∨ cell1312.check = true :=
  Or.inl (by decide +kernel)

def cell1313 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 17, 22], ![6, 126, 198, 210, 270], 6544985/10^8, 282458950/10^8⟩
theorem cell1313_ok : cell1313.linearCheck = true ∨ cell1313.check = true :=
  Or.inl (by decide +kernel)

def cell1314 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 17, 27], ![6, 126, 198, 210, 330], 6544985/10^8, 218871443/10^8⟩
theorem cell1314_ok : cell1314.linearCheck = true ∨ cell1314.check = true :=
  Or.inr (by decide +kernel)

def cell1315 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 17, 28], ![6, 126, 198, 210, 342], 6544985/10^8, 207909995/10^8⟩
theorem cell1315_ok : cell1315.linearCheck = true ∨ cell1315.check = true :=
  Or.inl (by decide +kernel)

def cell1316 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 17, 29], ![6, 126, 198, 210, 354], 6544985/10^8, 198309415/10^8⟩
theorem cell1316_ok : cell1316.linearCheck = true ∨ cell1316.check = true :=
  Or.inl (by decide +kernel)

def cell1317 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 18, 27], ![6, 126, 198, 222, 330], 6544985/10^8, 209474582/10^8⟩
theorem cell1317_ok : cell1317.linearCheck = true ∨ cell1317.check = true :=
  Or.inl (by decide +kernel)

def cell1318 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 19, 26], ![6, 126, 198, 234, 318], 6544985/10^8, 211649208/10^8⟩
theorem cell1318_ok : cell1318.linearCheck = true ∨ cell1318.check = true :=
  Or.inl (by decide +kernel)

def cell1319 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 19, 27], ![6, 126, 198, 234, 330], 6544985/10^8, 199301648/10^8⟩
theorem cell1319_ok : cell1319.linearCheck = true ∨ cell1319.check = true :=
  Or.inl (by decide +kernel)

def cell1320 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 20, 26], ![6, 126, 198, 246, 318], 6544985/10^8, 200913962/10^8⟩
theorem cell1320_ok : cell1320.linearCheck = true ∨ cell1320.check = true :=
  Or.inl (by decide +kernel)

def cell1321 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 20, 27], ![6, 126, 198, 246, 330], 6544985/10^8, 188415767/10^8⟩
theorem cell1321_ok : cell1321.linearCheck = true ∨ cell1321.check = true :=
  Or.inl (by decide +kernel)

def cell1322 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 21, 26], ![6, 126, 198, 258, 318], 6544985/10^8, 189509427/10^8⟩
theorem cell1322_ok : cell1322.linearCheck = true ∨ cell1322.check = true :=
  Or.inl (by decide +kernel)

def cell1323 : QuadraticCell :=
  ⟨48, ![0, 10, 16, 21, 27], ![6, 126, 198, 258, 330], 6544985/10^8, 176889457/10^8⟩
theorem cell1323_ok : cell1323.linearCheck = true ∨ cell1323.check = true :=
  Or.inl (by decide +kernel)

def cell1324 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 17, 22], ![6, 126, 210, 210, 270], 6544985/10^8, 274702467/10^8⟩
theorem cell1324_ok : cell1324.linearCheck = true ∨ cell1324.check = true :=
  Or.inr (by decide +kernel)

def cell1325 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 17, 27], ![6, 126, 210, 210, 330], 6544985/10^8, 210770068/10^8⟩
theorem cell1325_ok : cell1325.linearCheck = true ∨ cell1325.check = true :=
  Or.inl (by decide +kernel)

def cell1326 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 17, 28], ![6, 126, 210, 210, 342], 6544985/10^8, 199475676/10^8⟩
theorem cell1326_ok : cell1326.linearCheck = true ∨ cell1326.check = true :=
  Or.inl (by decide +kernel)

def cell1327 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 17, 29], ![6, 126, 210, 210, 354], 6544985/10^8, 189448155/10^8⟩
theorem cell1327_ok : cell1327.linearCheck = true ∨ cell1327.check = true :=
  Or.inl (by decide +kernel)

def cell1328 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 18, 26], ![6, 126, 210, 222, 318], 6544985/10^8, 214231102/10^8⟩
theorem cell1328_ok : cell1328.linearCheck = true ∨ cell1328.check = true :=
  Or.inr (by decide +kernel)

def cell1329 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 18, 27], ![6, 126, 210, 222, 330], 6544985/10^8, 201837041/10^8⟩
theorem cell1329_ok : cell1329.linearCheck = true ∨ cell1329.check = true :=
  Or.inl (by decide +kernel)

def cell1330 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 19, 25], ![6, 126, 210, 234, 306], 6544985/10^8, 217642000/10^8⟩
theorem cell1330_ok : cell1330.linearCheck = true ∨ cell1330.check = true :=
  Or.inr (by decide +kernel)

def cell1331 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 19, 26], ![6, 126, 210, 234, 318], 6544985/10^8, 204685011/10^8⟩
theorem cell1331_ok : cell1331.linearCheck = true ∨ cell1331.check = true :=
  Or.inl (by decide +kernel)

def cell1332 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 19, 27], ![6, 126, 210, 234, 330], 6544985/10^8, 192120490/10^8⟩
theorem cell1332_ok : cell1332.linearCheck = true ∨ cell1332.check = true :=
  Or.inl (by decide +kernel)

def cell1333 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 20, 26], ![6, 126, 210, 246, 318], 6544985/10^8, 194378866/10^8⟩
theorem cell1333_ok : cell1333.linearCheck = true ∨ cell1333.check = true :=
  Or.inl (by decide +kernel)

def cell1334 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 20, 27], ![6, 126, 210, 246, 330], 6544985/10^8, 181674968/10^8⟩
theorem cell1334_ok : cell1334.linearCheck = true ∨ cell1334.check = true :=
  Or.inl (by decide +kernel)

def cell1335 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 21, 26], ![6, 126, 210, 258, 318], 6544985/10^8, 183376402/10^8⟩
theorem cell1335_ok : cell1335.linearCheck = true ∨ cell1335.check = true :=
  Or.inl (by decide +kernel)

def cell1336 : QuadraticCell :=
  ⟨48, ![0, 10, 17, 21, 27], ![6, 126, 210, 258, 330], 6544985/10^8, 170562397/10^8⟩
theorem cell1336_ok : cell1336.linearCheck = true ∨ cell1336.check = true :=
  Or.inl (by decide +kernel)

def cell1337 : QuadraticCell :=
  ⟨48, ![0, 10, 18, 18, 26], ![6, 126, 222, 222, 318], 6544985/10^8, 205962093/10^8⟩
theorem cell1337_ok : cell1337.linearCheck = true ∨ cell1337.check = true :=
  Or.inl (by decide +kernel)

def cell1338 : QuadraticCell :=
  ⟨48, ![0, 10, 18, 18, 27], ![6, 126, 222, 222, 330], 6544985/10^8, 193376747/10^8⟩
theorem cell1338_ok : cell1338.linearCheck = true ∨ cell1338.check = true :=
  Or.inl (by decide +kernel)

def cell1339 : QuadraticCell :=
  ⟨48, ![0, 10, 18, 19, 26], ![6, 126, 222, 234, 318], 6544985/10^8, 196877247/10^8⟩
theorem cell1339_ok : cell1339.linearCheck = true ∨ cell1339.check = true :=
  Or.inl (by decide +kernel)

def cell1340 : QuadraticCell :=
  ⟨48, ![0, 10, 18, 19, 27], ![6, 126, 222, 234, 330], 6544985/10^8, 184135645/10^8⟩
theorem cell1340_ok : cell1340.linearCheck = true ∨ cell1340.check = true :=
  Or.inl (by decide +kernel)

def cell1341 : QuadraticCell :=
  ⟨48, ![0, 10, 19, 19, 26], ![6, 126, 234, 234, 318], 6544985/10^8, 188263440/10^8⟩
theorem cell1341_ok : cell1341.linearCheck = true ∨ cell1341.check = true :=
  Or.inl (by decide +kernel)

def cell1342 : QuadraticCell :=
  ⟨48, ![0, 10, 19, 19, 27], ![6, 126, 234, 234, 330], 6544985/10^8, 175383896/10^8⟩
theorem cell1342_ok : cell1342.linearCheck = true ∨ cell1342.check = true :=
  Or.inl (by decide +kernel)

def cell1343 : QuadraticCell :=
  ⟨48, ![0, 10, 28, 32, 40], ![6, 126, 342, 390, 486], 6544985/10^8, 192532637/10^8⟩
theorem cell1343_ok : cell1343.linearCheck = true ∨ cell1343.check = true :=
  Or.inl (by decide +kernel)

def cell1344 : QuadraticCell :=
  ⟨48, ![0, 10, 28, 32, 41], ![6, 126, 342, 390, 498], 6544985/10^8, 195779491/10^8⟩
theorem cell1344_ok : cell1344.linearCheck = true ∨ cell1344.check = true :=
  Or.inl (by decide +kernel)

def cell1345 : QuadraticCell :=
  ⟨48, ![0, 10, 28, 33, 40], ![6, 126, 342, 402, 486], 6544985/10^8, 205045212/10^8⟩
theorem cell1345_ok : cell1345.linearCheck = true ∨ cell1345.check = true :=
  Or.inl (by decide +kernel)

def cell1346 : QuadraticCell :=
  ⟨48, ![0, 10, 28, 33, 41], ![6, 126, 342, 402, 498], 6544985/10^8, 208507635/10^8⟩
theorem cell1346_ok : cell1346.linearCheck = true ∨ cell1346.check = true :=
  Or.inl (by decide +kernel)

def cell1347 : QuadraticCell :=
  ⟨48, ![0, 10, 29, 32, 40], ![6, 126, 354, 390, 486], 6544985/10^8, 205322987/10^8⟩
theorem cell1347_ok : cell1347.linearCheck = true ∨ cell1347.check = true :=
  Or.inl (by decide +kernel)

def cell1348 : QuadraticCell :=
  ⟨48, ![0, 10, 29, 32, 41], ![6, 126, 354, 390, 498], 6544985/10^8, 208370635/10^8⟩
theorem cell1348_ok : cell1348.linearCheck = true ∨ cell1348.check = true :=
  Or.inl (by decide +kernel)

def cell1349 : QuadraticCell :=
  ⟨48, ![0, 10, 29, 33, 40], ![6, 126, 354, 402, 486], 6544985/10^8, 217781106/10^8⟩
theorem cell1349_ok : cell1349.linearCheck = true ∨ cell1349.check = true :=
  Or.inr (by decide +kernel)

def cell1350 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 38], ![6, 126, 366, 366, 462], 6544985/10^8, 184447575/10^8⟩
theorem cell1350_ok : cell1350.linearCheck = true ∨ cell1350.check = true :=
  Or.inl (by decide +kernel)

def cell1351 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 39], ![6, 126, 366, 366, 474], 6544985/10^8, 188880805/10^8⟩
theorem cell1351_ok : cell1351.linearCheck = true ∨ cell1351.check = true :=
  Or.inl (by decide +kernel)

def cell1352 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 40], ![6, 126, 366, 366, 486], 6544985/10^8, 192505263/10^8⟩
theorem cell1352_ok : cell1352.linearCheck = true ∨ cell1352.check = true :=
  Or.inl (by decide +kernel)

def cell1353 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 41], ![6, 126, 366, 366, 498], 6544985/10^8, 195305427/10^8⟩
theorem cell1353_ok : cell1353.linearCheck = true ∨ cell1353.check = true :=
  Or.inl (by decide +kernel)

def cell1354 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 42], ![6, 126, 366, 366, 510], 6544985/10^8, 197269302/10^8⟩
theorem cell1354_ok : cell1354.linearCheck = true ∨ cell1354.check = true :=
  Or.inl (by decide +kernel)

def cell1355 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 43], ![6, 126, 366, 366, 522], 6544985/10^8, 198388478/10^8⟩
theorem cell1355_ok : cell1355.linearCheck = true ∨ cell1355.check = true :=
  Or.inl (by decide +kernel)

def cell1356 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 44], ![6, 126, 366, 366, 534], 6544985/10^8, 198658163/10^8⟩
theorem cell1356_ok : cell1356.linearCheck = true ∨ cell1356.check = true :=
  Or.inl (by decide +kernel)

def cell1357 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 30, 45], ![6, 126, 366, 366, 546], 6544985/10^8, 198077201/10^8⟩
theorem cell1357_ok : cell1357.linearCheck = true ∨ cell1357.check = true :=
  Or.inl (by decide +kernel)

def cell1358 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 38], ![6, 126, 366, 378, 462], 6544985/10^8, 197257116/10^8⟩
theorem cell1358_ok : cell1358.linearCheck = true ∨ cell1358.check = true :=
  Or.inl (by decide +kernel)

def cell1359 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 39], ![6, 126, 366, 378, 474], 6544985/10^8, 201832910/10^8⟩
theorem cell1359_ok : cell1359.linearCheck = true ∨ cell1359.check = true :=
  Or.inl (by decide +kernel)

def cell1360 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 40], ![6, 126, 366, 378, 486], 6544985/10^8, 205547555/10^8⟩
theorem cell1360_ok : cell1360.linearCheck = true ∨ cell1360.check = true :=
  Or.inl (by decide +kernel)

def cell1361 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 41], ![6, 126, 366, 378, 498], 6544985/10^8, 208384981/10^8⟩
theorem cell1361_ok : cell1361.linearCheck = true ∨ cell1361.check = true :=
  Or.inl (by decide +kernel)

def cell1362 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 42], ![6, 126, 366, 378, 510], 6544985/10^8, 210332915/10^8⟩
theorem cell1362_ok : cell1362.linearCheck = true ∨ cell1362.check = true :=
  Or.inl (by decide +kernel)

def cell1363 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 43], ![6, 126, 366, 378, 522], 6544985/10^8, 211382936/10^8⟩
theorem cell1363_ok : cell1363.linearCheck = true ∨ cell1363.check = true :=
  Or.inl (by decide +kernel)

def cell1364 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 44], ![6, 126, 366, 378, 534], 6544985/10^8, 211530509/10^8⟩
theorem cell1364_ok : cell1364.linearCheck = true ∨ cell1364.check = true :=
  Or.inl (by decide +kernel)

def cell1365 : QuadraticCell :=
  ⟨48, ![0, 10, 30, 31, 45], ![6, 126, 366, 378, 546], 6544985/10^8, 210774996/10^8⟩
theorem cell1365_ok : cell1365.linearCheck = true ∨ cell1365.check = true :=
  Or.inl (by decide +kernel)

def cell1366 : QuadraticCell :=
  ⟨48, ![0, 10, 31, 31, 38], ![6, 126, 378, 378, 462], 6544985/10^8, 210100066/10^8⟩
theorem cell1366_ok : cell1366.linearCheck = true ∨ cell1366.check = true :=
  Or.inl (by decide +kernel)

def cell1367 : QuadraticCell :=
  ⟨48, ![0, 10, 31, 31, 39], ![6, 126, 378, 378, 474], 6544985/10^8, 214800591/10^8⟩
theorem cell1367_ok : cell1367.linearCheck = true ∨ cell1367.check = true :=
  Or.inr (by decide +kernel)

def cell1368 : QuadraticCell :=
  ⟨48, ![0, 10, 31, 35, 42], ![6, 126, 378, 426, 510], 6544985/10^8, 273512067/10^8⟩
theorem cell1368_ok : cell1368.linearCheck = true ∨ cell1368.check = true :=
  Or.inr (by decide +kernel)

def cell1369 : QuadraticCell :=
  ⟨48, ![0, 10, 31, 35, 43], ![6, 126, 378, 426, 522], 6544985/10^8, 275112625/10^8⟩
theorem cell1369_ok : cell1369.linearCheck = true ∨ cell1369.check = true :=
  Or.inr (by decide +kernel)

def cell1370 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 34, 42], ![6, 126, 390, 414, 510], 6544985/10^8, 274712063/10^8⟩
theorem cell1370_ok : cell1370.linearCheck = true ∨ cell1370.check = true :=
  Or.inr (by decide +kernel)

def cell1371 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 34, 43], ![6, 126, 390, 414, 522], 6544985/10^8, 276076778/10^8⟩
theorem cell1371_ok : cell1371.linearCheck = true ∨ cell1371.check = true :=
  Or.inr (by decide +kernel)

def cell1372 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 34, 44], ![6, 126, 390, 414, 534], 6544985/10^8, 276350082/10^8⟩
theorem cell1372_ok : cell1372.linearCheck = true ∨ cell1372.check = true :=
  Or.inr (by decide +kernel)

def cell1373 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 34, 45], ![6, 126, 390, 414, 546], 6544985/10^8, 275530532/10^8⟩
theorem cell1373_ok : cell1373.linearCheck = true ∨ cell1373.check = true :=
  Or.inr (by decide +kernel)

def cell1374 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 34, 46], ![6, 126, 390, 414, 558], 6544985/10^8, 273622451/10^8⟩
theorem cell1374_ok : cell1374.linearCheck = true ∨ cell1374.check = true :=
  Or.inr (by decide +kernel)

def cell1375 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 40], ![6, 126, 390, 426, 486], 6544985/10^8, 280066988/10^8⟩
theorem cell1375_ok : cell1375.linearCheck = true ∨ cell1375.check = true :=
  Or.inl (by decide +kernel)

def cell1376 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 41], ![6, 126, 390, 426, 498], 6544985/10^8, 283873041/10^8⟩
theorem cell1376_ok : cell1376.linearCheck = true ∨ cell1376.check = true :=
  Or.inl (by decide +kernel)

def cell1377 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 42], ![6, 126, 390, 426, 510], 6544985/10^8, 286586329/10^8⟩
theorem cell1377_ok : cell1377.linearCheck = true ∨ cell1377.check = true :=
  Or.inl (by decide +kernel)

def cell1378 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 43], ![6, 126, 390, 426, 522], 6544985/10^8, 288191770/10^8⟩
theorem cell1378_ok : cell1378.linearCheck = true ∨ cell1378.check = true :=
  Or.inl (by decide +kernel)

def cell1379 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 44], ![6, 126, 390, 426, 534], 6544985/10^8, 288680503/10^8⟩
theorem cell1379_ok : cell1379.linearCheck = true ∨ cell1379.check = true :=
  Or.inl (by decide +kernel)

def cell1380 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 45], ![6, 126, 390, 426, 546], 6544985/10^8, 288049838/10^8⟩
theorem cell1380_ok : cell1380.linearCheck = true ∨ cell1380.check = true :=
  Or.inl (by decide +kernel)

def cell1381 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 46], ![6, 126, 390, 426, 558], 6544985/10^8, 286303244/10^8⟩
theorem cell1381_ok : cell1381.linearCheck = true ∨ cell1381.check = true :=
  Or.inl (by decide +kernel)

def cell1382 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 35, 47], ![6, 126, 390, 426, 570], 6544985/10^8, 283450371/10^8⟩
theorem cell1382_ok : cell1382.linearCheck = true ∨ cell1382.check = true :=
  Or.inl (by decide +kernel)

def cell1383 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 36, 42], ![6, 126, 390, 438, 510], 6544985/10^8, 297789486/10^8⟩
theorem cell1383_ok : cell1383.linearCheck = true ∨ cell1383.check = true :=
  Or.inl (by decide +kernel)

def cell1384 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 36, 43], ![6, 126, 390, 438, 522], 6544985/10^8, 299682619/10^8⟩
theorem cell1384_ok : cell1384.linearCheck = true ∨ cell1384.check = true :=
  Or.inl (by decide +kernel)

def cell1385 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 36, 44], ![6, 126, 390, 438, 534], 6544985/10^8, 300437533/10^8⟩
theorem cell1385_ok : cell1385.linearCheck = true ∨ cell1385.check = true :=
  Or.inl (by decide +kernel)

def cell1386 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 36, 45], ![6, 126, 390, 438, 546], 6544985/10^8, 300049902/10^8⟩
theorem cell1386_ok : cell1386.linearCheck = true ∨ cell1386.check = true :=
  Or.inl (by decide +kernel)

def cell1387 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 37, 42], ![6, 126, 390, 450, 510], 6544985/10^8, 308213013/10^8⟩
theorem cell1387_ok : cell1387.linearCheck = true ∨ cell1387.check = true :=
  Or.inl (by decide +kernel)

def cell1388 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 37, 43], ![6, 126, 390, 450, 522], 6544985/10^8, 310432491/10^8⟩
theorem cell1388_ok : cell1388.linearCheck = true ∨ cell1388.check = true :=
  Or.inl (by decide +kernel)

def cell1389 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 37, 44], ![6, 126, 390, 450, 534], 6544985/10^8, 311495894/10^8⟩
theorem cell1389_ok : cell1389.linearCheck = true ∨ cell1389.check = true :=
  Or.inl (by decide +kernel)

def cell1390 : QuadraticCell :=
  ⟨48, ![0, 10, 32, 37, 45], ![6, 126, 390, 450, 546], 6544985/10^8, 311396897/10^8⟩
theorem cell1390_ok : cell1390.linearCheck = true ∨ cell1390.check = true :=
  Or.inl (by decide +kernel)

def cell1391 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 33, 42], ![6, 126, 402, 402, 510], 6544985/10^8, 275134375/10^8⟩
theorem cell1391_ok : cell1391.linearCheck = true ∨ cell1391.check = true :=
  Or.inr (by decide +kernel)

def cell1392 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 33, 43], ![6, 126, 402, 402, 522], 6544985/10^8, 276420345/10^8⟩
theorem cell1392_ok : cell1392.linearCheck = true ∨ cell1392.check = true :=
  Or.inr (by decide +kernel)

def cell1393 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 33, 44], ![6, 126, 402, 402, 534], 6544985/10^8, 276613963/10^8⟩
theorem cell1393_ok : cell1393.linearCheck = true ∨ cell1393.check = true :=
  Or.inr (by decide +kernel)

def cell1394 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 33, 45], ![6, 126, 402, 402, 546], 6544985/10^8, 275714208/10^8⟩
theorem cell1394_ok : cell1394.linearCheck = true ∨ cell1394.check = true :=
  Or.inr (by decide +kernel)

def cell1395 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 40], ![6, 126, 402, 414, 486], 6544985/10^8, 281356275/10^8⟩
theorem cell1395_ok : cell1395.linearCheck = true ∨ cell1395.check = true :=
  Or.inl (by decide +kernel)

def cell1396 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 41], ![6, 126, 402, 414, 498], 6544985/10^8, 285020816/10^8⟩
theorem cell1396_ok : cell1396.linearCheck = true ∨ cell1396.check = true :=
  Or.inl (by decide +kernel)

def cell1397 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 42], ![6, 126, 402, 414, 510], 6544985/10^8, 287588806/10^8⟩
theorem cell1397_ok : cell1397.linearCheck = true ∨ cell1397.check = true :=
  Or.inl (by decide +kernel)

def cell1398 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 43], ![6, 126, 402, 414, 522], 6544985/10^8, 289045948/10^8⟩
theorem cell1398_ok : cell1398.linearCheck = true ∨ cell1398.check = true :=
  Or.inl (by decide +kernel)

def cell1399 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 44], ![6, 126, 402, 414, 534], 6544985/10^8, 289384186/10^8⟩
theorem cell1399_ok : cell1399.linearCheck = true ∨ cell1399.check = true :=
  Or.inl (by decide +kernel)

def cell1400 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 45], ![6, 126, 402, 414, 546], 6544985/10^8, 288601652/10^8⟩
theorem cell1400_ok : cell1400.linearCheck = true ∨ cell1400.check = true :=
  Or.inl (by decide +kernel)

def cell1401 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 46], ![6, 126, 402, 414, 558], 6544985/10^8, 286702666/10^8⟩
theorem cell1401_ok : cell1401.linearCheck = true ∨ cell1401.check = true :=
  Or.inl (by decide +kernel)

def cell1402 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 34, 47], ![6, 126, 402, 414, 570], 6544985/10^8, 283697753/10^8⟩
theorem cell1402_ok : cell1402.linearCheck = true ∨ cell1402.check = true :=
  Or.inl (by decide +kernel)

def cell1403 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 40], ![6, 126, 402, 426, 486], 6544985/10^8, 292756908/10^8⟩
theorem cell1403_ok : cell1403.linearCheck = true ∨ cell1403.check = true :=
  Or.inl (by decide +kernel)

def cell1404 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 41], ![6, 126, 402, 426, 498], 6544985/10^8, 296688550/10^8⟩
theorem cell1404_ok : cell1404.linearCheck = true ∨ cell1404.check = true :=
  Or.inl (by decide +kernel)

def cell1405 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 42], ![6, 126, 402, 426, 510], 6544985/10^8, 299504378/10^8⟩
theorem cell1405_ok : cell1405.linearCheck = true ∨ cell1405.check = true :=
  Or.inl (by decide +kernel)

def cell1406 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 43], ![6, 126, 402, 426, 522], 6544985/10^8, 301188005/10^8⟩
theorem cell1406_ok : cell1406.linearCheck = true ∨ cell1406.check = true :=
  Or.inl (by decide +kernel)

def cell1407 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 44], ![6, 126, 402, 426, 534], 6544985/10^8, 301729709/10^8⟩
theorem cell1407_ok : cell1407.linearCheck = true ∨ cell1407.check = true :=
  Or.inl (by decide +kernel)

def cell1408 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 45], ![6, 126, 402, 426, 546], 6544985/10^8, 301126375/10^8⟩
theorem cell1408_ok : cell1408.linearCheck = true ∨ cell1408.check = true :=
  Or.inl (by decide +kernel)

def cell1409 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 46], ![6, 126, 402, 426, 558], 6544985/10^8, 299381471/10^8⟩
theorem cell1409_ok : cell1409.linearCheck = true ∨ cell1409.check = true :=
  Or.inl (by decide +kernel)

def cell1410 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 35, 47], ![6, 126, 402, 426, 570], 6544985/10^8, 296505079/10^8⟩
theorem cell1410_ok : cell1410.linearCheck = true ∨ cell1410.check = true :=
  Or.inl (by decide +kernel)

def cell1411 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 36, 42], ![6, 126, 402, 438, 510], 6544985/10^8, 310750516/10^8⟩
theorem cell1411_ok : cell1411.linearCheck = true ∨ cell1411.check = true :=
  Or.inl (by decide +kernel)

def cell1412 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 36, 43], ![6, 126, 402, 438, 522], 6544985/10^8, 312706806/10^8⟩
theorem cell1412_ok : cell1412.linearCheck = true ∨ cell1412.check = true :=
  Or.inl (by decide +kernel)

def cell1413 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 36, 44], ![6, 126, 402, 438, 534], 6544985/10^8, 313501599/10^8⟩
theorem cell1413_ok : cell1413.linearCheck = true ∨ cell1413.check = true :=
  Or.inl (by decide +kernel)

def cell1414 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 36, 45], ![6, 126, 402, 438, 546], 6544985/10^8, 313130141/10^8⟩
theorem cell1414_ok : cell1414.linearCheck = true ∨ cell1414.check = true :=
  Or.inl (by decide +kernel)

def cell1415 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 37, 42], ![6, 126, 402, 450, 510], 6544985/10^8, 321214765/10^8⟩
theorem cell1415_ok : cell1415.linearCheck = true ∨ cell1415.check = true :=
  Or.inl (by decide +kernel)

def cell1416 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 37, 43], ![6, 126, 402, 450, 522], 6544985/10^8, 323481939/10^8⟩
theorem cell1416_ok : cell1416.linearCheck = true ∨ cell1416.check = true :=
  Or.inl (by decide +kernel)

def cell1417 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 37, 44], ![6, 126, 402, 450, 534], 6544985/10^8, 324571398/10^8⟩
theorem cell1417_ok : cell1417.linearCheck = true ∨ cell1417.check = true :=
  Or.inl (by decide +kernel)

def cell1418 : QuadraticCell :=
  ⟨48, ![0, 10, 33, 37, 45], ![6, 126, 402, 450, 546], 6544985/10^8, 324476390/10^8⟩
theorem cell1418_ok : cell1418.linearCheck = true ∨ cell1418.check = true :=
  Or.inl (by decide +kernel)

def cell1419 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 40], ![6, 126, 414, 414, 486], 6544985/10^8, 293483443/10^8⟩
theorem cell1419_ok : cell1419.linearCheck = true ∨ cell1419.check = true :=
  Or.inl (by decide +kernel)

def cell1420 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 41], ![6, 126, 414, 414, 498], 6544985/10^8, 297348895/10^8⟩
theorem cell1420_ok : cell1420.linearCheck = true ∨ cell1420.check = true :=
  Or.inl (by decide +kernel)

def cell1421 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 42], ![6, 126, 414, 414, 510], 6544985/10^8, 300096523/10^8⟩
theorem cell1421_ok : cell1421.linearCheck = true ∨ cell1421.check = true :=
  Or.inl (by decide +kernel)

def cell1422 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 43], ![6, 126, 414, 414, 522], 6544985/10^8, 301710323/10^8⟩
theorem cell1422_ok : cell1422.linearCheck = true ∨ cell1422.check = true :=
  Or.inl (by decide +kernel)

def cell1423 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 44], ![6, 126, 414, 414, 534], 6544985/10^8, 302180964/10^8⟩
theorem cell1423_ok : cell1423.linearCheck = true ∨ cell1423.check = true :=
  Or.inl (by decide +kernel)

def cell1424 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 45], ![6, 126, 414, 414, 546], 6544985/10^8, 301505736/10^8⟩
theorem cell1424_ok : cell1424.linearCheck = true ∨ cell1424.check = true :=
  Or.inl (by decide +kernel)

def cell1425 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 46], ![6, 126, 414, 414, 558], 6544985/10^8, 299688527/10^8⟩
theorem cell1425_ok : cell1425.linearCheck = true ∨ cell1425.check = true :=
  Or.inl (by decide +kernel)

def cell1426 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 34, 47], ![6, 126, 414, 414, 570], 6544985/10^8, 296739857/10^8⟩
theorem cell1426_ok : cell1426.linearCheck = true ∨ cell1426.check = true :=
  Or.inl (by decide +kernel)

def cell1427 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 40], ![6, 126, 414, 426, 486], 6544985/10^8, 304986989/10^8⟩
theorem cell1427_ok : cell1427.linearCheck = true ∨ cell1427.check = true :=
  Or.inl (by decide +kernel)

def cell1428 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 41], ![6, 126, 414, 426, 498], 6544985/10^8, 309100102/10^8⟩
theorem cell1428_ok : cell1428.linearCheck = true ∨ cell1428.check = true :=
  Or.inl (by decide +kernel)

def cell1429 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 42], ![6, 126, 414, 426, 510], 6544985/10^8, 312078119/10^8⟩
theorem cell1429_ok : cell1429.linearCheck = true ∨ cell1429.check = true :=
  Or.inl (by decide +kernel)

def cell1430 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 43], ![6, 126, 414, 426, 522], 6544985/10^8, 313902932/10^8⟩
theorem cell1430_ok : cell1430.linearCheck = true ∨ cell1430.check = true :=
  Or.inl (by decide +kernel)

def cell1431 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 44], ![6, 126, 414, 426, 534], 6544985/10^8, 314563544/10^8⟩
theorem cell1431_ok : cell1431.linearCheck = true ∨ cell1431.check = true :=
  Or.inl (by decide +kernel)

def cell1432 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 45], ![6, 126, 414, 426, 546], 6544985/10^8, 314055992/10^8⟩
theorem cell1432_ok : cell1432.linearCheck = true ∨ cell1432.check = true :=
  Or.inl (by decide +kernel)

def cell1433 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 46], ![6, 126, 414, 426, 558], 6544985/10^8, 312383319/10^8⟩
theorem cell1433_ok : cell1433.linearCheck = true ∨ cell1433.check = true :=
  Or.inl (by decide +kernel)

def cell1434 : QuadraticCell :=
  ⟨48, ![0, 10, 34, 35, 47], ![6, 126, 414, 426, 570], 6544985/10^8, 309555597/10^8⟩
theorem cell1434_ok : cell1434.linearCheck = true ∨ cell1434.check = true :=
  Or.inl (by decide +kernel)

def cell1435 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 40], ![6, 126, 426, 426, 486], 6544985/10^8, 316613014/10^8⟩
theorem cell1435_ok : cell1435.linearCheck = true ∨ cell1435.check = true :=
  Or.inl (by decide +kernel)

def cell1436 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 41], ![6, 126, 426, 426, 498], 6544985/10^8, 320954181/10^8⟩
theorem cell1436_ok : cell1436.linearCheck = true ∨ cell1436.check = true :=
  Or.inl (by decide +kernel)

def cell1437 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 42], ![6, 126, 426, 426, 510], 6544985/10^8, 324144701/10^8⟩
theorem cell1437_ok : cell1437.linearCheck = true ∨ cell1437.check = true :=
  Or.inl (by decide +kernel)

def cell1438 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 43], ![6, 126, 426, 426, 522], 6544985/10^8, 326164358/10^8⟩
theorem cell1438_ok : cell1438.linearCheck = true ∨ cell1438.check = true :=
  Or.inl (by decide +kernel)

def cell1439 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 44], ![6, 126, 426, 426, 534], 6544985/10^8, 327000485/10^8⟩
theorem cell1439_ok : cell1439.linearCheck = true ∨ cell1439.check = true :=
  Or.inl (by decide +kernel)

def cell1440 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 45], ![6, 126, 426, 426, 546], 6544985/10^8, 326647868/10^8⟩
theorem cell1440_ok : cell1440.linearCheck = true ∨ cell1440.check = true :=
  Or.inl (by decide +kernel)

def cell1441 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 46], ![6, 126, 426, 426, 558], 6544985/10^8, 325108702/10^8⟩
theorem cell1441_ok : cell1441.linearCheck = true ∨ cell1441.check = true :=
  Or.inl (by decide +kernel)

def cell1442 : QuadraticCell :=
  ⟨48, ![0, 10, 35, 35, 47], ![6, 126, 426, 426, 570], 6544985/10^8, 322392614/10^8⟩
theorem cell1442_ok : cell1442.linearCheck = true ∨ cell1442.check = true :=
  Or.inl (by decide +kernel)

def cell1443 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 14, 24], ![6, 138, 150, 174, 294], 6544985/10^8, 301987111/10^8⟩
theorem cell1443_ok : cell1443.linearCheck = true ∨ cell1443.check = true :=
  Or.inl (by decide +kernel)

def cell1444 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 14, 25], ![6, 138, 150, 174, 306], 6544985/10^8, 289769827/10^8⟩
theorem cell1444_ok : cell1444.linearCheck = true ∨ cell1444.check = true :=
  Or.inl (by decide +kernel)

def cell1445 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 15, 24], ![6, 138, 150, 186, 294], 6544985/10^8, 294586527/10^8⟩
theorem cell1445_ok : cell1445.linearCheck = true ∨ cell1445.check = true :=
  Or.inl (by decide +kernel)

def cell1446 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 15, 25], ![6, 138, 150, 186, 306], 6544985/10^8, 282205828/10^8⟩
theorem cell1446_ok : cell1446.linearCheck = true ∨ cell1446.check = true :=
  Or.inl (by decide +kernel)

def cell1447 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 16, 24], ![6, 138, 150, 198, 294], 6544985/10^8, 286190614/10^8⟩
theorem cell1447_ok : cell1447.linearCheck = true ∨ cell1447.check = true :=
  Or.inl (by decide +kernel)

def cell1448 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 16, 25], ![6, 138, 150, 198, 306], 6544985/10^8, 273669382/10^8⟩
theorem cell1448_ok : cell1448.linearCheck = true ∨ cell1448.check = true :=
  Or.inr (by decide +kernel)

def cell1449 : QuadraticCell :=
  ⟨48, ![0, 11, 12, 17, 24], ![6, 138, 150, 210, 294], 6544985/10^8, 276859501/10^8⟩
theorem cell1449_ok : cell1449.linearCheck = true ∨ cell1449.check = true :=
  Or.inr (by decide +kernel)

def cell1450 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 14, 24], ![6, 138, 162, 174, 294], 6544985/10^8, 297661673/10^8⟩
theorem cell1450_ok : cell1450.linearCheck = true ∨ cell1450.check = true :=
  Or.inl (by decide +kernel)

def cell1451 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 14, 25], ![6, 138, 162, 174, 306], 6544985/10^8, 285259196/10^8⟩
theorem cell1451_ok : cell1451.linearCheck = true ∨ cell1451.check = true :=
  Or.inl (by decide +kernel)

def cell1452 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 15, 24], ![6, 138, 162, 186, 294], 6544985/10^8, 290719837/10^8⟩
theorem cell1452_ok : cell1452.linearCheck = true ∨ cell1452.check = true :=
  Or.inl (by decide +kernel)

def cell1453 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 15, 25], ![6, 138, 162, 186, 306], 6544985/10^8, 278167091/10^8⟩
theorem cell1453_ok : cell1453.linearCheck = true ∨ cell1453.check = true :=
  Or.inl (by decide +kernel)

def cell1454 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 16, 24], ![6, 138, 162, 198, 294], 6544985/10^8, 282768502/10^8⟩
theorem cell1454_ok : cell1454.linearCheck = true ∨ cell1454.check = true :=
  Or.inl (by decide +kernel)

def cell1455 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 16, 25], ![6, 138, 162, 198, 306], 6544985/10^8, 270088669/10^8⟩
theorem cell1455_ok : cell1455.linearCheck = true ∨ cell1455.check = true :=
  Or.inr (by decide +kernel)

def cell1456 : QuadraticCell :=
  ⟨48, ![0, 11, 13, 17, 24], ![6, 138, 162, 210, 294], 6544985/10^8, 273862192/10^8⟩
theorem cell1456_ok : cell1456.linearCheck = true ∨ cell1456.check = true :=
  Or.inr (by decide +kernel)

def cell1457 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 14, 24], ![6, 138, 174, 174, 294], 6544985/10^8, 292242477/10^8⟩
theorem cell1457_ok : cell1457.linearCheck = true ∨ cell1457.check = true :=
  Or.inl (by decide +kernel)

def cell1458 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 14, 25], ![6, 138, 174, 174, 306], 6544985/10^8, 279679584/10^8⟩
theorem cell1458_ok : cell1458.linearCheck = true ∨ cell1458.check = true :=
  Or.inl (by decide +kernel)

def cell1459 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 15, 24], ![6, 138, 174, 186, 294], 6544985/10^8, 285763006/10^8⟩
theorem cell1459_ok : cell1459.linearCheck = true ∨ cell1459.check = true :=
  Or.inl (by decide +kernel)

def cell1460 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 15, 25], ![6, 138, 174, 186, 306], 6544985/10^8, 273064222/10^8⟩
theorem cell1460_ok : cell1460.linearCheck = true ∨ cell1460.check = true :=
  Or.inr (by decide +kernel)

def cell1461 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 16, 22], ![6, 138, 174, 198, 270], 6544985/10^8, 304369514/10^8⟩
theorem cell1461_ok : cell1461.linearCheck = true ∨ cell1461.check = true :=
  Or.inl (by decide +kernel)

def cell1462 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 16, 23], ![6, 138, 174, 198, 282], 6544985/10^8, 291316298/10^8⟩
theorem cell1462_ok : cell1462.linearCheck = true ∨ cell1462.check = true :=
  Or.inl (by decide +kernel)

def cell1463 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 16, 24], ![6, 138, 174, 198, 294], 6544985/10^8, 278264339/10^8⟩
theorem cell1463_ok : cell1463.linearCheck = true ∨ cell1463.check = true :=
  Or.inl (by decide +kernel)

def cell1464 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 16, 29], ![6, 138, 174, 198, 354], 6544985/10^8, 222513309/10^8⟩
theorem cell1464_ok : cell1464.linearCheck = true ∨ cell1464.check = true :=
  Or.inr (by decide +kernel)

def cell1465 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 17, 22], ![6, 138, 174, 210, 270], 6544985/10^8, 295887032/10^8⟩
theorem cell1465_ok : cell1465.linearCheck = true ∨ cell1465.check = true :=
  Or.inl (by decide +kernel)

def cell1466 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 17, 23], ![6, 138, 174, 210, 282], 6544985/10^8, 282870104/10^8⟩
theorem cell1466_ok : cell1466.linearCheck = true ∨ cell1466.check = true :=
  Or.inl (by decide +kernel)

def cell1467 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 17, 24], ![6, 138, 174, 210, 294], 6544985/10^8, 269795616/10^8⟩
theorem cell1467_ok : cell1467.linearCheck = true ∨ cell1467.check = true :=
  Or.inr (by decide +kernel)

def cell1468 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 17, 28], ![6, 138, 174, 210, 342], 6544985/10^8, 222069316/10^8⟩
theorem cell1468_ok : cell1468.linearCheck = true ∨ cell1468.check = true :=
  Or.inr (by decide +kernel)

def cell1469 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 17, 29], ![6, 138, 174, 210, 354], 6544985/10^8, 212852295/10^8⟩
theorem cell1469_ok : cell1469.linearCheck = true ∨ cell1469.check = true :=
  Or.inr (by decide +kernel)

def cell1470 : QuadraticCell :=
  ⟨48, ![0, 11, 14, 19, 27], ![6, 138, 174, 234, 330], 6544985/10^8, 212351651/10^8⟩
theorem cell1470_ok : cell1470.linearCheck = true ∨ cell1470.check = true :=
  Or.inr (by decide +kernel)

def cell1471 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 15, 24], ![6, 138, 186, 186, 294], 6544985/10^8, 279745475/10^8⟩
theorem cell1471_ok : cell1471.linearCheck = true ∨ cell1471.check = true :=
  Or.inl (by decide +kernel)

def cell1472 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 16, 22], ![6, 138, 186, 198, 270], 6544985/10^8, 298789316/10^8⟩
theorem cell1472_ok : cell1472.linearCheck = true ∨ cell1472.check = true :=
  Or.inl (by decide +kernel)

def cell1473 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 16, 23], ![6, 138, 186, 198, 282], 6544985/10^8, 285780585/10^8⟩
theorem cell1473_ok : cell1473.linearCheck = true ∨ cell1473.check = true :=
  Or.inl (by decide +kernel)

def cell1474 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 16, 24], ![6, 138, 186, 198, 294], 6544985/10^8, 272703788/10^8⟩
theorem cell1474_ok : cell1474.linearCheck = true ∨ cell1474.check = true :=
  Or.inr (by decide +kernel)

def cell1475 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 16, 29], ![6, 138, 186, 198, 354], 6544985/10^8, 215519109/10^8⟩
theorem cell1475_ok : cell1475.linearCheck = true ∨ cell1475.check = true :=
  Or.inr (by decide +kernel)

def cell1476 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 17, 22], ![6, 138, 186, 210, 270], 6544985/10^8, 290712805/10^8⟩
theorem cell1476_ok : cell1476.linearCheck = true ∨ cell1476.check = true :=
  Or.inl (by decide +kernel)

def cell1477 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 17, 23], ![6, 138, 186, 210, 282], 6544985/10^8, 277761405/10^8⟩
theorem cell1477_ok : cell1477.linearCheck = true ∨ cell1477.check = true :=
  Or.inl (by decide +kernel)

def cell1478 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 17, 28], ![6, 138, 186, 210, 342], 6544985/10^8, 216032889/10^8⟩
theorem cell1478_ok : cell1478.linearCheck = true ∨ cell1478.check = true :=
  Or.inr (by decide +kernel)

def cell1479 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 17, 29], ![6, 138, 186, 210, 354], 6544985/10^8, 206332155/10^8⟩
theorem cell1479_ok : cell1479.linearCheck = true ∨ cell1479.check = true :=
  Or.inl (by decide +kernel)

def cell1480 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 18, 27], ![6, 138, 186, 222, 330], 6544985/10^8, 217736863/10^8⟩
theorem cell1480_ok : cell1480.linearCheck = true ∨ cell1480.check = true :=
  Or.inr (by decide +kernel)

def cell1481 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 19, 26], ![6, 138, 186, 234, 318], 6544985/10^8, 219990554/10^8⟩
theorem cell1481_ok : cell1481.linearCheck = true ∨ cell1481.check = true :=
  Or.inr (by decide +kernel)

def cell1482 : QuadraticCell :=
  ⟨48, ![0, 11, 15, 19, 27], ![6, 138, 186, 234, 330], 6544985/10^8, 207619445/10^8⟩
theorem cell1482_ok : cell1482.linearCheck = true ∨ cell1482.check = true :=
  Or.inl (by decide +kernel)

def cell1483 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 16, 22], ![6, 138, 198, 198, 270], 6544985/10^8, 292143222/10^8⟩
theorem cell1483_ok : cell1483.linearCheck = true ∨ cell1483.check = true :=
  Or.inl (by decide +kernel)

def cell1484 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 16, 23], ![6, 138, 198, 198, 282], 6544985/10^8, 279197906/10^8⟩
theorem cell1484_ok : cell1484.linearCheck = true ∨ cell1484.check = true :=
  Or.inl (by decide +kernel)

def cell1485 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 16, 28], ![6, 138, 198, 198, 342], 6544985/10^8, 217398161/10^8⟩
theorem cell1485_ok : cell1485.linearCheck = true ∨ cell1485.check = true :=
  Or.inr (by decide +kernel)

def cell1486 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 16, 29], ![6, 138, 198, 198, 354], 6544985/10^8, 207653660/10^8⟩
theorem cell1486_ok : cell1486.linearCheck = true ∨ cell1486.check = true :=
  Or.inl (by decide +kernel)

def cell1487 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 17, 22], ![6, 138, 198, 210, 270], 6544985/10^8, 284474637/10^8⟩
theorem cell1487_ok : cell1487.linearCheck = true ∨ cell1487.check = true :=
  Or.inl (by decide +kernel)

def cell1488 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 17, 23], ![6, 138, 198, 210, 282], 6544985/10^8, 271609285/10^8⟩
theorem cell1488_ok : cell1488.linearCheck = true ∨ cell1488.check = true :=
  Or.inr (by decide +kernel)

def cell1489 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 17, 27], ![6, 138, 198, 210, 330], 6544985/10^8, 220481687/10^8⟩
theorem cell1489_ok : cell1489.linearCheck = true ∨ cell1489.check = true :=
  Or.inr (by decide +kernel)

def cell1490 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 17, 28], ![6, 138, 198, 210, 342], 6544985/10^8, 209106935/10^8⟩
theorem cell1490_ok : cell1490.linearCheck = true ∨ cell1490.check = true :=
  Or.inl (by decide +kernel)

def cell1491 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 17, 29], ![6, 138, 198, 210, 354], 6544985/10^8, 198956760/10^8⟩
theorem cell1491_ok : cell1491.linearCheck = true ∨ cell1491.check = true :=
  Or.inl (by decide +kernel)

def cell1492 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 18, 27], ![6, 138, 198, 222, 330], 6544985/10^8, 211649209/10^8⟩
theorem cell1492_ok : cell1492.linearCheck = true ∨ cell1492.check = true :=
  Or.inl (by decide +kernel)

def cell1493 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 19, 26], ![6, 138, 198, 234, 318], 6544985/10^8, 214600513/10^8⟩
theorem cell1493_ok : cell1493.linearCheck = true ∨ cell1493.check = true :=
  Or.inr (by decide +kernel)

def cell1494 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 19, 27], ![6, 138, 198, 234, 330], 6544985/10^8, 202009992/10^8⟩
theorem cell1494_ok : cell1494.linearCheck = true ∨ cell1494.check = true :=
  Or.inl (by decide +kernel)

def cell1495 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 20, 26], ![6, 138, 198, 246, 318], 6544985/10^8, 204341306/10^8⟩
theorem cell1495_ok : cell1495.linearCheck = true ∨ cell1495.check = true :=
  Or.inl (by decide +kernel)

def cell1496 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 20, 27], ![6, 138, 198, 246, 330], 6544985/10^8, 191620322/10^8⟩
theorem cell1496_ok : cell1496.linearCheck = true ∨ cell1496.check = true :=
  Or.inl (by decide +kernel)

def cell1497 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 21, 26], ![6, 138, 198, 258, 318], 6544985/10^8, 193368409/10^8⟩
theorem cell1497_ok : cell1497.linearCheck = true ∨ cell1497.check = true :=
  Or.inl (by decide +kernel)

def cell1498 : QuadraticCell :=
  ⟨48, ![0, 11, 16, 21, 27], ![6, 138, 198, 258, 330], 6544985/10^8, 180544442/10^8⟩
theorem cell1498_ok : cell1498.linearCheck = true ∨ cell1498.check = true :=
  Or.inl (by decide +kernel)

def cell1499 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 17, 22], ![6, 138, 210, 210, 270], 6544985/10^8, 277211439/10^8⟩
theorem cell1499_ok : cell1499.linearCheck = true ∨ cell1499.check = true :=
  Or.inr (by decide +kernel)

def cell1500 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 17, 27], ![6, 138, 210, 210, 330], 6544985/10^8, 213010476/10^8⟩
theorem cell1500_ok : cell1500.linearCheck = true ∨ cell1500.check = true :=
  Or.inr (by decide +kernel)

def cell1501 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 17, 28], ![6, 138, 210, 210, 342], 6544985/10^8, 201324776/10^8⟩
theorem cell1501_ok : cell1501.linearCheck = true ∨ cell1501.check = true :=
  Or.inl (by decide +kernel)

def cell1502 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 17, 29], ![6, 138, 210, 210, 354], 6544985/10^8, 190760971/10^8⟩
theorem cell1502_ok : cell1502.linearCheck = true ∨ cell1502.check = true :=
  Or.inl (by decide +kernel)

def cell1503 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 18, 26], ![6, 138, 210, 222, 318], 6544985/10^8, 217310448/10^8⟩
theorem cell1503_ok : cell1503.linearCheck = true ∨ cell1503.check = true :=
  Or.inr (by decide +kernel)

def cell1504 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 18, 27], ![6, 138, 210, 222, 330], 6544985/10^8, 204685012/10^8⟩
theorem cell1504_ok : cell1504.linearCheck = true ∨ cell1504.check = true :=
  Or.inl (by decide +kernel)

def cell1505 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 19, 26], ![6, 138, 210, 234, 318], 6544985/10^8, 208316880/10^8⟩
theorem cell1505_ok : cell1505.linearCheck = true ∨ cell1505.check = true :=
  Or.inl (by decide +kernel)

def cell1506 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 19, 27], ![6, 138, 210, 234, 330], 6544985/10^8, 195548328/10^8⟩
theorem cell1506_ok : cell1506.linearCheck = true ∨ cell1506.check = true :=
  Or.inl (by decide +kernel)

def cell1507 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 20, 26], ![6, 138, 210, 246, 318], 6544985/10^8, 198529768/10^8⟩
theorem cell1507_ok : cell1507.linearCheck = true ∨ cell1507.check = true :=
  Or.inl (by decide +kernel)

def cell1508 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 20, 27], ![6, 138, 210, 246, 330], 6544985/10^8, 185649175/10^8⟩
theorem cell1508_ok : cell1508.linearCheck = true ∨ cell1508.check = true :=
  Or.inl (by decide +kernel)

def cell1509 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 21, 26], ![6, 138, 210, 258, 318], 6544985/10^8, 188006381/10^8⟩
theorem cell1509_ok : cell1509.linearCheck = true ∨ cell1509.check = true :=
  Or.inl (by decide +kernel)

def cell1510 : QuadraticCell :=
  ⟨48, ![0, 11, 17, 21, 27], ![6, 138, 210, 258, 330], 6544985/10^8, 175042631/10^8⟩
theorem cell1510_ok : cell1510.linearCheck = true ∨ cell1510.check = true :=
  Or.inl (by decide +kernel)

def cell1511 : QuadraticCell :=
  ⟨48, ![0, 11, 18, 18, 26], ![6, 138, 222, 222, 318], 6544985/10^8, 209660609/10^8⟩
theorem cell1511_ok : cell1511.linearCheck = true ∨ cell1511.check = true :=
  Or.inl (by decide +kernel)

def cell1512 : QuadraticCell :=
  ⟨48, ![0, 11, 18, 18, 27], ![6, 138, 222, 222, 330], 6544985/10^8, 196877248/10^8⟩
theorem cell1512_ok : cell1512.linearCheck = true ∨ cell1512.check = true :=
  Or.inl (by decide +kernel)

def cell1513 : QuadraticCell :=
  ⟨48, ![0, 11, 18, 19, 26], ![6, 138, 222, 234, 318], 6544985/10^8, 201168936/10^8⟩
theorem cell1513_ok : cell1513.linearCheck = true ∨ cell1513.check = true :=
  Or.inl (by decide +kernel)

def cell1514 : QuadraticCell :=
  ⟨48, ![0, 11, 18, 19, 27], ![6, 138, 222, 234, 330], 6544985/10^8, 188263441/10^8⟩
theorem cell1514_ok : cell1514.linearCheck = true ∨ cell1514.check = true :=
  Or.inl (by decide +kernel)

def cell1515 : QuadraticCell :=
  ⟨48, ![0, 11, 19, 19, 26], ![6, 138, 234, 234, 318], 6544985/10^8, 193190362/10^8⟩
theorem cell1515_ok : cell1515.linearCheck = true ∨ cell1515.check = true :=
  Or.inl (by decide +kernel)

def cell1516 : QuadraticCell :=
  ⟨48, ![0, 11, 19, 19, 27], ![6, 138, 234, 234, 330], 6544985/10^8, 180188238/10^8⟩
theorem cell1516_ok : cell1516.linearCheck = true ∨ cell1516.check = true :=
  Or.inl (by decide +kernel)

def cell1517 : QuadraticCell :=
  ⟨48, ![0, 11, 28, 32, 40], ![6, 138, 342, 390, 486], 6544985/10^8, 181637324/10^8⟩
theorem cell1517_ok : cell1517.linearCheck = true ∨ cell1517.check = true :=
  Or.inl (by decide +kernel)

def cell1518 : QuadraticCell :=
  ⟨48, ![0, 11, 28, 32, 41], ![6, 138, 342, 390, 498], 6544985/10^8, 184420536/10^8⟩
theorem cell1518_ok : cell1518.linearCheck = true ∨ cell1518.check = true :=
  Or.inl (by decide +kernel)

def cell1519 : QuadraticCell :=
  ⟨48, ![0, 11, 28, 33, 40], ![6, 138, 342, 402, 486], 6544985/10^8, 194000759/10^8⟩
theorem cell1519_ok : cell1519.linearCheck = true ∨ cell1519.check = true :=
  Or.inl (by decide +kernel)

def cell1520 : QuadraticCell :=
  ⟨48, ![0, 11, 28, 33, 41], ![6, 138, 342, 402, 498], 6544985/10^8, 197043685/10^8⟩
theorem cell1520_ok : cell1520.linearCheck = true ∨ cell1520.check = true :=
  Or.inl (by decide +kernel)

def cell1521 : QuadraticCell :=
  ⟨48, ![0, 11, 29, 32, 40], ![6, 138, 354, 390, 486], 6544985/10^8, 194522118/10^8⟩
theorem cell1521_ok : cell1521.linearCheck = true ∨ cell1521.check = true :=
  Or.inl (by decide +kernel)

def cell1522 : QuadraticCell :=
  ⟨48, ![0, 11, 29, 32, 41], ![6, 138, 354, 390, 498], 6544985/10^8, 197123491/10^8⟩
theorem cell1522_ok : cell1522.linearCheck = true ∨ cell1522.check = true :=
  Or.inl (by decide +kernel)

def cell1523 : QuadraticCell :=
  ⟨48, ![0, 11, 29, 33, 40], ![6, 138, 354, 402, 486], 6544985/10^8, 206831792/10^8⟩
theorem cell1523_ok : cell1523.linearCheck = true ∨ cell1523.check = true :=
  Or.inl (by decide +kernel)

def cell1524 : QuadraticCell :=
  ⟨48, ![0, 11, 29, 33, 41], ![6, 138, 354, 402, 498], 6544985/10^8, 209688601/10^8⟩
theorem cell1524_ok : cell1524.linearCheck = true ∨ cell1524.check = true :=
  Or.inl (by decide +kernel)

def cell1525 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 38], ![6, 138, 366, 366, 462], 6544985/10^8, 174960302/10^8⟩
theorem cell1525_ok : cell1525.linearCheck = true ∨ cell1525.check = true :=
  Or.inl (by decide +kernel)

def cell1526 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 39], ![6, 138, 366, 366, 474], 6544985/10^8, 178801004/10^8⟩
theorem cell1526_ok : cell1526.linearCheck = true ∨ cell1526.check = true :=
  Or.inl (by decide +kernel)

def cell1527 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 40], ![6, 138, 366, 366, 486], 6544985/10^8, 181880804/10^8⟩
theorem cell1527_ok : cell1527.linearCheck = true ∨ cell1527.check = true :=
  Or.inl (by decide +kernel)

def cell1528 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 41], ![6, 138, 366, 366, 498], 6544985/10^8, 184186277/10^8⟩
theorem cell1528_ok : cell1528.linearCheck = true ∨ cell1528.check = true :=
  Or.inl (by decide +kernel)

def cell1529 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 42], ![6, 138, 366, 366, 510], 6544985/10^8, 185707379/10^8⟩
theorem cell1529_ok : cell1529.linearCheck = true ∨ cell1529.check = true :=
  Or.inl (by decide +kernel)

def cell1530 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 43], ![6, 138, 366, 366, 522], 6544985/10^8, 186437493/10^8⟩
theorem cell1530_ok : cell1530.linearCheck = true ∨ cell1530.check = true :=
  Or.inl (by decide +kernel)

def cell1531 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 44], ![6, 138, 366, 366, 534], 6544985/10^8, 186373442/10^8⟩
theorem cell1531_ok : cell1531.linearCheck = true ∨ cell1531.check = true :=
  Or.inl (by decide +kernel)

def cell1532 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 30, 45], ![6, 138, 366, 366, 546], 6544985/10^8, 185515505/10^8⟩
theorem cell1532_ok : cell1532.linearCheck = true ∨ cell1532.check = true :=
  Or.inl (by decide +kernel)

def cell1533 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 31, 38], ![6, 138, 366, 378, 462], 6544985/10^8, 187627851/10^8⟩
theorem cell1533_ok : cell1533.linearCheck = true ∨ cell1533.check = true :=
  Or.inl (by decide +kernel)

def cell1534 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 31, 39], ![6, 138, 366, 378, 474], 6544985/10^8, 191661173/10^8⟩
theorem cell1534_ok : cell1534.linearCheck = true ∨ cell1534.check = true :=
  Or.inl (by decide +kernel)

def cell1535 : QuadraticCell :=
  ⟨48, ![0, 11, 30, 31, 40], ![6, 138, 366, 378, 486], 6544985/10^8, 194873778/10^8⟩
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
end Profiles48_1152_1536
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_1152_1536.all_physical
