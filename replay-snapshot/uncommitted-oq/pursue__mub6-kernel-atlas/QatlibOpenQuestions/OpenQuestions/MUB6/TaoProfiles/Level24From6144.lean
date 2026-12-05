module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_6144_6528

def cell6144 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 15, 18], ![60, 84, 228, 372, 444], 13089970/10^8, 115290968/10^8⟩
theorem cell6144_ok : cell6144.linearCheck = true ∨ cell6144.check = true :=
  Or.inl (by decide +kernel)

def cell6145 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 15, 19], ![60, 84, 228, 372, 468], 13089970/10^8, 141352039/10^8⟩
theorem cell6145_ok : cell6145.linearCheck = true ∨ cell6145.check = true :=
  Or.inl (by decide +kernel)

def cell6146 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 16, 18], ![60, 84, 228, 396, 444], 13089970/10^8, 135996511/10^8⟩
theorem cell6146_ok : cell6146.linearCheck = true ∨ cell6146.check = true :=
  Or.inl (by decide +kernel)

def cell6147 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 16, 19], ![60, 84, 228, 396, 468], 13089970/10^8, 161700976/10^8⟩
theorem cell6147_ok : cell6147.linearCheck = true ∨ cell6147.check = true :=
  Or.inl (by decide +kernel)

def cell6148 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 16, 20], ![60, 84, 228, 396, 492], 13089970/10^8, 185818787/10^8⟩
theorem cell6148_ok : cell6148.linearCheck = true ∨ cell6148.check = true :=
  Or.inr (by decide +kernel)

def cell6149 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 17, 18], ![60, 84, 228, 420, 444], 13089970/10^8, 160900485/10^8⟩
theorem cell6149_ok : cell6149.linearCheck = true ∨ cell6149.check = true :=
  Or.inl (by decide +kernel)

def cell6150 : QuadraticCell :=
  ⟨24, ![2, 3, 9, 17, 19], ![60, 84, 228, 420, 468], 13089970/10^8, 186337019/10^8⟩
theorem cell6150_ok : cell6150.linearCheck = true ∨ cell6150.check = true :=
  Or.inr (by decide +kernel)

def cell6151 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 10, 20], ![60, 84, 252, 252, 492], 13089970/10^8, 180029721/10^8⟩
theorem cell6151_ok : cell6151.linearCheck = true ∨ cell6151.check = true :=
  Or.inr (by decide +kernel)

def cell6152 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 11, 20], ![60, 84, 252, 276, 492], 13089970/10^8, 156813674/10^8⟩
theorem cell6152_ok : cell6152.linearCheck = true ∨ cell6152.check = true :=
  Or.inl (by decide +kernel)

def cell6153 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 11, 21], ![60, 84, 252, 276, 516], 13089970/10^8, 182917324/10^8⟩
theorem cell6153_ok : cell6153.linearCheck = true ∨ cell6153.check = true :=
  Or.inr (by decide +kernel)

def cell6154 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 16, 18], ![60, 84, 252, 396, 444], 13089970/10^8, 123300623/10^8⟩
theorem cell6154_ok : cell6154.linearCheck = true ∨ cell6154.check = true :=
  Or.inl (by decide +kernel)

def cell6155 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 16, 19], ![60, 84, 252, 396, 468], 13089970/10^8, 147957545/10^8⟩
theorem cell6155_ok : cell6155.linearCheck = true ∨ cell6155.check = true :=
  Or.inl (by decide +kernel)

def cell6156 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 16, 20], ![60, 84, 252, 396, 492], 13089970/10^8, 170565199/10^8⟩
theorem cell6156_ok : cell6156.linearCheck = true ∨ cell6156.check = true :=
  Or.inl (by decide +kernel)

def cell6157 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 16, 21], ![60, 84, 252, 396, 516], 13089970/10^8, 190566155/10^8⟩
theorem cell6157_ok : cell6157.linearCheck = true ∨ cell6157.check = true :=
  Or.inr (by decide +kernel)

def cell6158 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 17, 18], ![60, 84, 252, 420, 444], 13089970/10^8, 149144886/10^8⟩
theorem cell6158_ok : cell6158.linearCheck = true ∨ cell6158.check = true :=
  Or.inl (by decide +kernel)

def cell6159 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 17, 19], ![60, 84, 252, 420, 468], 13089970/10^8, 173530840/10^8⟩
theorem cell6159_ok : cell6159.linearCheck = true ∨ cell6159.check = true :=
  Or.inl (by decide +kernel)

def cell6160 : QuadraticCell :=
  ⟨24, ![2, 3, 10, 18, 18], ![60, 84, 252, 444, 444], 13089970/10^8, 175053183/10^8⟩
theorem cell6160_ok : cell6160.linearCheck = true ∨ cell6160.check = true :=
  Or.inl (by decide +kernel)

def cell6161 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 11, 20], ![60, 84, 276, 276, 492], 13089970/10^8, 134660027/10^8⟩
theorem cell6161_ok : cell6161.linearCheck = true ∨ cell6161.check = true :=
  Or.inl (by decide +kernel)

def cell6162 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 11, 21], ![60, 84, 276, 276, 516], 13089970/10^8, 160689694/10^8⟩
theorem cell6162_ok : cell6162.linearCheck = true ∨ cell6162.check = true :=
  Or.inl (by decide +kernel)

def cell6163 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 16, 18], ![60, 84, 276, 396, 444], 13089970/10^8, 122008124/10^8⟩
theorem cell6163_ok : cell6163.linearCheck = true ∨ cell6163.check = true :=
  Or.inl (by decide +kernel)

def cell6164 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 16, 19], ![60, 84, 276, 396, 468], 13089970/10^8, 144543731/10^8⟩
theorem cell6164_ok : cell6164.linearCheck = true ∨ cell6164.check = true :=
  Or.inl (by decide +kernel)

def cell6165 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 16, 20], ![60, 84, 276, 396, 492], 13089970/10^8, 164712413/10^8⟩
theorem cell6165_ok : cell6165.linearCheck = true ∨ cell6165.check = true :=
  Or.inl (by decide +kernel)

def cell6166 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 16, 21], ![60, 84, 276, 396, 516], 13089970/10^8, 182133983/10^8⟩
theorem cell6166_ok : cell6166.linearCheck = true ∨ cell6166.check = true :=
  Or.inr (by decide +kernel)

def cell6167 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 17, 18], ![60, 84, 276, 420, 444], 13089970/10^8, 148078140/10^8⟩
theorem cell6167_ok : cell6167.linearCheck = true ∨ cell6167.check = true :=
  Or.inl (by decide +kernel)

def cell6168 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 17, 19], ![60, 84, 276, 420, 468], 13089970/10^8, 170629445/10^8⟩
theorem cell6168_ok : cell6168.linearCheck = true ∨ cell6168.check = true :=
  Or.inl (by decide +kernel)

def cell6169 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 17, 20], ![60, 84, 276, 420, 492], 13089970/10^8, 190566155/10^8⟩
theorem cell6169_ok : cell6169.linearCheck = true ∨ cell6169.check = true :=
  Or.inr (by decide +kernel)

def cell6170 : QuadraticCell :=
  ⟨24, ![2, 3, 11, 18, 18], ![60, 84, 276, 444, 444], 13089970/10^8, 173129413/10^8⟩
theorem cell6170_ok : cell6170.linearCheck = true ∨ cell6170.check = true :=
  Or.inl (by decide +kernel)

def cell6171 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 14, 20], ![60, 84, 300, 348, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell6171_ok : cell6171.linearCheck = true ∨ cell6171.check = true :=
  Or.inl (by decide +kernel)

def cell6172 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 14, 21], ![60, 84, 300, 348, 516], 13089970/10^8, 141170560/10^8⟩
theorem cell6172_ok : cell6172.linearCheck = true ∨ cell6172.check = true :=
  Or.inl (by decide +kernel)

def cell6173 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 15, 20], ![60, 84, 300, 372, 492], 13089970/10^8, 144543731/10^8⟩
theorem cell6173_ok : cell6173.linearCheck = true ∨ cell6173.check = true :=
  Or.inl (by decide +kernel)

def cell6174 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 15, 21], ![60, 84, 300, 372, 516], 13089970/10^8, 160059282/10^8⟩
theorem cell6174_ok : cell6174.linearCheck = true ∨ cell6174.check = true :=
  Or.inl (by decide +kernel)

def cell6175 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 16, 16], ![60, 84, 300, 396, 396], 13089970/10^8, 86509448/10^8⟩
theorem cell6175_ok : cell6175.linearCheck = true ∨ cell6175.check = true :=
  Or.inl (by decide +kernel)

def cell6176 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 16, 17], ![60, 84, 300, 396, 420], 13089970/10^8, 110445950/10^8⟩
theorem cell6176_ok : cell6176.linearCheck = true ∨ cell6176.check = true :=
  Or.inl (by decide +kernel)

def cell6177 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 16, 18], ![60, 84, 300, 396, 444], 13089970/10^8, 132534803/10^8⟩
theorem cell6177_ok : cell6177.linearCheck = true ∨ cell6177.check = true :=
  Or.inl (by decide +kernel)

def cell6178 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 16, 19], ![60, 84, 300, 396, 468], 13089970/10^8, 152379855/10^8⟩
theorem cell6178_ok : cell6178.linearCheck = true ∨ cell6178.check = true :=
  Or.inl (by decide +kernel)

def cell6179 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 16, 20], ![60, 84, 300, 396, 492], 13089970/10^8, 169633209/10^8⟩
theorem cell6179_ok : cell6179.linearCheck = true ∨ cell6179.check = true :=
  Or.inl (by decide +kernel)

def cell6180 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 16, 21], ![60, 84, 300, 396, 516], 13089970/10^8, 183995302/10^8⟩
theorem cell6180_ok : cell6180.linearCheck = true ∨ cell6180.check = true :=
  Or.inr (by decide +kernel)

def cell6181 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 17, 17], ![60, 84, 300, 420, 420], 13089970/10^8, 135187640/10^8⟩
theorem cell6181_ok : cell6181.linearCheck = true ∨ cell6181.check = true :=
  Or.inl (by decide +kernel)

def cell6182 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 17, 18], ![60, 84, 300, 420, 444], 13089970/10^8, 157985408/10^8⟩
theorem cell6182_ok : cell6182.linearCheck = true ∨ cell6182.check = true :=
  Or.inl (by decide +kernel)

def cell6183 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 17, 19], ![60, 84, 300, 420, 468], 13089970/10^8, 178308439/10^8⟩
theorem cell6183_ok : cell6183.linearCheck = true ∨ cell6183.check = true :=
  Or.inl (by decide +kernel)

def cell6184 : QuadraticCell :=
  ⟨24, ![2, 3, 12, 18, 18], ![60, 84, 300, 444, 444], 13089970/10^8, 181675666/10^8⟩
theorem cell6184_ok : cell6184.linearCheck = true ∨ cell6184.check = true :=
  Or.inr (by decide +kernel)

def cell6185 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 14, 20], ![60, 84, 324, 348, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell6185_ok : cell6185.linearCheck = true ∨ cell6185.check = true :=
  Or.inl (by decide +kernel)

def cell6186 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 14, 21], ![60, 84, 324, 348, 516], 13089970/10^8, 149144886/10^8⟩
theorem cell6186_ok : cell6186.linearCheck = true ∨ cell6186.check = true :=
  Or.inl (by decide +kernel)

def cell6187 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 15, 20], ![60, 84, 324, 372, 492], 13089970/10^8, 158334480/10^8⟩
theorem cell6187_ok : cell6187.linearCheck = true ∨ cell6187.check = true :=
  Or.inl (by decide +kernel)

def cell6188 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 15, 21], ![60, 84, 324, 372, 516], 13089970/10^8, 170629445/10^8⟩
theorem cell6188_ok : cell6188.linearCheck = true ∨ cell6188.check = true :=
  Or.inl (by decide +kernel)

def cell6189 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 16, 16], ![60, 84, 324, 396, 396], 13089970/10^8, 109284406/10^8⟩
theorem cell6189_ok : cell6189.linearCheck = true ∨ cell6189.check = true :=
  Or.inl (by decide +kernel)

def cell6190 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 16, 17], ![60, 84, 324, 396, 420], 13089970/10^8, 131677592/10^8⟩
theorem cell6190_ok : cell6190.linearCheck = true ∨ cell6190.check = true :=
  Or.inl (by decide +kernel)

def cell6191 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 16, 18], ![60, 84, 324, 396, 444], 13089970/10^8, 151851626/10^8⟩
theorem cell6191_ok : cell6191.linearCheck = true ∨ cell6191.check = true :=
  Or.inl (by decide +kernel)

def cell6192 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 16, 19], ![60, 84, 324, 396, 468], 13089970/10^8, 169449292/10^8⟩
theorem cell6192_ok : cell6192.linearCheck = true ∨ cell6192.check = true :=
  Or.inl (by decide +kernel)

def cell6193 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 16, 20], ![60, 84, 324, 396, 492], 13089970/10^8, 184163259/10^8⟩
theorem cell6193_ok : cell6193.linearCheck = true ∨ cell6193.check = true :=
  Or.inr (by decide +kernel)

def cell6194 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 17, 17], ![60, 84, 324, 420, 420], 13089970/10^8, 155234860/10^8⟩
theorem cell6194_ok : cell6194.linearCheck = true ∨ cell6194.check = true :=
  Or.inl (by decide +kernel)

def cell6195 : QuadraticCell :=
  ⟨24, ![2, 3, 13, 17, 18], ![60, 84, 324, 420, 444], 13089970/10^8, 176449185/10^8⟩
theorem cell6195_ok : cell6195.linearCheck = true ∨ cell6195.check = true :=
  Or.inl (by decide +kernel)

def cell6196 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 14, 18], ![60, 84, 348, 348, 444], 13089970/10^8, 124330341/10^8⟩
theorem cell6196_ok : cell6196.linearCheck = true ∨ cell6196.check = true :=
  Or.inl (by decide +kernel)

def cell6197 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 14, 19], ![60, 84, 348, 348, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell6197_ok : cell6197.linearCheck = true ∨ cell6197.check = true :=
  Or.inl (by decide +kernel)

def cell6198 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 14, 20], ![60, 84, 348, 348, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell6198_ok : cell6198.linearCheck = true ∨ cell6198.check = true :=
  Or.inl (by decide +kernel)

def cell6199 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 14, 21], ![60, 84, 348, 348, 516], 13089970/10^8, 166374071/10^8⟩
theorem cell6199_ok : cell6199.linearCheck = true ∨ cell6199.check = true :=
  Or.inl (by decide +kernel)

def cell6200 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 15, 18], ![60, 84, 348, 372, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell6200_ok : cell6200.linearCheck = true ∨ cell6200.check = true :=
  Or.inl (by decide +kernel)

def cell6201 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 15, 19], ![60, 84, 348, 372, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell6201_ok : cell6201.linearCheck = true ∨ cell6201.check = true :=
  Or.inl (by decide +kernel)

def cell6202 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 15, 20], ![60, 84, 348, 372, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell6202_ok : cell6202.linearCheck = true ∨ cell6202.check = true :=
  Or.inl (by decide +kernel)

def cell6203 : QuadraticCell :=
  ⟨24, ![2, 3, 14, 16, 18], ![60, 84, 348, 396, 444], 13089970/10^8, 176045278/10^8⟩
theorem cell6203_ok : cell6203.linearCheck = true ∨ cell6203.check = true :=
  Or.inl (by decide +kernel)

def cell6204 : QuadraticCell :=
  ⟨24, ![2, 3, 15, 15, 18], ![60, 84, 372, 372, 444], 13089970/10^8, 176425568/10^8⟩
theorem cell6204_ok : cell6204.linearCheck = true ∨ cell6204.check = true :=
  Or.inl (by decide +kernel)

def cell6205 : QuadraticCell :=
  ⟨24, ![2, 3, 15, 19, 21], ![60, 84, 372, 468, 516], 13089970/10^8, 310979598/10^8⟩
theorem cell6205_ok : cell6205.linearCheck = true ∨ cell6205.check = true :=
  Or.inl (by decide +kernel)

def cell6206 : QuadraticCell :=
  ⟨24, ![2, 3, 15, 20, 20], ![60, 84, 372, 492, 492], 13089970/10^8, 316571515/10^8⟩
theorem cell6206_ok : cell6206.linearCheck = true ∨ cell6206.check = true :=
  Or.inl (by decide +kernel)

def cell6207 : QuadraticCell :=
  ⟨24, ![2, 3, 16, 20, 20], ![60, 84, 396, 492, 492], 13089970/10^8, 342148819/10^8⟩
theorem cell6207_ok : cell6207.linearCheck = true ∨ cell6207.check = true :=
  Or.inl (by decide +kernel)

def cell6208 : QuadraticCell :=
  ⟨24, ![2, 3, 17, 17, 21], ![60, 84, 420, 420, 516], 13089970/10^8, 316635319/10^8⟩
theorem cell6208_ok : cell6208.linearCheck = true ∨ cell6208.check = true :=
  Or.inl (by decide +kernel)

def cell6209 : QuadraticCell :=
  ⟨24, ![2, 3, 17, 20, 20], ![60, 84, 420, 492, 492], 13089970/10^8, 368197789/10^8⟩
theorem cell6209_ok : cell6209.linearCheck = true ∨ cell6209.check = true :=
  Or.inl (by decide +kernel)

def cell6210 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 8, 10], ![60, 108, 108, 204, 252], 13089970/10^8, 377469348/10^8⟩
theorem cell6210_ok : cell6210.linearCheck = true ∨ cell6210.check = true :=
  Or.inl (by decide +kernel)

def cell6211 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 8, 11], ![60, 108, 108, 204, 276], 13089970/10^8, 351366664/10^8⟩
theorem cell6211_ok : cell6211.linearCheck = true ∨ cell6211.check = true :=
  Or.inl (by decide +kernel)

def cell6212 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 8, 12], ![60, 108, 108, 204, 300], 13089970/10^8, 326329261/10^8⟩
theorem cell6212_ok : cell6212.linearCheck = true ∨ cell6212.check = true :=
  Or.inl (by decide +kernel)

def cell6213 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 8, 13], ![60, 108, 108, 204, 324], 13089970/10^8, 304526180/10^8⟩
theorem cell6213_ok : cell6213.linearCheck = true ∨ cell6213.check = true :=
  Or.inr (by decide +kernel)

def cell6214 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 8, 20], ![60, 108, 108, 204, 492], 13089970/10^8, 354704694/10^8⟩
theorem cell6214_ok : cell6214.linearCheck = true ∨ cell6214.check = true :=
  Or.inl (by decide +kernel)

def cell6215 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 8, 21], ![60, 108, 108, 204, 516], 13089970/10^8, 380804885/10^8⟩
theorem cell6215_ok : cell6215.linearCheck = true ∨ cell6215.check = true :=
  Or.inl (by decide +kernel)

def cell6216 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 9, 10], ![60, 108, 108, 228, 252], 13089970/10^8, 354916413/10^8⟩
theorem cell6216_ok : cell6216.linearCheck = true ∨ cell6216.check = true :=
  Or.inl (by decide +kernel)

def cell6217 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 9, 11], ![60, 108, 108, 228, 276], 13089970/10^8, 328818259/10^8⟩
theorem cell6217_ok : cell6217.linearCheck = true ∨ cell6217.check = true :=
  Or.inl (by decide +kernel)

def cell6218 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 9, 12], ![60, 108, 108, 228, 300], 13089970/10^8, 303508591/10^8⟩
theorem cell6218_ok : cell6218.linearCheck = true ∨ cell6218.check = true :=
  Or.inr (by decide +kernel)

def cell6219 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 9, 20], ![60, 108, 108, 228, 492], 13089970/10^8, 328605305/10^8⟩
theorem cell6219_ok : cell6219.linearCheck = true ∨ cell6219.check = true :=
  Or.inl (by decide +kernel)

def cell6220 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 9, 21], ![60, 108, 108, 228, 516], 13089970/10^8, 354704694/10^8⟩
theorem cell6220_ok : cell6220.linearCheck = true ∨ cell6220.check = true :=
  Or.inl (by decide +kernel)

def cell6221 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 10, 10], ![60, 108, 108, 252, 252], 13089970/10^8, 329939750/10^8⟩
theorem cell6221_ok : cell6221.linearCheck = true ∨ cell6221.check = true :=
  Or.inl (by decide +kernel)

def cell6222 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 10, 11], ![60, 108, 108, 252, 276], 13089970/10^8, 303862718/10^8⟩
theorem cell6222_ok : cell6222.linearCheck = true ∨ cell6222.check = true :=
  Or.inr (by decide +kernel)

def cell6223 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 10, 20], ![60, 108, 108, 252, 492], 13089970/10^8, 303632261/10^8⟩
theorem cell6223_ok : cell6223.linearCheck = true ∨ cell6223.check = true :=
  Or.inr (by decide +kernel)

def cell6224 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 10, 21], ![60, 108, 108, 252, 516], 13089970/10^8, 329711994/10^8⟩
theorem cell6224_ok : cell6224.linearCheck = true ∨ cell6224.check = true :=
  Or.inl (by decide +kernel)

def cell6225 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 11, 15], ![60, 108, 108, 276, 372], 13089970/10^8, 203373664/10^8⟩
theorem cell6225_ok : cell6225.linearCheck = true ∨ cell6225.check = true :=
  Or.inr (by decide +kernel)

def cell6226 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 11, 21], ![60, 108, 108, 276, 516], 13089970/10^8, 307996434/10^8⟩
theorem cell6226_ok : cell6226.linearCheck = true ∨ cell6226.check = true :=
  Or.inr (by decide +kernel)

def cell6227 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 12, 14], ![60, 108, 108, 300, 348], 13089970/10^8, 188357214/10^8⟩
theorem cell6227_ok : cell6227.linearCheck = true ∨ cell6227.check = true :=
  Or.inr (by decide +kernel)

def cell6228 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 12, 15], ![60, 108, 108, 300, 372], 13089970/10^8, 180768837/10^8⟩
theorem cell6228_ok : cell6228.linearCheck = true ∨ cell6228.check = true :=
  Or.inr (by decide +kernel)

def cell6229 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 13, 13], ![60, 108, 108, 324, 324], 13089970/10^8, 183452074/10^8⟩
theorem cell6229_ok : cell6229.linearCheck = true ∨ cell6229.check = true :=
  Or.inr (by decide +kernel)

def cell6230 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 13, 14], ![60, 108, 108, 324, 348], 13089970/10^8, 168954063/10^8⟩
theorem cell6230_ok : cell6230.linearCheck = true ∨ cell6230.check = true :=
  Or.inl (by decide +kernel)

def cell6231 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 13, 15], ![60, 108, 108, 324, 372], 13089970/10^8, 164087695/10^8⟩
theorem cell6231_ok : cell6231.linearCheck = true ∨ cell6231.check = true :=
  Or.inl (by decide +kernel)

def cell6232 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 14, 16], ![60, 108, 108, 348, 396], 13089970/10^8, 166293923/10^8⟩
theorem cell6232_ok : cell6232.linearCheck = true ∨ cell6232.check = true :=
  Or.inl (by decide +kernel)

def cell6233 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 14, 17], ![60, 108, 108, 348, 420], 13089970/10^8, 184552920/10^8⟩
theorem cell6233_ok : cell6233.linearCheck = true ∨ cell6233.check = true :=
  Or.inr (by decide +kernel)

def cell6234 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 15, 16], ![60, 108, 108, 372, 396], 13089970/10^8, 173288724/10^8⟩
theorem cell6234_ok : cell6234.linearCheck = true ∨ cell6234.check = true :=
  Or.inl (by decide +kernel)

def cell6235 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 15, 17], ![60, 108, 108, 372, 420], 13089970/10^8, 193947049/10^8⟩
theorem cell6235_ok : cell6235.linearCheck = true ∨ cell6235.check = true :=
  Or.inr (by decide +kernel)

def cell6236 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 16, 16], ![60, 108, 108, 396, 396], 13089970/10^8, 189386026/10^8⟩
theorem cell6236_ok : cell6236.linearCheck = true ∨ cell6236.check = true :=
  Or.inr (by decide +kernel)

def cell6237 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 16, 21], ![60, 108, 108, 396, 516], 13089970/10^8, 310979598/10^8⟩
theorem cell6237_ok : cell6237.linearCheck = true ∨ cell6237.check = true :=
  Or.inl (by decide +kernel)

def cell6238 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 17, 20], ![60, 108, 108, 420, 492], 13089970/10^8, 311035516/10^8⟩
theorem cell6238_ok : cell6238.linearCheck = true ∨ cell6238.check = true :=
  Or.inl (by decide +kernel)

def cell6239 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 17, 21], ![60, 108, 108, 420, 516], 13089970/10^8, 333341287/10^8⟩
theorem cell6239_ok : cell6239.linearCheck = true ∨ cell6239.check = true :=
  Or.inl (by decide +kernel)

def cell6240 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 18, 19], ![60, 108, 108, 444, 468], 13089970/10^8, 311923806/10^8⟩
theorem cell6240_ok : cell6240.linearCheck = true ∨ cell6240.check = true :=
  Or.inl (by decide +kernel)

def cell6241 : QuadraticCell :=
  ⟨24, ![2, 4, 4, 19, 19], ![60, 108, 108, 468, 468], 13089970/10^8, 337937055/10^8⟩
theorem cell6241_ok : cell6241.linearCheck = true ∨ cell6241.check = true :=
  Or.inl (by decide +kernel)

def cell6242 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 8, 10], ![60, 108, 132, 204, 252], 13089970/10^8, 378019344/10^8⟩
theorem cell6242_ok : cell6242.linearCheck = true ∨ cell6242.check = true :=
  Or.inl (by decide +kernel)

def cell6243 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 8, 11], ![60, 108, 132, 204, 276], 13089970/10^8, 351957452/10^8⟩
theorem cell6243_ok : cell6243.linearCheck = true ∨ cell6243.check = true :=
  Or.inl (by decide +kernel)

def cell6244 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 8, 12], ![60, 108, 132, 204, 300], 13089970/10^8, 326425398/10^8⟩
theorem cell6244_ok : cell6244.linearCheck = true ∨ cell6244.check = true :=
  Or.inl (by decide +kernel)

def cell6245 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 8, 13], ![60, 108, 132, 204, 324], 13089970/10^8, 303508591/10^8⟩
theorem cell6245_ok : cell6245.linearCheck = true ∨ cell6245.check = true :=
  Or.inr (by decide +kernel)

def cell6246 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 8, 20], ![60, 108, 132, 204, 492], 13089970/10^8, 341924582/10^8⟩
theorem cell6246_ok : cell6246.linearCheck = true ∨ cell6246.check = true :=
  Or.inl (by decide +kernel)

def cell6247 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 8, 21], ![60, 108, 132, 204, 516], 13089970/10^8, 368005267/10^8⟩
theorem cell6247_ok : cell6247.linearCheck = true ∨ cell6247.check = true :=
  Or.inl (by decide +kernel)

def cell6248 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 9, 10], ![60, 108, 132, 228, 252], 13089970/10^8, 356458496/10^8⟩
theorem cell6248_ok : cell6248.linearCheck = true ∨ cell6248.check = true :=
  Or.inl (by decide +kernel)

def cell6249 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 9, 11], ![60, 108, 132, 228, 276], 13089970/10^8, 330482143/10^8⟩
theorem cell6249_ok : cell6249.linearCheck = true ∨ cell6249.check = true :=
  Or.inl (by decide +kernel)

def cell6250 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 9, 12], ![60, 108, 132, 228, 300], 13089970/10^8, 304732181/10^8⟩
theorem cell6250_ok : cell6250.linearCheck = true ∨ cell6250.check = true :=
  Or.inr (by decide +kernel)

def cell6251 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 9, 20], ![60, 108, 132, 228, 492], 13089970/10^8, 315847953/10^8⟩
theorem cell6251_ok : cell6251.linearCheck = true ∨ cell6251.check = true :=
  Or.inl (by decide +kernel)

def cell6252 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 9, 21], ![60, 108, 132, 228, 516], 13089970/10^8, 341924582/10^8⟩
theorem cell6252_ok : cell6252.linearCheck = true ∨ cell6252.check = true :=
  Or.inl (by decide +kernel)

def cell6253 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 10, 10], ![60, 108, 132, 252, 252], 13089970/10^8, 332129493/10^8⟩
theorem cell6253_ok : cell6253.linearCheck = true ∨ cell6253.check = true :=
  Or.inl (by decide +kernel)

def cell6254 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 10, 11], ![60, 108, 132, 252, 276], 13089970/10^8, 306238979/10^8⟩
theorem cell6254_ok : cell6254.linearCheck = true ∨ cell6254.check = true :=
  Or.inr (by decide +kernel)

def cell6255 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 10, 21], ![60, 108, 132, 252, 516], 13089970/10^8, 316480268/10^8⟩
theorem cell6255_ok : cell6255.linearCheck = true ∨ cell6255.check = true :=
  Or.inl (by decide +kernel)

def cell6256 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 11, 15], ![60, 108, 132, 276, 372], 13089970/10^8, 199078467/10^8⟩
theorem cell6256_ok : cell6256.linearCheck = true ∨ cell6256.check = true :=
  Or.inr (by decide +kernel)

def cell6257 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 12, 14], ![60, 108, 132, 300, 348], 13089970/10^8, 185950077/10^8⟩
theorem cell6257_ok : cell6257.linearCheck = true ∨ cell6257.check = true :=
  Or.inr (by decide +kernel)

def cell6258 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 12, 15], ![60, 108, 132, 300, 372], 13089970/10^8, 174917121/10^8⟩
theorem cell6258_ok : cell6258.linearCheck = true ∨ cell6258.check = true :=
  Or.inl (by decide +kernel)

def cell6259 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 13, 13], ![60, 108, 132, 324, 324], 13089970/10^8, 181757900/10^8⟩
theorem cell6259_ok : cell6259.linearCheck = true ∨ cell6259.check = true :=
  Or.inr (by decide +kernel)

def cell6260 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 13, 14], ![60, 108, 132, 324, 348], 13089970/10^8, 164204089/10^8⟩
theorem cell6260_ok : cell6260.linearCheck = true ∨ cell6260.check = true :=
  Or.inl (by decide +kernel)

def cell6261 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 13, 15], ![60, 108, 132, 324, 372], 13089970/10^8, 155441034/10^8⟩
theorem cell6261_ok : cell6261.linearCheck = true ∨ cell6261.check = true :=
  Or.inl (by decide +kernel)

def cell6262 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 14, 16], ![60, 108, 132, 348, 396], 13089970/10^8, 150367962/10^8⟩
theorem cell6262_ok : cell6262.linearCheck = true ∨ cell6262.check = true :=
  Or.inl (by decide +kernel)

def cell6263 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 14, 17], ![60, 108, 132, 348, 420], 13089970/10^8, 166293923/10^8⟩
theorem cell6263_ok : cell6263.linearCheck = true ∨ cell6263.check = true :=
  Or.inl (by decide +kernel)

def cell6264 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 15, 16], ![60, 108, 132, 372, 396], 13089970/10^8, 154290224/10^8⟩
theorem cell6264_ok : cell6264.linearCheck = true ∨ cell6264.check = true :=
  Or.inl (by decide +kernel)

def cell6265 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 15, 17], ![60, 108, 132, 372, 420], 13089970/10^8, 173288724/10^8⟩
theorem cell6265_ok : cell6265.linearCheck = true ∨ cell6265.check = true :=
  Or.inl (by decide +kernel)

def cell6266 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 16, 16], ![60, 108, 132, 396, 396], 13089970/10^8, 168306367/10^8⟩
theorem cell6266_ok : cell6266.linearCheck = true ∨ cell6266.check = true :=
  Or.inl (by decide +kernel)

def cell6267 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 16, 17], ![60, 108, 132, 396, 420], 13089970/10^8, 189386026/10^8⟩
theorem cell6267_ok : cell6267.linearCheck = true ∨ cell6267.check = true :=
  Or.inr (by decide +kernel)

def cell6268 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 17, 21], ![60, 108, 132, 420, 516], 13089970/10^8, 310979598/10^8⟩
theorem cell6268_ok : cell6268.linearCheck = true ∨ cell6268.check = true :=
  Or.inl (by decide +kernel)

def cell6269 : QuadraticCell :=
  ⟨24, ![2, 4, 5, 19, 19], ![60, 108, 132, 468, 468], 13089970/10^8, 314550008/10^8⟩
theorem cell6269_ok : cell6269.linearCheck = true ∨ cell6269.check = true :=
  Or.inl (by decide +kernel)

def cell6270 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 6, 12], ![60, 108, 156, 156, 300], 13089970/10^8, 350872921/10^8⟩
theorem cell6270_ok : cell6270.linearCheck = true ∨ cell6270.check = true :=
  Or.inl (by decide +kernel)

def cell6271 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 6, 13], ![60, 108, 156, 156, 324], 13089970/10^8, 328588204/10^8⟩
theorem cell6271_ok : cell6271.linearCheck = true ∨ cell6271.check = true :=
  Or.inl (by decide +kernel)

def cell6272 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 6, 18], ![60, 108, 156, 156, 444], 13089970/10^8, 324886485/10^8⟩
theorem cell6272_ok : cell6272.linearCheck = true ∨ cell6272.check = true :=
  Or.inl (by decide +kernel)

def cell6273 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 6, 19], ![60, 108, 156, 156, 468], 13089970/10^8, 346351456/10^8⟩
theorem cell6273_ok : cell6273.linearCheck = true ∨ cell6273.check = true :=
  Or.inl (by decide +kernel)

def cell6274 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 7, 12], ![60, 108, 156, 180, 300], 13089970/10^8, 338469449/10^8⟩
theorem cell6274_ok : cell6274.linearCheck = true ∨ cell6274.check = true :=
  Or.inl (by decide +kernel)

def cell6275 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 7, 13], ![60, 108, 156, 180, 324], 13089970/10^8, 315309322/10^8⟩
theorem cell6275_ok : cell6275.linearCheck = true ∨ cell6275.check = true :=
  Or.inl (by decide +kernel)

def cell6276 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 7, 18], ![60, 108, 156, 180, 444], 13089970/10^8, 304148141/10^8⟩
theorem cell6276_ok : cell6276.linearCheck = true ∨ cell6276.check = true :=
  Or.inr (by decide +kernel)

def cell6277 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 7, 19], ![60, 108, 156, 180, 468], 13089970/10^8, 324886485/10^8⟩
theorem cell6277_ok : cell6277.linearCheck = true ∨ cell6277.check = true :=
  Or.inl (by decide +kernel)

def cell6278 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 8, 10], ![60, 108, 156, 204, 252], 13089970/10^8, 373549762/10^8⟩
theorem cell6278_ok : cell6278.linearCheck = true ∨ cell6278.check = true :=
  Or.inl (by decide +kernel)

def cell6279 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 8, 11], ![60, 108, 156, 204, 276], 13089970/10^8, 347660193/10^8⟩
theorem cell6279_ok : cell6279.linearCheck = true ∨ cell6279.check = true :=
  Or.inl (by decide +kernel)

def cell6280 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 8, 12], ![60, 108, 156, 204, 300], 13089970/10^8, 321787356/10^8⟩
theorem cell6280_ok : cell6280.linearCheck = true ∨ cell6280.check = true :=
  Or.inl (by decide +kernel)

def cell6281 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 8, 13], ![60, 108, 156, 204, 324], 13089970/10^8, 297923253/10^8⟩
theorem cell6281_ok : cell6281.linearCheck = true ∨ cell6281.check = true :=
  Or.inr (by decide +kernel)

def cell6282 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 8, 20], ![60, 108, 156, 204, 492], 13089970/10^8, 324886485/10^8⟩
theorem cell6282_ok : cell6282.linearCheck = true ∨ cell6282.check = true :=
  Or.inl (by decide +kernel)

def cell6283 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 8, 21], ![60, 108, 156, 204, 516], 13089970/10^8, 350860260/10^8⟩
theorem cell6283_ok : cell6283.linearCheck = true ∨ cell6283.check = true :=
  Or.inl (by decide +kernel)

def cell6284 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 9, 10], ![60, 108, 156, 228, 252], 13089970/10^8, 353082459/10^8⟩
theorem cell6284_ok : cell6284.linearCheck = true ∨ cell6284.check = true :=
  Or.inl (by decide +kernel)

def cell6285 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 9, 11], ![60, 108, 156, 228, 276], 13089970/10^8, 327377110/10^8⟩
theorem cell6285_ok : cell6285.linearCheck = true ∨ cell6285.check = true :=
  Or.inl (by decide +kernel)

def cell6286 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 9, 21], ![60, 108, 156, 228, 516], 13089970/10^8, 324886485/10^8⟩
theorem cell6286_ok : cell6286.linearCheck = true ∨ cell6286.check = true :=
  Or.inl (by decide +kernel)

def cell6287 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 10, 10], ![60, 108, 156, 252, 252], 13089970/10^8, 329539142/10^8⟩
theorem cell6287_ok : cell6287.linearCheck = true ∨ cell6287.check = true :=
  Or.inl (by decide +kernel)

def cell6288 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 11, 15], ![60, 108, 156, 276, 372], 13089970/10^8, 191378676/10^8⟩
theorem cell6288_ok : cell6288.linearCheck = true ∨ cell6288.check = true :=
  Or.inr (by decide +kernel)

def cell6289 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 11, 16], ![60, 108, 156, 276, 396], 13089970/10^8, 185639142/10^8⟩
theorem cell6289_ok : cell6289.linearCheck = true ∨ cell6289.check = true :=
  Or.inr (by decide +kernel)

def cell6290 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 11, 17], ![60, 108, 156, 276, 420], 13089970/10^8, 190238015/10^8⟩
theorem cell6290_ok : cell6290.linearCheck = true ∨ cell6290.check = true :=
  Or.inr (by decide +kernel)

def cell6291 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 12, 14], ![60, 108, 156, 300, 348], 13089970/10^8, 180373933/10^8⟩
theorem cell6291_ok : cell6291.linearCheck = true ∨ cell6291.check = true :=
  Or.inr (by decide +kernel)

def cell6292 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 12, 15], ![60, 108, 156, 300, 372], 13089970/10^8, 166101057/10^8⟩
theorem cell6292_ok : cell6292.linearCheck = true ∨ cell6292.check = true :=
  Or.inl (by decide +kernel)

def cell6293 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 13, 13], ![60, 108, 156, 324, 324], 13089970/10^8, 176980170/10^8⟩
theorem cell6293_ok : cell6293.linearCheck = true ∨ cell6293.check = true :=
  Or.inl (by decide +kernel)

def cell6294 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 13, 14], ![60, 108, 156, 324, 348], 13089970/10^8, 156740377/10^8⟩
theorem cell6294_ok : cell6294.linearCheck = true ∨ cell6294.check = true :=
  Or.inl (by decide +kernel)

def cell6295 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 13, 15], ![60, 108, 156, 324, 372], 13089970/10^8, 144231463/10^8⟩
theorem cell6295_ok : cell6295.linearCheck = true ∨ cell6295.check = true :=
  Or.inl (by decide +kernel)

def cell6296 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 14, 18], ![60, 108, 156, 348, 444], 13089970/10^8, 166293923/10^8⟩
theorem cell6296_ok : cell6296.linearCheck = true ∨ cell6296.check = true :=
  Or.inl (by decide +kernel)

def cell6297 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 14, 19], ![60, 108, 156, 348, 468], 13089970/10^8, 191197985/10^8⟩
theorem cell6297_ok : cell6297.linearCheck = true ∨ cell6297.check = true :=
  Or.inr (by decide +kernel)

def cell6298 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 15, 18], ![60, 108, 156, 372, 444], 13089970/10^8, 173288724/10^8⟩
theorem cell6298_ok : cell6298.linearCheck = true ∨ cell6298.check = true :=
  Or.inl (by decide +kernel)

def cell6299 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 16, 16], ![60, 108, 156, 396, 396], 13089970/10^8, 144782107/10^8⟩
theorem cell6299_ok : cell6299.linearCheck = true ∨ cell6299.check = true :=
  Or.inl (by decide +kernel)

def cell6300 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 16, 17], ![60, 108, 156, 396, 420], 13089970/10^8, 164879857/10^8⟩
theorem cell6300_ok : cell6300.linearCheck = true ∨ cell6300.check = true :=
  Or.inl (by decide +kernel)

def cell6301 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 17, 17], ![60, 108, 156, 420, 420], 13089970/10^8, 186472097/10^8⟩
theorem cell6301_ok : cell6301.linearCheck = true ∨ cell6301.check = true :=
  Or.inr (by decide +kernel)

def cell6302 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 18, 21], ![60, 108, 156, 444, 516], 13089970/10^8, 310979598/10^8⟩
theorem cell6302_ok : cell6302.linearCheck = true ∨ cell6302.check = true :=
  Or.inl (by decide +kernel)

def cell6303 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 19, 20], ![60, 108, 156, 468, 492], 13089970/10^8, 314230967/10^8⟩
theorem cell6303_ok : cell6303.linearCheck = true ∨ cell6303.check = true :=
  Or.inl (by decide +kernel)

def cell6304 : QuadraticCell :=
  ⟨24, ![2, 4, 6, 19, 21], ![60, 108, 156, 468, 516], 13089970/10^8, 337065725/10^8⟩
theorem cell6304_ok : cell6304.linearCheck = true ∨ cell6304.check = true :=
  Or.inl (by decide +kernel)

def cell6305 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 7, 12], ![60, 108, 180, 180, 300], 13089970/10^8, 327680173/10^8⟩
theorem cell6305_ok : cell6305.linearCheck = true ∨ cell6305.check = true :=
  Or.inl (by decide +kernel)

def cell6306 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 7, 13], ![60, 108, 180, 180, 324], 13089970/10^8, 303698364/10^8⟩
theorem cell6306_ok : cell6306.linearCheck = true ∨ cell6306.check = true :=
  Or.inr (by decide +kernel)

def cell6307 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 7, 19], ![60, 108, 180, 180, 468], 13089970/10^8, 304148141/10^8⟩
theorem cell6307_ok : cell6307.linearCheck = true ∨ cell6307.check = true :=
  Or.inr (by decide +kernel)

def cell6308 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 8, 10], ![60, 108, 180, 204, 252], 13089970/10^8, 364190105/10^8⟩
theorem cell6308_ok : cell6308.linearCheck = true ∨ cell6308.check = true :=
  Or.inl (by decide +kernel)

def cell6309 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 8, 11], ![60, 108, 180, 204, 276], 13089970/10^8, 338591348/10^8⟩
theorem cell6309_ok : cell6309.linearCheck = true ∨ cell6309.check = true :=
  Or.inl (by decide +kernel)

def cell6310 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 8, 12], ![60, 108, 180, 204, 300], 13089970/10^8, 312532167/10^8⟩
theorem cell6310_ok : cell6310.linearCheck = true ∨ cell6310.check = true :=
  Or.inl (by decide +kernel)

def cell6311 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 8, 21], ![60, 108, 180, 204, 516], 13089970/10^8, 329965788/10^8⟩
theorem cell6311_ok : cell6311.linearCheck = true ∨ cell6311.check = true :=
  Or.inl (by decide +kernel)

def cell6312 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 9, 10], ![60, 108, 180, 228, 252], 13089970/10^8, 344880551/10^8⟩
theorem cell6312_ok : cell6312.linearCheck = true ∨ cell6312.check = true :=
  Or.inl (by decide +kernel)

def cell6313 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 9, 11], ![60, 108, 180, 228, 276], 13089970/10^8, 319581957/10^8⟩
theorem cell6313_ok : cell6313.linearCheck = true ∨ cell6313.check = true :=
  Or.inl (by decide +kernel)

def cell6314 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 10, 10], ![60, 108, 180, 252, 252], 13089970/10^8, 322234668/10^8⟩
theorem cell6314_ok : cell6314.linearCheck = true ∨ cell6314.check = true :=
  Or.inl (by decide +kernel)

def cell6315 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 10, 16], ![60, 108, 180, 252, 396], 13089970/10^8, 197621669/10^8⟩
theorem cell6315_ok : cell6315.linearCheck = true ∨ cell6315.check = true :=
  Or.inr (by decide +kernel)

def cell6316 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 10, 17], ![60, 108, 180, 252, 420], 13089970/10^8, 199003948/10^8⟩
theorem cell6316_ok : cell6316.linearCheck = true ∨ cell6316.check = true :=
  Or.inr (by decide +kernel)

def cell6317 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 11, 15], ![60, 108, 180, 276, 372], 13089970/10^8, 180406253/10^8⟩
theorem cell6317_ok : cell6317.linearCheck = true ∨ cell6317.check = true :=
  Or.inr (by decide +kernel)

def cell6318 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 11, 16], ![60, 108, 180, 276, 396], 13089970/10^8, 171518939/10^8⟩
theorem cell6318_ok : cell6318.linearCheck = true ∨ cell6318.check = true :=
  Or.inl (by decide +kernel)

def cell6319 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 11, 17], ![60, 108, 180, 276, 420], 13089970/10^8, 173109773/10^8⟩
theorem cell6319_ok : cell6319.linearCheck = true ∨ cell6319.check = true :=
  Or.inl (by decide +kernel)

def cell6320 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 11, 18], ![60, 108, 180, 276, 444], 13089970/10^8, 184807457/10^8⟩
theorem cell6320_ok : cell6320.linearCheck = true ∨ cell6320.check = true :=
  Or.inr (by decide +kernel)

def cell6321 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 12, 14], ![60, 108, 180, 300, 348], 13089970/10^8, 171725419/10^8⟩
theorem cell6321_ok : cell6321.linearCheck = true ∨ cell6321.check = true :=
  Or.inl (by decide +kernel)

def cell6322 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 12, 15], ![60, 108, 180, 300, 372], 13089970/10^8, 154476345/10^8⟩
theorem cell6322_ok : cell6322.linearCheck = true ∨ cell6322.check = true :=
  Or.inl (by decide +kernel)

def cell6323 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 13, 13], ![60, 108, 180, 324, 324], 13089970/10^8, 169202855/10^8⟩
theorem cell6323_ok : cell6323.linearCheck = true ∨ cell6323.check = true :=
  Or.inl (by decide +kernel)

def cell6324 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 13, 14], ![60, 108, 180, 324, 348], 13089970/10^8, 146705179/10^8⟩
theorem cell6324_ok : cell6324.linearCheck = true ∨ cell6324.check = true :=
  Or.inl (by decide +kernel)

def cell6325 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 13, 15], ![60, 108, 180, 324, 372], 13089970/10^8, 130675534/10^8⟩
theorem cell6325_ok : cell6325.linearCheck = true ∨ cell6325.check = true :=
  Or.inl (by decide +kernel)

def cell6326 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 13, 20], ![60, 108, 180, 324, 492], 13089970/10^8, 195571419/10^8⟩
theorem cell6326_ok : cell6326.linearCheck = true ∨ cell6326.check = true :=
  Or.inr (by decide +kernel)

def cell6327 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 14, 18], ![60, 108, 180, 348, 444], 13089970/10^8, 141822547/10^8⟩
theorem cell6327_ok : cell6327.linearCheck = true ∨ cell6327.check = true :=
  Or.inl (by decide +kernel)

def cell6328 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 14, 19], ![60, 108, 180, 348, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell6328_ok : cell6328.linearCheck = true ∨ cell6328.check = true :=
  Or.inl (by decide +kernel)

def cell6329 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 14, 20], ![60, 108, 180, 348, 492], 13089970/10^8, 192350846/10^8⟩
theorem cell6329_ok : cell6329.linearCheck = true ∨ cell6329.check = true :=
  Or.inr (by decide +kernel)

def cell6330 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 15, 18], ![60, 108, 180, 372, 444], 13089970/10^8, 147673507/10^8⟩
theorem cell6330_ok : cell6330.linearCheck = true ∨ cell6330.check = true :=
  Or.inl (by decide +kernel)

def cell6331 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 15, 19], ![60, 108, 180, 372, 468], 13089970/10^8, 173288724/10^8⟩
theorem cell6331_ok : cell6331.linearCheck = true ∨ cell6331.check = true :=
  Or.inl (by decide +kernel)

def cell6332 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 16, 16], ![60, 108, 180, 396, 396], 13089970/10^8, 119471616/10^8⟩
theorem cell6332_ok : cell6332.linearCheck = true ∨ cell6332.check = true :=
  Or.inl (by decide +kernel)

def cell6333 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 16, 17], ![60, 108, 180, 396, 420], 13089970/10^8, 138984214/10^8⟩
theorem cell6333_ok : cell6333.linearCheck = true ∨ cell6333.check = true :=
  Or.inl (by decide +kernel)

def cell6334 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 16, 18], ![60, 108, 180, 396, 444], 13089970/10^8, 163345605/10^8⟩
theorem cell6334_ok : cell6334.linearCheck = true ∨ cell6334.check = true :=
  Or.inl (by decide +kernel)

def cell6335 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 17, 17], ![60, 108, 180, 420, 420], 13089970/10^8, 160383053/10^8⟩
theorem cell6335_ok : cell6335.linearCheck = true ∨ cell6335.check = true :=
  Or.inl (by decide +kernel)

def cell6336 : QuadraticCell :=
  ⟨24, ![2, 4, 7, 19, 21], ![60, 108, 180, 468, 516], 13089970/10^8, 310979598/10^8⟩
theorem cell6336_ok : cell6336.linearCheck = true ∨ cell6336.check = true :=
  Or.inl (by decide +kernel)

def cell6337 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 10, 15], ![60, 108, 204, 252, 372], 13089970/10^8, 191563751/10^8⟩
theorem cell6337_ok : cell6337.linearCheck = true ∨ cell6337.check = true :=
  Or.inr (by decide +kernel)

def cell6338 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 10, 16], ![60, 108, 204, 252, 396], 13089970/10^8, 180373933/10^8⟩
theorem cell6338_ok : cell6338.linearCheck = true ∨ cell6338.check = true :=
  Or.inr (by decide +kernel)

def cell6339 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 10, 17], ![60, 108, 204, 252, 420], 13089970/10^8, 179218414/10^8⟩
theorem cell6339_ok : cell6339.linearCheck = true ∨ cell6339.check = true :=
  Or.inl (by decide +kernel)

def cell6340 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 10, 18], ![60, 108, 204, 252, 444], 13089970/10^8, 188357214/10^8⟩
theorem cell6340_ok : cell6340.linearCheck = true ∨ cell6340.check = true :=
  Or.inr (by decide +kernel)

def cell6341 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 11, 14], ![60, 108, 204, 276, 348], 13089970/10^8, 186051868/10^8⟩
theorem cell6341_ok : cell6341.linearCheck = true ∨ cell6341.check = true :=
  Or.inr (by decide +kernel)

def cell6342 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 11, 15], ![60, 108, 204, 276, 372], 13089970/10^8, 166349314/10^8⟩
theorem cell6342_ok : cell6342.linearCheck = true ∨ cell6342.check = true :=
  Or.inl (by decide +kernel)

def cell6343 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 11, 16], ![60, 108, 204, 276, 396], 13089970/10^8, 154476345/10^8⟩
theorem cell6343_ok : cell6343.linearCheck = true ∨ cell6343.check = true :=
  Or.inl (by decide +kernel)

def cell6344 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 11, 17], ![60, 108, 204, 276, 420], 13089970/10^8, 153125521/10^8⟩
theorem cell6344_ok : cell6344.linearCheck = true ∨ cell6344.check = true :=
  Or.inl (by decide +kernel)

def cell6345 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 11, 18], ![60, 108, 204, 276, 444], 13089970/10^8, 162646437/10^8⟩
theorem cell6345_ok : cell6345.linearCheck = true ∨ cell6345.check = true :=
  Or.inl (by decide +kernel)

def cell6346 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 11, 19], ![60, 108, 204, 276, 468], 13089970/10^8, 180768837/10^8⟩
theorem cell6346_ok : cell6346.linearCheck = true ∨ cell6346.check = true :=
  Or.inr (by decide +kernel)

def cell6347 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 12, 13], ![60, 108, 204, 300, 324], 13089970/10^8, 184589449/10^8⟩
theorem cell6347_ok : cell6347.linearCheck = true ∨ cell6347.check = true :=
  Or.inr (by decide +kernel)

def cell6348 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 12, 14], ![60, 108, 204, 300, 348], 13089970/10^8, 160154747/10^8⟩
theorem cell6348_ok : cell6348.linearCheck = true ∨ cell6348.check = true :=
  Or.inl (by decide +kernel)

def cell6349 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 12, 15], ![60, 108, 204, 300, 372], 13089970/10^8, 140250144/10^8⟩
theorem cell6349_ok : cell6349.linearCheck = true ∨ cell6349.check = true :=
  Or.inl (by decide +kernel)

def cell6350 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 12, 20], ![60, 108, 204, 300, 492], 13089970/10^8, 183553367/10^8⟩
theorem cell6350_ok : cell6350.linearCheck = true ∨ cell6350.check = true :=
  Or.inr (by decide +kernel)

def cell6351 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 13, 13], ![60, 108, 204, 324, 324], 13089970/10^8, 158563209/10^8⟩
theorem cell6351_ok : cell6351.linearCheck = true ∨ cell6351.check = true :=
  Or.inl (by decide +kernel)

def cell6352 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 13, 14], ![60, 108, 204, 324, 348], 13089970/10^8, 134294806/10^8⟩
theorem cell6352_ok : cell6352.linearCheck = true ∨ cell6352.check = true :=
  Or.inl (by decide +kernel)

def cell6353 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 13, 15], ![60, 108, 204, 324, 372], 13089970/10^8, 115047898/10^8⟩
theorem cell6353_ok : cell6353.linearCheck = true ∨ cell6353.check = true :=
  Or.inl (by decide +kernel)

def cell6354 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 13, 20], ![60, 108, 204, 324, 492], 13089970/10^8, 170008826/10^8⟩
theorem cell6354_ok : cell6354.linearCheck = true ∨ cell6354.check = true :=
  Or.inl (by decide +kernel)

def cell6355 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 13, 21], ![60, 108, 204, 324, 516], 13089970/10^8, 196093609/10^8⟩
theorem cell6355_ok : cell6355.linearCheck = true ∨ cell6355.check = true :=
  Or.inr (by decide +kernel)

def cell6356 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 14, 20], ![60, 108, 204, 348, 492], 13089970/10^8, 166293923/10^8⟩
theorem cell6356_ok : cell6356.linearCheck = true ∨ cell6356.check = true :=
  Or.inl (by decide +kernel)

def cell6357 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 14, 21], ![60, 108, 204, 348, 516], 13089970/10^8, 191965126/10^8⟩
theorem cell6357_ok : cell6357.linearCheck = true ∨ cell6357.check = true :=
  Or.inr (by decide +kernel)

def cell6358 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 15, 20], ![60, 108, 204, 372, 492], 13089970/10^8, 173288724/10^8⟩
theorem cell6358_ok : cell6358.linearCheck = true ∨ cell6358.check = true :=
  Or.inl (by decide +kernel)

def cell6359 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 16, 18], ![60, 108, 204, 396, 444], 13089970/10^8, 137774650/10^8⟩
theorem cell6359_ok : cell6359.linearCheck = true ∨ cell6359.check = true :=
  Or.inl (by decide +kernel)

def cell6360 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 16, 19], ![60, 108, 204, 396, 468], 13089970/10^8, 163861556/10^8⟩
theorem cell6360_ok : cell6360.linearCheck = true ∨ cell6360.check = true :=
  Or.inl (by decide +kernel)

def cell6361 : QuadraticCell :=
  ⟨24, ![2, 4, 8, 17, 18], ![60, 108, 204, 420, 444], 13089970/10^8, 160439171/10^8⟩
theorem cell6361_ok : cell6361.linearCheck = true ∨ cell6361.check = true :=
  Or.inl (by decide +kernel)

def cell6362 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 9, 16], ![60, 108, 228, 228, 396], 13089970/10^8, 183793829/10^8⟩
theorem cell6362_ok : cell6362.linearCheck = true ∨ cell6362.check = true :=
  Or.inr (by decide +kernel)

def cell6363 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 9, 17], ![60, 108, 228, 228, 420], 13089970/10^8, 181757900/10^8⟩
theorem cell6363_ok : cell6363.linearCheck = true ∨ cell6363.check = true :=
  Or.inr (by decide +kernel)

def cell6364 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 9, 18], ![60, 108, 228, 228, 444], 13089970/10^8, 190033825/10^8⟩
theorem cell6364_ok : cell6364.linearCheck = true ∨ cell6364.check = true :=
  Or.inr (by decide +kernel)

def cell6365 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 10, 15], ![60, 108, 228, 252, 372], 13089970/10^8, 173721680/10^8⟩
theorem cell6365_ok : cell6365.linearCheck = true ∨ cell6365.check = true :=
  Or.inl (by decide +kernel)

def cell6366 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 10, 16], ![60, 108, 228, 252, 396], 13089970/10^8, 160201577/10^8⟩
theorem cell6366_ok : cell6366.linearCheck = true ∨ cell6366.check = true :=
  Or.inl (by decide +kernel)

def cell6367 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 10, 17], ![60, 108, 228, 252, 420], 13089970/10^8, 156740377/10^8⟩
theorem cell6367_ok : cell6367.linearCheck = true ∨ cell6367.check = true :=
  Or.inl (by decide +kernel)

def cell6368 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 10, 18], ![60, 108, 228, 252, 444], 13089970/10^8, 164204089/10^8⟩
theorem cell6368_ok : cell6368.linearCheck = true ∨ cell6368.check = true :=
  Or.inl (by decide +kernel)

def cell6369 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 10, 19], ![60, 108, 228, 252, 468], 13089970/10^8, 180797155/10^8⟩
theorem cell6369_ok : cell6369.linearCheck = true ∨ cell6369.check = true :=
  Or.inr (by decide +kernel)

def cell6370 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 14], ![60, 108, 228, 276, 348], 13089970/10^8, 171108775/10^8⟩
theorem cell6370_ok : cell6370.linearCheck = true ∨ cell6370.check = true :=
  Or.inl (by decide +kernel)

def cell6371 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 15], ![60, 108, 228, 276, 372], 13089970/10^8, 149449020/10^8⟩
theorem cell6371_ok : cell6371.linearCheck = true ∨ cell6371.check = true :=
  Or.inl (by decide +kernel)

def cell6372 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 16], ![60, 108, 228, 276, 396], 13089970/10^8, 134807620/10^8⟩
theorem cell6372_ok : cell6372.linearCheck = true ∨ cell6372.check = true :=
  Or.inl (by decide +kernel)

def cell6373 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 17], ![60, 108, 228, 276, 420], 13089970/10^8, 130675534/10^8⟩
theorem cell6373_ok : cell6373.linearCheck = true ∨ cell6373.check = true :=
  Or.inl (by decide +kernel)

def cell6374 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 18], ![60, 108, 228, 276, 444], 13089970/10^8, 138270642/10^8⟩
theorem cell6374_ok : cell6374.linearCheck = true ∨ cell6374.check = true :=
  Or.inl (by decide +kernel)

def cell6375 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 19], ![60, 108, 228, 276, 468], 13089970/10^8, 155441034/10^8⟩
theorem cell6375_ok : cell6375.linearCheck = true ∨ cell6375.check = true :=
  Or.inl (by decide +kernel)

def cell6376 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 11, 20], ![60, 108, 228, 276, 492], 13089970/10^8, 178498873/10^8⟩
theorem cell6376_ok : cell6376.linearCheck = true ∨ cell6376.check = true :=
  Or.inl (by decide +kernel)

def cell6377 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 12, 13], ![60, 108, 228, 300, 324], 13089970/10^8, 171310190/10^8⟩
theorem cell6377_ok : cell6377.linearCheck = true ∨ cell6377.check = true :=
  Or.inl (by decide +kernel)

def cell6378 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 12, 14], ![60, 108, 228, 300, 348], 13089970/10^8, 145863708/10^8⟩
theorem cell6378_ok : cell6378.linearCheck = true ∨ cell6378.check = true :=
  Or.inl (by decide +kernel)

def cell6379 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 12, 15], ![60, 108, 228, 300, 372], 13089970/10^8, 123680157/10^8⟩
theorem cell6379_ok : cell6379.linearCheck = true ∨ cell6379.check = true :=
  Or.inl (by decide +kernel)

def cell6380 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 12, 20], ![60, 108, 228, 300, 492], 13089970/10^8, 157555131/10^8⟩
theorem cell6380_ok : cell6380.linearCheck = true ∨ cell6380.check = true :=
  Or.inl (by decide +kernel)

def cell6381 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 12, 21], ![60, 108, 228, 300, 516], 13089970/10^8, 183553367/10^8⟩
theorem cell6381_ok : cell6381.linearCheck = true ∨ cell6381.check = true :=
  Or.inr (by decide +kernel)

def cell6382 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 13, 13], ![60, 108, 228, 324, 324], 13089970/10^8, 145250444/10^8⟩
theorem cell6382_ok : cell6382.linearCheck = true ∨ cell6382.check = true :=
  Or.inl (by decide +kernel)

def cell6383 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 13, 14], ![60, 108, 228, 324, 348], 13089970/10^8, 119763336/10^8⟩
theorem cell6383_ok : cell6383.linearCheck = true ∨ cell6383.check = true :=
  Or.inl (by decide +kernel)

def cell6384 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 13, 15], ![60, 108, 228, 324, 372], 13089970/10^8, 97694322/10^8⟩
theorem cell6384_ok : cell6384.linearCheck = true ∨ cell6384.check = true :=
  Or.inl (by decide +kernel)

def cell6385 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 13, 20], ![60, 108, 228, 324, 492], 13089970/10^8, 143931460/10^8⟩
theorem cell6385_ok : cell6385.linearCheck = true ∨ cell6385.check = true :=
  Or.inl (by decide +kernel)

def cell6386 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 13, 21], ![60, 108, 228, 324, 516], 13089970/10^8, 170008826/10^8⟩
theorem cell6386_ok : cell6386.linearCheck = true ∨ cell6386.check = true :=
  Or.inl (by decide +kernel)

def cell6387 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 14, 20], ![60, 108, 228, 348, 492], 13089970/10^8, 140782438/10^8⟩
theorem cell6387_ok : cell6387.linearCheck = true ∨ cell6387.check = true :=
  Or.inl (by decide +kernel)

def cell6388 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 14, 21], ![60, 108, 228, 348, 516], 13089970/10^8, 166293923/10^8⟩
theorem cell6388_ok : cell6388.linearCheck = true ∨ cell6388.check = true :=
  Or.inl (by decide +kernel)

def cell6389 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 15, 20], ![60, 108, 228, 372, 492], 13089970/10^8, 148979892/10^8⟩
theorem cell6389_ok : cell6389.linearCheck = true ∨ cell6389.check = true :=
  Or.inl (by decide +kernel)

def cell6390 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 15, 21], ![60, 108, 228, 372, 516], 13089970/10^8, 173288724/10^8⟩
theorem cell6390_ok : cell6390.linearCheck = true ∨ cell6390.check = true :=
  Or.inl (by decide +kernel)

def cell6391 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 16, 18], ![60, 108, 228, 396, 444], 13089970/10^8, 115290968/10^8⟩
theorem cell6391_ok : cell6391.linearCheck = true ∨ cell6391.check = true :=
  Or.inl (by decide +kernel)

def cell6392 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 16, 19], ![60, 108, 228, 396, 468], 13089970/10^8, 141352039/10^8⟩
theorem cell6392_ok : cell6392.linearCheck = true ∨ cell6392.check = true :=
  Or.inl (by decide +kernel)

def cell6393 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 16, 20], ![60, 108, 228, 396, 492], 13089970/10^8, 166374071/10^8⟩
theorem cell6393_ok : cell6393.linearCheck = true ∨ cell6393.check = true :=
  Or.inl (by decide +kernel)

def cell6394 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 16, 21], ![60, 108, 228, 396, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell6394_ok : cell6394.linearCheck = true ∨ cell6394.check = true :=
  Or.inr (by decide +kernel)

def cell6395 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 17, 18], ![60, 108, 228, 420, 444], 13089970/10^8, 139173983/10^8⟩
theorem cell6395_ok : cell6395.linearCheck = true ∨ cell6395.check = true :=
  Or.inl (by decide +kernel)

def cell6396 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 17, 19], ![60, 108, 228, 420, 468], 13089970/10^8, 165039853/10^8⟩
theorem cell6396_ok : cell6396.linearCheck = true ∨ cell6396.check = true :=
  Or.inl (by decide +kernel)

def cell6397 : QuadraticCell :=
  ⟨24, ![2, 4, 9, 18, 18], ![60, 108, 228, 444, 444], 13089970/10^8, 165136116/10^8⟩
theorem cell6397_ok : cell6397.linearCheck = true ∨ cell6397.check = true :=
  Or.inl (by decide +kernel)

def cell6398 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 10, 14], ![60, 108, 252, 252, 348], 13089970/10^8, 175209838/10^8⟩
theorem cell6398_ok : cell6398.linearCheck = true ∨ cell6398.check = true :=
  Or.inl (by decide +kernel)

def cell6399 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 10, 15], ![60, 108, 252, 252, 372], 13089970/10^8, 153057383/10^8⟩
theorem cell6399_ok : cell6399.linearCheck = true ∨ cell6399.check = true :=
  Or.inl (by decide +kernel)

def cell6400 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 10, 20], ![60, 108, 252, 252, 492], 13089970/10^8, 177257651/10^8⟩
theorem cell6400_ok : cell6400.linearCheck = true ∨ cell6400.check = true :=
  Or.inl (by decide +kernel)

def cell6401 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 11, 14], ![60, 108, 252, 276, 348], 13089970/10^8, 153262247/10^8⟩
theorem cell6401_ok : cell6401.linearCheck = true ∨ cell6401.check = true :=
  Or.inl (by decide +kernel)

def cell6402 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 11, 15], ![60, 108, 252, 276, 372], 13089970/10^8, 129995673/10^8⟩
theorem cell6402_ok : cell6402.linearCheck = true ∨ cell6402.check = true :=
  Or.inl (by decide +kernel)

def cell6403 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 11, 20], ![60, 108, 252, 276, 492], 13089970/10^8, 152470786/10^8⟩
theorem cell6403_ok : cell6403.linearCheck = true ∨ cell6403.check = true :=
  Or.inl (by decide +kernel)

def cell6404 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 11, 21], ![60, 108, 252, 276, 516], 13089970/10^8, 178221205/10^8⟩
theorem cell6404_ok : cell6404.linearCheck = true ∨ cell6404.check = true :=
  Or.inl (by decide +kernel)

def cell6405 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 16, 20], ![60, 108, 252, 396, 492], 13089970/10^8, 149144886/10^8⟩
theorem cell6405_ok : cell6405.linearCheck = true ∨ cell6405.check = true :=
  Or.inl (by decide +kernel)

def cell6406 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 16, 21], ![60, 108, 252, 396, 516], 13089970/10^8, 170629445/10^8⟩
theorem cell6406_ok : cell6406.linearCheck = true ∨ cell6406.check = true :=
  Or.inl (by decide +kernel)

def cell6407 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 17, 20], ![60, 108, 252, 420, 492], 13089970/10^8, 173530840/10^8⟩
theorem cell6407_ok : cell6407.linearCheck = true ∨ cell6407.check = true :=
  Or.inl (by decide +kernel)

def cell6408 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 18, 18], ![60, 108, 252, 444, 444], 13089970/10^8, 151471728/10^8⟩
theorem cell6408_ok : cell6408.linearCheck = true ∨ cell6408.check = true :=
  Or.inl (by decide +kernel)

def cell6409 : QuadraticCell :=
  ⟨24, ![2, 4, 10, 18, 19], ![60, 108, 252, 444, 468], 13089970/10^8, 176536687/10^8⟩
theorem cell6409_ok : cell6409.linearCheck = true ∨ cell6409.check = true :=
  Or.inl (by decide +kernel)

def cell6410 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 11, 14], ![60, 108, 276, 276, 348], 13089970/10^8, 132827378/10^8⟩
theorem cell6410_ok : cell6410.linearCheck = true ∨ cell6410.check = true :=
  Or.inl (by decide +kernel)

def cell6411 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 11, 15], ![60, 108, 276, 276, 372], 13089970/10^8, 108324302/10^8⟩
theorem cell6411_ok : cell6411.linearCheck = true ∨ cell6411.check = true :=
  Or.inl (by decide +kernel)

def cell6412 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 11, 20], ![60, 108, 276, 276, 492], 13089970/10^8, 128208320/10^8⟩
theorem cell6412_ok : cell6412.linearCheck = true ∨ cell6412.check = true :=
  Or.inl (by decide +kernel)

def cell6413 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 11, 21], ![60, 108, 276, 276, 516], 13089970/10^8, 154183224/10^8⟩
theorem cell6413_ok : cell6413.linearCheck = true ∨ cell6413.check = true :=
  Or.inl (by decide +kernel)

def cell6414 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 16, 20], ![60, 108, 276, 396, 492], 13089970/10^8, 141170560/10^8⟩
theorem cell6414_ok : cell6414.linearCheck = true ∨ cell6414.check = true :=
  Or.inl (by decide +kernel)

def cell6415 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 16, 21], ![60, 108, 276, 396, 516], 13089970/10^8, 160059282/10^8⟩
theorem cell6415_ok : cell6415.linearCheck = true ∨ cell6415.check = true :=
  Or.inl (by decide +kernel)

def cell6416 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 17, 20], ![60, 108, 276, 420, 492], 13089970/10^8, 166726970/10^8⟩
theorem cell6416_ok : cell6416.linearCheck = true ∨ cell6416.check = true :=
  Or.inl (by decide +kernel)

def cell6417 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 17, 21], ![60, 108, 276, 420, 516], 13089970/10^8, 184849162/10^8⟩
theorem cell6417_ok : cell6417.linearCheck = true ∨ cell6417.check = true :=
  Or.inr (by decide +kernel)

def cell6418 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 18, 18], ![60, 108, 276, 444, 444], 13089970/10^8, 148057757/10^8⟩
theorem cell6418_ok : cell6418.linearCheck = true ∨ cell6418.check = true :=
  Or.inl (by decide +kernel)

def cell6419 : QuadraticCell :=
  ⟨24, ![2, 4, 11, 18, 19], ![60, 108, 276, 444, 468], 13089970/10^8, 171642458/10^8⟩
theorem cell6419_ok : cell6419.linearCheck = true ∨ cell6419.check = true :=
  Or.inl (by decide +kernel)

def cell6420 : QuadraticCell :=
  ⟨24, ![2, 4, 12, 16, 20], ![60, 108, 300, 396, 492], 13089970/10^8, 144543731/10^8⟩
theorem cell6420_ok : cell6420.linearCheck = true ∨ cell6420.check = true :=
  Or.inl (by decide +kernel)

def cell6421 : QuadraticCell :=
  ⟨24, ![2, 4, 12, 16, 21], ![60, 108, 300, 396, 516], 13089970/10^8, 160059282/10^8⟩
theorem cell6421_ok : cell6421.linearCheck = true ∨ cell6421.check = true :=
  Or.inl (by decide +kernel)

def cell6422 : QuadraticCell :=
  ⟨24, ![2, 4, 12, 17, 20], ![60, 108, 300, 420, 492], 13089970/10^8, 170629445/10^8⟩
theorem cell6422_ok : cell6422.linearCheck = true ∨ cell6422.check = true :=
  Or.inl (by decide +kernel)

def cell6423 : QuadraticCell :=
  ⟨24, ![2, 4, 12, 17, 21], ![60, 108, 300, 420, 516], 13089970/10^8, 185800900/10^8⟩
theorem cell6423_ok : cell6423.linearCheck = true ∨ cell6423.check = true :=
  Or.inr (by decide +kernel)

def cell6424 : QuadraticCell :=
  ⟨24, ![2, 4, 12, 18, 18], ![60, 108, 300, 444, 444], 13089970/10^8, 155794319/10^8⟩
theorem cell6424_ok : cell6424.linearCheck = true ∨ cell6424.check = true :=
  Or.inl (by decide +kernel)

def cell6425 : QuadraticCell :=
  ⟨24, ![2, 4, 12, 18, 19], ![60, 108, 300, 444, 468], 13089970/10^8, 177367251/10^8⟩
theorem cell6425_ok : cell6425.linearCheck = true ∨ cell6425.check = true :=
  Or.inl (by decide +kernel)

def cell6426 : QuadraticCell :=
  ⟨24, ![2, 4, 13, 16, 20], ![60, 108, 324, 396, 492], 13089970/10^8, 158334480/10^8⟩
theorem cell6426_ok : cell6426.linearCheck = true ∨ cell6426.check = true :=
  Or.inl (by decide +kernel)

def cell6427 : QuadraticCell :=
  ⟨24, ![2, 4, 13, 16, 21], ![60, 108, 324, 396, 516], 13089970/10^8, 170629445/10^8⟩
theorem cell6427_ok : cell6427.linearCheck = true ∨ cell6427.check = true :=
  Or.inl (by decide +kernel)

def cell6428 : QuadraticCell :=
  ⟨24, ![2, 4, 13, 17, 20], ![60, 108, 324, 420, 492], 13089970/10^8, 184317141/10^8⟩
theorem cell6428_ok : cell6428.linearCheck = true ∨ cell6428.check = true :=
  Or.inr (by decide +kernel)

def cell6429 : QuadraticCell :=
  ⟨24, ![2, 4, 13, 18, 18], ![60, 108, 324, 444, 444], 13089970/10^8, 172730409/10^8⟩
theorem cell6429_ok : cell6429.linearCheck = true ∨ cell6429.check = true :=
  Or.inl (by decide +kernel)

def cell6430 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 14, 20], ![60, 108, 348, 348, 492], 13089970/10^8, 129001250/10^8⟩
theorem cell6430_ok : cell6430.linearCheck = true ∨ cell6430.check = true :=
  Or.inl (by decide +kernel)

def cell6431 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 14, 21], ![60, 108, 348, 348, 516], 13089970/10^8, 141352039/10^8⟩
theorem cell6431_ok : cell6431.linearCheck = true ∨ cell6431.check = true :=
  Or.inl (by decide +kernel)

def cell6432 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 15, 20], ![60, 108, 348, 372, 492], 13089970/10^8, 153334709/10^8⟩
theorem cell6432_ok : cell6432.linearCheck = true ∨ cell6432.check = true :=
  Or.inl (by decide +kernel)

def cell6433 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 15, 21], ![60, 108, 348, 372, 516], 13089970/10^8, 163861556/10^8⟩
theorem cell6433_ok : cell6433.linearCheck = true ∨ cell6433.check = true :=
  Or.inl (by decide +kernel)

def cell6434 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 16, 18], ![60, 108, 348, 396, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell6434_ok : cell6434.linearCheck = true ∨ cell6434.check = true :=
  Or.inl (by decide +kernel)

def cell6435 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 16, 19], ![60, 108, 348, 396, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell6435_ok : cell6435.linearCheck = true ∨ cell6435.check = true :=
  Or.inl (by decide +kernel)

def cell6436 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 16, 20], ![60, 108, 348, 396, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell6436_ok : cell6436.linearCheck = true ∨ cell6436.check = true :=
  Or.inl (by decide +kernel)

def cell6437 : QuadraticCell :=
  ⟨24, ![2, 4, 14, 17, 18], ![60, 108, 348, 420, 444], 13089970/10^8, 174164177/10^8⟩
theorem cell6437_ok : cell6437.linearCheck = true ∨ cell6437.check = true :=
  Or.inl (by decide +kernel)

def cell6438 : QuadraticCell :=
  ⟨24, ![2, 4, 15, 15, 20], ![60, 108, 372, 372, 492], 13089970/10^8, 178170454/10^8⟩
theorem cell6438_ok : cell6438.linearCheck = true ∨ cell6438.check = true :=
  Or.inl (by decide +kernel)

def cell6439 : QuadraticCell :=
  ⟨24, ![2, 4, 15, 16, 18], ![60, 108, 372, 396, 444], 13089970/10^8, 176425568/10^8⟩
theorem cell6439_ok : cell6439.linearCheck = true ∨ cell6439.check = true :=
  Or.inl (by decide +kernel)

def cell6440 : QuadraticCell :=
  ⟨24, ![2, 4, 16, 20, 20], ![60, 108, 396, 492, 492], 13089970/10^8, 316571515/10^8⟩
theorem cell6440_ok : cell6440.linearCheck = true ∨ cell6440.check = true :=
  Or.inl (by decide +kernel)

def cell6441 : QuadraticCell :=
  ⟨24, ![2, 4, 17, 18, 21], ![60, 108, 420, 444, 516], 13089970/10^8, 315258311/10^8⟩
theorem cell6441_ok : cell6441.linearCheck = true ∨ cell6441.check = true :=
  Or.inl (by decide +kernel)

def cell6442 : QuadraticCell :=
  ⟨24, ![2, 4, 17, 19, 20], ![60, 108, 420, 468, 492], 13089970/10^8, 325671013/10^8⟩
theorem cell6442_ok : cell6442.linearCheck = true ∨ cell6442.check = true :=
  Or.inl (by decide +kernel)

def cell6443 : QuadraticCell :=
  ⟨24, ![2, 4, 17, 20, 20], ![60, 108, 420, 492, 492], 13089970/10^8, 342643833/10^8⟩
theorem cell6443_ok : cell6443.linearCheck = true ∨ cell6443.check = true :=
  Or.inl (by decide +kernel)

def cell6444 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 8, 10], ![60, 132, 132, 204, 252], 13089970/10^8, 380364441/10^8⟩
theorem cell6444_ok : cell6444.linearCheck = true ∨ cell6444.check = true :=
  Or.inl (by decide +kernel)

def cell6445 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 8, 11], ![60, 132, 132, 204, 276], 13089970/10^8, 354475008/10^8⟩
theorem cell6445_ok : cell6445.linearCheck = true ∨ cell6445.check = true :=
  Or.inl (by decide +kernel)

def cell6446 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 8, 12], ![60, 132, 132, 204, 300], 13089970/10^8, 328601981/10^8⟩
theorem cell6446_ok : cell6446.linearCheck = true ∨ cell6446.check = true :=
  Or.inl (by decide +kernel)

def cell6447 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 8, 13], ![60, 132, 132, 204, 324], 13089970/10^8, 304732181/10^8⟩
theorem cell6447_ok : cell6447.linearCheck = true ∨ cell6447.check = true :=
  Or.inr (by decide +kernel)

def cell6448 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 8, 20], ![60, 132, 132, 204, 492], 13089970/10^8, 330714962/10^8⟩
theorem cell6448_ok : cell6448.linearCheck = true ∨ cell6448.check = true :=
  Or.inl (by decide +kernel)

def cell6449 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 8, 21], ![60, 132, 132, 204, 516], 13089970/10^8, 356660005/10^8⟩
theorem cell6449_ok : cell6449.linearCheck = true ∨ cell6449.check = true :=
  Or.inl (by decide +kernel)

def cell6450 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 9, 10], ![60, 132, 132, 228, 252], 13089970/10^8, 359892520/10^8⟩
theorem cell6450_ok : cell6450.linearCheck = true ∨ cell6450.check = true :=
  Or.inl (by decide +kernel)

def cell6451 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 9, 11], ![60, 132, 132, 228, 276], 13089970/10^8, 334183203/10^8⟩
theorem cell6451_ok : cell6451.linearCheck = true ∨ cell6451.check = true :=
  Or.inl (by decide +kernel)

def cell6452 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 9, 12], ![60, 132, 132, 228, 300], 13089970/10^8, 308170256/10^8⟩
theorem cell6452_ok : cell6452.linearCheck = true ∨ cell6452.check = true :=
  Or.inr (by decide +kernel)

def cell6453 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 9, 20], ![60, 132, 132, 228, 492], 13089970/10^8, 304797275/10^8⟩
theorem cell6453_ok : cell6453.linearCheck = true ∨ cell6453.check = true :=
  Or.inr (by decide +kernel)

def cell6454 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 9, 21], ![60, 132, 132, 228, 516], 13089970/10^8, 330714962/10^8⟩
theorem cell6454_ok : cell6454.linearCheck = true ∨ cell6454.check = true :=
  Or.inl (by decide +kernel)

def cell6455 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 10, 10], ![60, 132, 132, 252, 252], 13089970/10^8, 336337224/10^8⟩
theorem cell6455_ok : cell6455.linearCheck = true ∨ cell6455.check = true :=
  Or.inl (by decide +kernel)

def cell6456 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 10, 11], ![60, 132, 132, 252, 276], 13089970/10^8, 310797427/10^8⟩
theorem cell6456_ok : cell6456.linearCheck = true ∨ cell6456.check = true :=
  Or.inl (by decide +kernel)

def cell6457 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 10, 21], ![60, 132, 132, 252, 516], 13089970/10^8, 304913903/10^8⟩
theorem cell6457_ok : cell6457.linearCheck = true ∨ cell6457.check = true :=
  Or.inr (by decide +kernel)

def cell6458 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 11, 15], ![60, 132, 132, 276, 372], 13089970/10^8, 198157997/10^8⟩
theorem cell6458_ok : cell6458.linearCheck = true ∨ cell6458.check = true :=
  Or.inr (by decide +kernel)

def cell6459 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 12, 14], ![60, 132, 132, 300, 348], 13089970/10^8, 187188111/10^8⟩
theorem cell6459_ok : cell6459.linearCheck = true ∨ cell6459.check = true :=
  Or.inr (by decide +kernel)

def cell6460 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 12, 15], ![60, 132, 132, 300, 372], 13089970/10^8, 172851361/10^8⟩
theorem cell6460_ok : cell6460.linearCheck = true ∨ cell6460.check = true :=
  Or.inl (by decide +kernel)

def cell6461 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 13, 13], ![60, 132, 132, 324, 324], 13089970/10^8, 183793829/10^8⟩
theorem cell6461_ok : cell6461.linearCheck = true ∨ cell6461.check = true :=
  Or.inr (by decide +kernel)

def cell6462 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 13, 14], ![60, 132, 132, 324, 348], 13089970/10^8, 163534269/10^8⟩
theorem cell6462_ok : cell6462.linearCheck = true ∨ cell6462.check = true :=
  Or.inl (by decide +kernel)

def cell6463 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 13, 15], ![60, 132, 132, 324, 372], 13089970/10^8, 150870890/10^8⟩
theorem cell6463_ok : cell6463.linearCheck = true ∨ cell6463.check = true :=
  Or.inl (by decide +kernel)

def cell6464 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 14, 16], ![60, 132, 132, 348, 396], 13089970/10^8, 137587594/10^8⟩
theorem cell6464_ok : cell6464.linearCheck = true ∨ cell6464.check = true :=
  Or.inl (by decide +kernel)

def cell6465 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 14, 17], ![60, 132, 132, 348, 420], 13089970/10^8, 150367962/10^8⟩
theorem cell6465_ok : cell6465.linearCheck = true ∨ cell6465.check = true :=
  Or.inl (by decide +kernel)

def cell6466 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 15, 16], ![60, 132, 132, 372, 396], 13089970/10^8, 137640587/10^8⟩
theorem cell6466_ok : cell6466.linearCheck = true ∨ cell6466.check = true :=
  Or.inl (by decide +kernel)

def cell6467 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 15, 17], ![60, 132, 132, 372, 420], 13089970/10^8, 154290224/10^8⟩
theorem cell6467_ok : cell6467.linearCheck = true ∨ cell6467.check = true :=
  Or.inl (by decide +kernel)

def cell6468 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 16, 16], ![60, 132, 132, 396, 396], 13089970/10^8, 148828648/10^8⟩
theorem cell6468_ok : cell6468.linearCheck = true ∨ cell6468.check = true :=
  Or.inl (by decide +kernel)

def cell6469 : QuadraticCell :=
  ⟨24, ![2, 5, 5, 16, 17], ![60, 132, 132, 396, 420], 13089970/10^8, 168306367/10^8⟩
theorem cell6469_ok : cell6469.linearCheck = true ∨ cell6469.check = true :=
  Or.inl (by decide +kernel)

def cell6470 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 6, 12], ![60, 132, 156, 156, 300], 13089970/10^8, 351724218/10^8⟩
theorem cell6470_ok : cell6470.linearCheck = true ∨ cell6470.check = true :=
  Or.inl (by decide +kernel)

def cell6471 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 6, 13], ![60, 132, 156, 156, 324], 13089970/10^8, 328461326/10^8⟩
theorem cell6471_ok : cell6471.linearCheck = true ∨ cell6471.check = true :=
  Or.inl (by decide +kernel)

def cell6472 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 6, 18], ![60, 132, 156, 156, 444], 13089970/10^8, 315163004/10^8⟩
theorem cell6472_ok : cell6472.linearCheck = true ∨ cell6472.check = true :=
  Or.inl (by decide +kernel)

def cell6473 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 6, 19], ![60, 132, 156, 156, 468], 13089970/10^8, 335492859/10^8⟩
theorem cell6473_ok : cell6473.linearCheck = true ∨ cell6473.check = true :=
  Or.inl (by decide +kernel)

def cell6474 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 7, 12], ![60, 132, 156, 180, 300], 13089970/10^8, 341086574/10^8⟩
theorem cell6474_ok : cell6474.linearCheck = true ∨ cell6474.check = true :=
  Or.inl (by decide +kernel)

def cell6475 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 7, 13], ![60, 132, 156, 180, 324], 13089970/10^8, 317044110/10^8⟩
theorem cell6475_ok : cell6475.linearCheck = true ∨ cell6475.check = true :=
  Or.inl (by decide +kernel)

def cell6476 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 7, 19], ![60, 132, 156, 180, 468], 13089970/10^8, 315163004/10^8⟩
theorem cell6476_ok : cell6476.linearCheck = true ∨ cell6476.check = true :=
  Or.inl (by decide +kernel)

def cell6477 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 8, 10], ![60, 132, 156, 204, 252], 13089970/10^8, 377669740/10^8⟩
theorem cell6477_ok : cell6477.linearCheck = true ∨ cell6477.check = true :=
  Or.inl (by decide +kernel)

def cell6478 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 8, 11], ![60, 132, 156, 204, 276], 13089970/10^8, 352083254/10^8⟩
theorem cell6478_ok : cell6478.linearCheck = true ∨ cell6478.check = true :=
  Or.inl (by decide +kernel)

def cell6479 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 8, 12], ![60, 132, 156, 204, 300], 13089970/10^8, 326020472/10^8⟩
theorem cell6479_ok : cell6479.linearCheck = true ∨ cell6479.check = true :=
  Or.inl (by decide +kernel)

def cell6480 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 8, 13], ![60, 132, 156, 204, 324], 13089970/10^8, 301361954/10^8⟩
theorem cell6480_ok : cell6480.linearCheck = true ∨ cell6480.check = true :=
  Or.inr (by decide +kernel)

def cell6481 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 8, 20], ![60, 132, 156, 204, 492], 13089970/10^8, 315163004/10^8⟩
theorem cell6481_ok : cell6481.linearCheck = true ∨ cell6481.check = true :=
  Or.inl (by decide +kernel)

def cell6482 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 8, 21], ![60, 132, 156, 204, 516], 13089970/10^8, 340878174/10^8⟩
theorem cell6482_ok : cell6482.linearCheck = true ∨ cell6482.check = true :=
  Or.inl (by decide +kernel)

def cell6483 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 9, 10], ![60, 132, 156, 228, 252], 13089970/10^8, 358390449/10^8⟩
theorem cell6483_ok : cell6483.linearCheck = true ∨ cell6483.check = true :=
  Or.inl (by decide +kernel)

def cell6484 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 9, 11], ![60, 132, 156, 228, 276], 13089970/10^8, 333094976/10^8⟩
theorem cell6484_ok : cell6484.linearCheck = true ∨ cell6484.check = true :=
  Or.inl (by decide +kernel)

def cell6485 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 9, 12], ![60, 132, 156, 228, 300], 13089970/10^8, 306989832/10^8⟩
theorem cell6485_ok : cell6485.linearCheck = true ∨ cell6485.check = true :=
  Or.inr (by decide +kernel)

def cell6486 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 9, 21], ![60, 132, 156, 228, 516], 13089970/10^8, 315163004/10^8⟩
theorem cell6486_ok : cell6486.linearCheck = true ∨ cell6486.check = true :=
  Or.inl (by decide +kernel)

def cell6487 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 10, 10], ![60, 132, 156, 252, 252], 13089970/10^8, 335745885/10^8⟩
theorem cell6487_ok : cell6487.linearCheck = true ∨ cell6487.check = true :=
  Or.inl (by decide +kernel)

def cell6488 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 10, 11], ![60, 132, 156, 252, 276], 13089970/10^8, 310725560/10^8⟩
theorem cell6488_ok : cell6488.linearCheck = true ∨ cell6488.check = true :=
  Or.inl (by decide +kernel)

def cell6489 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 11, 15], ![60, 132, 156, 276, 372], 13089970/10^8, 193847049/10^8⟩
theorem cell6489_ok : cell6489.linearCheck = true ∨ cell6489.check = true :=
  Or.inr (by decide +kernel)

def cell6490 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 11, 16], ![60, 132, 156, 276, 396], 13089970/10^8, 184651690/10^8⟩
theorem cell6490_ok : cell6490.linearCheck = true ∨ cell6490.check = true :=
  Or.inr (by decide +kernel)

def cell6491 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 11, 17], ![60, 132, 156, 276, 420], 13089970/10^8, 185639142/10^8⟩
theorem cell6491_ok : cell6491.linearCheck = true ∨ cell6491.check = true :=
  Or.inr (by decide +kernel)

def cell6492 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 11, 18], ![60, 132, 156, 276, 444], 13089970/10^8, 196592710/10^8⟩
theorem cell6492_ok : cell6492.linearCheck = true ∨ cell6492.check = true :=
  Or.inr (by decide +kernel)

def cell6493 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 12, 14], ![60, 132, 156, 300, 348], 13089970/10^8, 185238329/10^8⟩
theorem cell6493_ok : cell6493.linearCheck = true ∨ cell6493.check = true :=
  Or.inr (by decide +kernel)

def cell6494 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 12, 15], ![60, 132, 156, 300, 372], 13089970/10^8, 167891869/10^8⟩
theorem cell6494_ok : cell6494.linearCheck = true ∨ cell6494.check = true :=
  Or.inl (by decide +kernel)

def cell6495 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 13, 13], ![60, 132, 156, 324, 324], 13089970/10^8, 182709450/10^8⟩
theorem cell6495_ok : cell6495.linearCheck = true ∨ cell6495.check = true :=
  Or.inr (by decide +kernel)

def cell6496 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 13, 14], ![60, 132, 156, 324, 348], 13089970/10^8, 160201577/10^8⟩
theorem cell6496_ok : cell6496.linearCheck = true ∨ cell6496.check = true :=
  Or.inl (by decide +kernel)

def cell6497 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 13, 15], ![60, 132, 156, 324, 372], 13089970/10^8, 143942177/10^8⟩
theorem cell6497_ok : cell6497.linearCheck = true ∨ cell6497.check = true :=
  Or.inl (by decide +kernel)

def cell6498 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 14, 18], ![60, 132, 156, 348, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell6498_ok : cell6498.linearCheck = true ∨ cell6498.check = true :=
  Or.inl (by decide +kernel)

def cell6499 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 14, 19], ![60, 132, 156, 348, 468], 13089970/10^8, 174164177/10^8⟩
theorem cell6499_ok : cell6499.linearCheck = true ∨ cell6499.check = true :=
  Or.inl (by decide +kernel)

def cell6500 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 14, 20], ![60, 132, 156, 348, 492], 13089970/10^8, 200077739/10^8⟩
theorem cell6500_ok : cell6500.linearCheck = true ∨ cell6500.check = true :=
  Or.inr (by decide +kernel)

def cell6501 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 15, 18], ![60, 132, 156, 372, 444], 13089970/10^8, 154290224/10^8⟩
theorem cell6501_ok : cell6501.linearCheck = true ∨ cell6501.check = true :=
  Or.inl (by decide +kernel)

def cell6502 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 15, 19], ![60, 132, 156, 372, 468], 13089970/10^8, 179470313/10^8⟩
theorem cell6502_ok : cell6502.linearCheck = true ∨ cell6502.check = true :=
  Or.inl (by decide +kernel)

def cell6503 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 16, 16], ![60, 132, 156, 396, 396], 13089970/10^8, 126890963/10^8⟩
theorem cell6503_ok : cell6503.linearCheck = true ∨ cell6503.check = true :=
  Or.inl (by decide +kernel)

def cell6504 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 16, 17], ![60, 132, 156, 396, 420], 13089970/10^8, 144782107/10^8⟩
theorem cell6504_ok : cell6504.linearCheck = true ∨ cell6504.check = true :=
  Or.inl (by decide +kernel)

def cell6505 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 16, 18], ![60, 132, 156, 396, 444], 13089970/10^8, 168306367/10^8⟩
theorem cell6505_ok : cell6505.linearCheck = true ∨ cell6505.check = true :=
  Or.inl (by decide +kernel)

def cell6506 : QuadraticCell :=
  ⟨24, ![2, 5, 6, 17, 17], ![60, 132, 156, 420, 420], 13089970/10^8, 164879857/10^8⟩
theorem cell6506_ok : cell6506.linearCheck = true ∨ cell6506.check = true :=
  Or.inl (by decide +kernel)

def cell6507 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 7, 12], ![60, 132, 180, 180, 300], 13089970/10^8, 332164331/10^8⟩
theorem cell6507_ok : cell6507.linearCheck = true ∨ cell6507.check = true :=
  Or.inl (by decide +kernel)

def cell6508 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 7, 13], ![60, 132, 180, 180, 324], 13089970/10^8, 307424885/10^8⟩
theorem cell6508_ok : cell6508.linearCheck = true ∨ cell6508.check = true :=
  Or.inr (by decide +kernel)

def cell6509 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 8, 10], ![60, 132, 180, 204, 252], 13089970/10^8, 370013249/10^8⟩
theorem cell6509_ok : cell6509.linearCheck = true ∨ cell6509.check = true :=
  Or.inl (by decide +kernel)

def cell6510 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 8, 11], ![60, 132, 180, 204, 276], 13089970/10^8, 344847028/10^8⟩
theorem cell6510_ok : cell6510.linearCheck = true ∨ cell6510.check = true :=
  Or.inl (by decide +kernel)

def cell6511 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 8, 12], ![60, 132, 180, 204, 300], 13089970/10^8, 318745926/10^8⟩
theorem cell6511_ok : cell6511.linearCheck = true ∨ cell6511.check = true :=
  Or.inl (by decide +kernel)

def cell6512 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 8, 21], ![60, 132, 180, 204, 516], 13089970/10^8, 321174086/10^8⟩
theorem cell6512_ok : cell6512.linearCheck = true ∨ cell6512.check = true :=
  Or.inl (by decide +kernel)

def cell6513 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 9, 10], ![60, 132, 180, 228, 252], 13089970/10^8, 351993536/10^8⟩
theorem cell6513_ok : cell6513.linearCheck = true ∨ cell6513.check = true :=
  Or.inl (by decide +kernel)

def cell6514 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 9, 11], ![60, 132, 180, 228, 276], 13089970/10^8, 327245294/10^8⟩
theorem cell6514_ok : cell6514.linearCheck = true ∨ cell6514.check = true :=
  Or.inl (by decide +kernel)

def cell6515 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 10, 10], ![60, 132, 180, 252, 252], 13089970/10^8, 330370698/10^8⟩
theorem cell6515_ok : cell6515.linearCheck = true ∨ cell6515.check = true :=
  Or.inl (by decide +kernel)

def cell6516 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 10, 11], ![60, 132, 180, 252, 276], 13089970/10^8, 306025090/10^8⟩
theorem cell6516_ok : cell6516.linearCheck = true ∨ cell6516.check = true :=
  Or.inr (by decide +kernel)

def cell6517 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 10, 16], ![60, 132, 180, 252, 396], 13089970/10^8, 199672341/10^8⟩
theorem cell6517_ok : cell6517.linearCheck = true ∨ cell6517.check = true :=
  Or.inr (by decide +kernel)

def cell6518 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 10, 17], ![60, 132, 180, 252, 420], 13089970/10^8, 197621669/10^8⟩
theorem cell6518_ok : cell6518.linearCheck = true ∨ cell6518.check = true :=
  Or.inr (by decide +kernel)

def cell6519 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 11, 15], ![60, 132, 180, 276, 372], 13089970/10^8, 186219388/10^8⟩
theorem cell6519_ok : cell6519.linearCheck = true ∨ cell6519.check = true :=
  Or.inr (by decide +kernel)

def cell6520 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 11, 16], ![60, 132, 180, 276, 396], 13089970/10^8, 173877733/10^8⟩
theorem cell6520_ok : cell6520.linearCheck = true ∨ cell6520.check = true :=
  Or.inl (by decide +kernel)

def cell6521 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 11, 17], ![60, 132, 180, 276, 420], 13089970/10^8, 171518939/10^8⟩
theorem cell6521_ok : cell6521.linearCheck = true ∨ cell6521.check = true :=
  Or.inl (by decide +kernel)

def cell6522 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 11, 18], ![60, 132, 180, 276, 444], 13089970/10^8, 179691468/10^8⟩
theorem cell6522_ok : cell6522.linearCheck = true ∨ cell6522.check = true :=
  Or.inr (by decide +kernel)

def cell6523 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 12, 14], ![60, 132, 180, 300, 348], 13089970/10^8, 180134578/10^8⟩
theorem cell6523_ok : cell6523.linearCheck = true ∨ cell6523.check = true :=
  Or.inr (by decide +kernel)

def cell6524 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 12, 15], ![60, 132, 180, 300, 372], 13089970/10^8, 160129397/10^8⟩
theorem cell6524_ok : cell6524.linearCheck = true ∨ cell6524.check = true :=
  Or.inl (by decide +kernel)

def cell6525 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 13, 13], ![60, 132, 180, 324, 324], 13089970/10^8, 178523759/10^8⟩
theorem cell6525_ok : cell6525.linearCheck = true ∨ cell6525.check = true :=
  Or.inl (by decide +kernel)

def cell6526 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 13, 14], ![60, 132, 180, 324, 348], 13089970/10^8, 154271750/10^8⟩
theorem cell6526_ok : cell6526.linearCheck = true ∨ cell6526.check = true :=
  Or.inl (by decide +kernel)

def cell6527 : QuadraticCell :=
  ⟨24, ![2, 5, 7, 13, 15], ![60, 132, 180, 324, 372], 13089970/10^8, 134807620/10^8⟩
theorem cell6527_ok : cell6527.linearCheck = true ∨ cell6527.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell6144, cell6145, cell6146, cell6147, cell6148, cell6149, cell6150, cell6151, cell6152, cell6153, cell6154, cell6155]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6144_ok
  · exact cell6145_ok
  · exact cell6146_ok
  · exact cell6147_ok
  · exact cell6148_ok
  · exact cell6149_ok
  · exact cell6150_ok
  · exact cell6151_ok
  · exact cell6152_ok
  · exact cell6153_ok
  · exact cell6154_ok
  · exact cell6155_ok

def part1 : List QuadraticCell := [cell6156, cell6157, cell6158, cell6159, cell6160, cell6161, cell6162, cell6163, cell6164, cell6165, cell6166, cell6167]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6156_ok
  · exact cell6157_ok
  · exact cell6158_ok
  · exact cell6159_ok
  · exact cell6160_ok
  · exact cell6161_ok
  · exact cell6162_ok
  · exact cell6163_ok
  · exact cell6164_ok
  · exact cell6165_ok
  · exact cell6166_ok
  · exact cell6167_ok

def part2 : List QuadraticCell := [cell6168, cell6169, cell6170, cell6171, cell6172, cell6173, cell6174, cell6175, cell6176, cell6177, cell6178, cell6179]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6168_ok
  · exact cell6169_ok
  · exact cell6170_ok
  · exact cell6171_ok
  · exact cell6172_ok
  · exact cell6173_ok
  · exact cell6174_ok
  · exact cell6175_ok
  · exact cell6176_ok
  · exact cell6177_ok
  · exact cell6178_ok
  · exact cell6179_ok

def part3 : List QuadraticCell := [cell6180, cell6181, cell6182, cell6183, cell6184, cell6185, cell6186, cell6187, cell6188, cell6189, cell6190, cell6191]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6180_ok
  · exact cell6181_ok
  · exact cell6182_ok
  · exact cell6183_ok
  · exact cell6184_ok
  · exact cell6185_ok
  · exact cell6186_ok
  · exact cell6187_ok
  · exact cell6188_ok
  · exact cell6189_ok
  · exact cell6190_ok
  · exact cell6191_ok

def part4 : List QuadraticCell := [cell6192, cell6193, cell6194, cell6195, cell6196, cell6197, cell6198, cell6199, cell6200, cell6201, cell6202, cell6203]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6192_ok
  · exact cell6193_ok
  · exact cell6194_ok
  · exact cell6195_ok
  · exact cell6196_ok
  · exact cell6197_ok
  · exact cell6198_ok
  · exact cell6199_ok
  · exact cell6200_ok
  · exact cell6201_ok
  · exact cell6202_ok
  · exact cell6203_ok

def part5 : List QuadraticCell := [cell6204, cell6205, cell6206, cell6207, cell6208, cell6209, cell6210, cell6211, cell6212, cell6213, cell6214, cell6215]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6204_ok
  · exact cell6205_ok
  · exact cell6206_ok
  · exact cell6207_ok
  · exact cell6208_ok
  · exact cell6209_ok
  · exact cell6210_ok
  · exact cell6211_ok
  · exact cell6212_ok
  · exact cell6213_ok
  · exact cell6214_ok
  · exact cell6215_ok

def part6 : List QuadraticCell := [cell6216, cell6217, cell6218, cell6219, cell6220, cell6221, cell6222, cell6223, cell6224, cell6225, cell6226, cell6227]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6216_ok
  · exact cell6217_ok
  · exact cell6218_ok
  · exact cell6219_ok
  · exact cell6220_ok
  · exact cell6221_ok
  · exact cell6222_ok
  · exact cell6223_ok
  · exact cell6224_ok
  · exact cell6225_ok
  · exact cell6226_ok
  · exact cell6227_ok

def part7 : List QuadraticCell := [cell6228, cell6229, cell6230, cell6231, cell6232, cell6233, cell6234, cell6235, cell6236, cell6237, cell6238, cell6239]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6228_ok
  · exact cell6229_ok
  · exact cell6230_ok
  · exact cell6231_ok
  · exact cell6232_ok
  · exact cell6233_ok
  · exact cell6234_ok
  · exact cell6235_ok
  · exact cell6236_ok
  · exact cell6237_ok
  · exact cell6238_ok
  · exact cell6239_ok

def part8 : List QuadraticCell := [cell6240, cell6241, cell6242, cell6243, cell6244, cell6245, cell6246, cell6247, cell6248, cell6249, cell6250, cell6251]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6240_ok
  · exact cell6241_ok
  · exact cell6242_ok
  · exact cell6243_ok
  · exact cell6244_ok
  · exact cell6245_ok
  · exact cell6246_ok
  · exact cell6247_ok
  · exact cell6248_ok
  · exact cell6249_ok
  · exact cell6250_ok
  · exact cell6251_ok

def part9 : List QuadraticCell := [cell6252, cell6253, cell6254, cell6255, cell6256, cell6257, cell6258, cell6259, cell6260, cell6261, cell6262, cell6263]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6252_ok
  · exact cell6253_ok
  · exact cell6254_ok
  · exact cell6255_ok
  · exact cell6256_ok
  · exact cell6257_ok
  · exact cell6258_ok
  · exact cell6259_ok
  · exact cell6260_ok
  · exact cell6261_ok
  · exact cell6262_ok
  · exact cell6263_ok

def part10 : List QuadraticCell := [cell6264, cell6265, cell6266, cell6267, cell6268, cell6269, cell6270, cell6271, cell6272, cell6273, cell6274, cell6275]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6264_ok
  · exact cell6265_ok
  · exact cell6266_ok
  · exact cell6267_ok
  · exact cell6268_ok
  · exact cell6269_ok
  · exact cell6270_ok
  · exact cell6271_ok
  · exact cell6272_ok
  · exact cell6273_ok
  · exact cell6274_ok
  · exact cell6275_ok

def part11 : List QuadraticCell := [cell6276, cell6277, cell6278, cell6279, cell6280, cell6281, cell6282, cell6283, cell6284, cell6285, cell6286, cell6287]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6276_ok
  · exact cell6277_ok
  · exact cell6278_ok
  · exact cell6279_ok
  · exact cell6280_ok
  · exact cell6281_ok
  · exact cell6282_ok
  · exact cell6283_ok
  · exact cell6284_ok
  · exact cell6285_ok
  · exact cell6286_ok
  · exact cell6287_ok

def part12 : List QuadraticCell := [cell6288, cell6289, cell6290, cell6291, cell6292, cell6293, cell6294, cell6295, cell6296, cell6297, cell6298, cell6299]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6288_ok
  · exact cell6289_ok
  · exact cell6290_ok
  · exact cell6291_ok
  · exact cell6292_ok
  · exact cell6293_ok
  · exact cell6294_ok
  · exact cell6295_ok
  · exact cell6296_ok
  · exact cell6297_ok
  · exact cell6298_ok
  · exact cell6299_ok

def part13 : List QuadraticCell := [cell6300, cell6301, cell6302, cell6303, cell6304, cell6305, cell6306, cell6307, cell6308, cell6309, cell6310, cell6311]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6300_ok
  · exact cell6301_ok
  · exact cell6302_ok
  · exact cell6303_ok
  · exact cell6304_ok
  · exact cell6305_ok
  · exact cell6306_ok
  · exact cell6307_ok
  · exact cell6308_ok
  · exact cell6309_ok
  · exact cell6310_ok
  · exact cell6311_ok

def part14 : List QuadraticCell := [cell6312, cell6313, cell6314, cell6315, cell6316, cell6317, cell6318, cell6319, cell6320, cell6321, cell6322, cell6323]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6312_ok
  · exact cell6313_ok
  · exact cell6314_ok
  · exact cell6315_ok
  · exact cell6316_ok
  · exact cell6317_ok
  · exact cell6318_ok
  · exact cell6319_ok
  · exact cell6320_ok
  · exact cell6321_ok
  · exact cell6322_ok
  · exact cell6323_ok

def part15 : List QuadraticCell := [cell6324, cell6325, cell6326, cell6327, cell6328, cell6329, cell6330, cell6331, cell6332, cell6333, cell6334, cell6335]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6324_ok
  · exact cell6325_ok
  · exact cell6326_ok
  · exact cell6327_ok
  · exact cell6328_ok
  · exact cell6329_ok
  · exact cell6330_ok
  · exact cell6331_ok
  · exact cell6332_ok
  · exact cell6333_ok
  · exact cell6334_ok
  · exact cell6335_ok

def part16 : List QuadraticCell := [cell6336, cell6337, cell6338, cell6339, cell6340, cell6341, cell6342, cell6343, cell6344, cell6345, cell6346, cell6347]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6336_ok
  · exact cell6337_ok
  · exact cell6338_ok
  · exact cell6339_ok
  · exact cell6340_ok
  · exact cell6341_ok
  · exact cell6342_ok
  · exact cell6343_ok
  · exact cell6344_ok
  · exact cell6345_ok
  · exact cell6346_ok
  · exact cell6347_ok

def part17 : List QuadraticCell := [cell6348, cell6349, cell6350, cell6351, cell6352, cell6353, cell6354, cell6355, cell6356, cell6357, cell6358, cell6359]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6348_ok
  · exact cell6349_ok
  · exact cell6350_ok
  · exact cell6351_ok
  · exact cell6352_ok
  · exact cell6353_ok
  · exact cell6354_ok
  · exact cell6355_ok
  · exact cell6356_ok
  · exact cell6357_ok
  · exact cell6358_ok
  · exact cell6359_ok

def part18 : List QuadraticCell := [cell6360, cell6361, cell6362, cell6363, cell6364, cell6365, cell6366, cell6367, cell6368, cell6369, cell6370, cell6371]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6360_ok
  · exact cell6361_ok
  · exact cell6362_ok
  · exact cell6363_ok
  · exact cell6364_ok
  · exact cell6365_ok
  · exact cell6366_ok
  · exact cell6367_ok
  · exact cell6368_ok
  · exact cell6369_ok
  · exact cell6370_ok
  · exact cell6371_ok

def part19 : List QuadraticCell := [cell6372, cell6373, cell6374, cell6375, cell6376, cell6377, cell6378, cell6379, cell6380, cell6381, cell6382, cell6383]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6372_ok
  · exact cell6373_ok
  · exact cell6374_ok
  · exact cell6375_ok
  · exact cell6376_ok
  · exact cell6377_ok
  · exact cell6378_ok
  · exact cell6379_ok
  · exact cell6380_ok
  · exact cell6381_ok
  · exact cell6382_ok
  · exact cell6383_ok

def part20 : List QuadraticCell := [cell6384, cell6385, cell6386, cell6387, cell6388, cell6389, cell6390, cell6391, cell6392, cell6393, cell6394, cell6395]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6384_ok
  · exact cell6385_ok
  · exact cell6386_ok
  · exact cell6387_ok
  · exact cell6388_ok
  · exact cell6389_ok
  · exact cell6390_ok
  · exact cell6391_ok
  · exact cell6392_ok
  · exact cell6393_ok
  · exact cell6394_ok
  · exact cell6395_ok

def part21 : List QuadraticCell := [cell6396, cell6397, cell6398, cell6399, cell6400, cell6401, cell6402, cell6403, cell6404, cell6405, cell6406, cell6407]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6396_ok
  · exact cell6397_ok
  · exact cell6398_ok
  · exact cell6399_ok
  · exact cell6400_ok
  · exact cell6401_ok
  · exact cell6402_ok
  · exact cell6403_ok
  · exact cell6404_ok
  · exact cell6405_ok
  · exact cell6406_ok
  · exact cell6407_ok

def part22 : List QuadraticCell := [cell6408, cell6409, cell6410, cell6411, cell6412, cell6413, cell6414, cell6415, cell6416, cell6417, cell6418, cell6419]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6408_ok
  · exact cell6409_ok
  · exact cell6410_ok
  · exact cell6411_ok
  · exact cell6412_ok
  · exact cell6413_ok
  · exact cell6414_ok
  · exact cell6415_ok
  · exact cell6416_ok
  · exact cell6417_ok
  · exact cell6418_ok
  · exact cell6419_ok

def part23 : List QuadraticCell := [cell6420, cell6421, cell6422, cell6423, cell6424, cell6425, cell6426, cell6427, cell6428, cell6429, cell6430, cell6431]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6420_ok
  · exact cell6421_ok
  · exact cell6422_ok
  · exact cell6423_ok
  · exact cell6424_ok
  · exact cell6425_ok
  · exact cell6426_ok
  · exact cell6427_ok
  · exact cell6428_ok
  · exact cell6429_ok
  · exact cell6430_ok
  · exact cell6431_ok

def part24 : List QuadraticCell := [cell6432, cell6433, cell6434, cell6435, cell6436, cell6437, cell6438, cell6439, cell6440, cell6441, cell6442, cell6443]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6432_ok
  · exact cell6433_ok
  · exact cell6434_ok
  · exact cell6435_ok
  · exact cell6436_ok
  · exact cell6437_ok
  · exact cell6438_ok
  · exact cell6439_ok
  · exact cell6440_ok
  · exact cell6441_ok
  · exact cell6442_ok
  · exact cell6443_ok

def part25 : List QuadraticCell := [cell6444, cell6445, cell6446, cell6447, cell6448, cell6449, cell6450, cell6451, cell6452, cell6453, cell6454, cell6455]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6444_ok
  · exact cell6445_ok
  · exact cell6446_ok
  · exact cell6447_ok
  · exact cell6448_ok
  · exact cell6449_ok
  · exact cell6450_ok
  · exact cell6451_ok
  · exact cell6452_ok
  · exact cell6453_ok
  · exact cell6454_ok
  · exact cell6455_ok

def part26 : List QuadraticCell := [cell6456, cell6457, cell6458, cell6459, cell6460, cell6461, cell6462, cell6463, cell6464, cell6465, cell6466, cell6467]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6456_ok
  · exact cell6457_ok
  · exact cell6458_ok
  · exact cell6459_ok
  · exact cell6460_ok
  · exact cell6461_ok
  · exact cell6462_ok
  · exact cell6463_ok
  · exact cell6464_ok
  · exact cell6465_ok
  · exact cell6466_ok
  · exact cell6467_ok

def part27 : List QuadraticCell := [cell6468, cell6469, cell6470, cell6471, cell6472, cell6473, cell6474, cell6475, cell6476, cell6477, cell6478, cell6479]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6468_ok
  · exact cell6469_ok
  · exact cell6470_ok
  · exact cell6471_ok
  · exact cell6472_ok
  · exact cell6473_ok
  · exact cell6474_ok
  · exact cell6475_ok
  · exact cell6476_ok
  · exact cell6477_ok
  · exact cell6478_ok
  · exact cell6479_ok

def part28 : List QuadraticCell := [cell6480, cell6481, cell6482, cell6483, cell6484, cell6485, cell6486, cell6487, cell6488, cell6489, cell6490, cell6491]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6480_ok
  · exact cell6481_ok
  · exact cell6482_ok
  · exact cell6483_ok
  · exact cell6484_ok
  · exact cell6485_ok
  · exact cell6486_ok
  · exact cell6487_ok
  · exact cell6488_ok
  · exact cell6489_ok
  · exact cell6490_ok
  · exact cell6491_ok

def part29 : List QuadraticCell := [cell6492, cell6493, cell6494, cell6495, cell6496, cell6497, cell6498, cell6499, cell6500, cell6501, cell6502, cell6503]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6492_ok
  · exact cell6493_ok
  · exact cell6494_ok
  · exact cell6495_ok
  · exact cell6496_ok
  · exact cell6497_ok
  · exact cell6498_ok
  · exact cell6499_ok
  · exact cell6500_ok
  · exact cell6501_ok
  · exact cell6502_ok
  · exact cell6503_ok

def part30 : List QuadraticCell := [cell6504, cell6505, cell6506, cell6507, cell6508, cell6509, cell6510, cell6511, cell6512, cell6513, cell6514, cell6515]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6504_ok
  · exact cell6505_ok
  · exact cell6506_ok
  · exact cell6507_ok
  · exact cell6508_ok
  · exact cell6509_ok
  · exact cell6510_ok
  · exact cell6511_ok
  · exact cell6512_ok
  · exact cell6513_ok
  · exact cell6514_ok
  · exact cell6515_ok

def part31 : List QuadraticCell := [cell6516, cell6517, cell6518, cell6519, cell6520, cell6521, cell6522, cell6523, cell6524, cell6525, cell6526, cell6527]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6516_ok
  · exact cell6517_ok
  · exact cell6518_ok
  · exact cell6519_ok
  · exact cell6520_ok
  · exact cell6521_ok
  · exact cell6522_ok
  · exact cell6523_ok
  · exact cell6524_ok
  · exact cell6525_ok
  · exact cell6526_ok
  · exact cell6527_ok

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
end Profiles24_6144_6528
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_6144_6528.all_physical
