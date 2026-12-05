module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_9216_9600

def cell9216 : QuadraticCell :=
  ⟨48, ![4, 14, 14, 35, 42], ![54, 174, 174, 426, 510], 6544985/10^8, 203552186/10^8⟩
theorem cell9216_ok : cell9216.linearCheck = true ∨ cell9216.check = true :=
  Or.inl (by decide +kernel)

def cell9217 : QuadraticCell :=
  ⟨48, ![4, 14, 14, 36, 42], ![54, 174, 174, 438, 510], 6544985/10^8, 215661543/10^8⟩
theorem cell9217_ok : cell9217.linearCheck = true ∨ cell9217.check = true :=
  Or.inr (by decide +kernel)

def cell9218 : QuadraticCell :=
  ⟨48, ![4, 14, 15, 34, 42], ![54, 174, 186, 414, 510], 6544985/10^8, 179315901/10^8⟩
theorem cell9218_ok : cell9218.linearCheck = true ∨ cell9218.check = true :=
  Or.inl (by decide +kernel)

def cell9219 : QuadraticCell :=
  ⟨48, ![4, 14, 15, 35, 42], ![54, 174, 186, 426, 510], 6544985/10^8, 190471909/10^8⟩
theorem cell9219_ok : cell9219.linearCheck = true ∨ cell9219.check = true :=
  Or.inl (by decide +kernel)

def cell9220 : QuadraticCell :=
  ⟨48, ![4, 14, 15, 36, 42], ![54, 174, 186, 438, 510], 6544985/10^8, 202582824/10^8⟩
theorem cell9220_ok : cell9220.linearCheck = true ∨ cell9220.check = true :=
  Or.inl (by decide +kernel)

def cell9221 : QuadraticCell :=
  ⟨48, ![4, 14, 15, 37, 42], ![54, 174, 186, 450, 510], 6544985/10^8, 215298630/10^8⟩
theorem cell9221_ok : cell9221.linearCheck = true ∨ cell9221.check = true :=
  Or.inr (by decide +kernel)

def cell9222 : QuadraticCell :=
  ⟨48, ![4, 15, 15, 34, 42], ![54, 186, 186, 414, 510], 6544985/10^8, 166249248/10^8⟩
theorem cell9222_ok : cell9222.linearCheck = true ∨ cell9222.check = true :=
  Or.inl (by decide +kernel)

def cell9223 : QuadraticCell :=
  ⟨48, ![4, 15, 15, 35, 42], ![54, 186, 186, 426, 510], 6544985/10^8, 177391684/10^8⟩
theorem cell9223_ok : cell9223.linearCheck = true ∨ cell9223.check = true :=
  Or.inl (by decide +kernel)

def cell9224 : QuadraticCell :=
  ⟨48, ![4, 15, 15, 36, 42], ![54, 186, 186, 438, 510], 6544985/10^8, 189504367/10^8⟩
theorem cell9224_ok : cell9224.linearCheck = true ∨ cell9224.check = true :=
  Or.inl (by decide +kernel)

def cell9225 : QuadraticCell :=
  ⟨48, ![4, 15, 15, 37, 42], ![54, 186, 186, 450, 510], 6544985/10^8, 202225270/10^8⟩
theorem cell9225_ok : cell9225.linearCheck = true ∨ cell9225.check = true :=
  Or.inl (by decide +kernel)

def cell9226 : QuadraticCell :=
  ⟨48, ![4, 17, 17, 42, 42], ![54, 210, 210, 510, 510], 6544985/10^8, 214814518/10^8⟩
theorem cell9226_ok : cell9226.linearCheck = true ∨ cell9226.check = true :=
  Or.inr (by decide +kernel)

def cell9227 : QuadraticCell :=
  ⟨48, ![4, 18, 18, 25, 25], ![54, 222, 222, 306, 306], 6544985/10^8, 220720096/10^8⟩
theorem cell9227_ok : cell9227.linearCheck = true ∨ cell9227.check = true :=
  Or.inr (by decide +kernel)

def cell9228 : QuadraticCell :=
  ⟨48, ![4, 18, 19, 25, 25], ![54, 222, 234, 306, 306], 6544985/10^8, 220023153/10^8⟩
theorem cell9228_ok : cell9228.linearCheck = true ∨ cell9228.check = true :=
  Or.inr (by decide +kernel)

def cell9229 : QuadraticCell :=
  ⟨48, ![4, 19, 19, 25, 25], ![54, 234, 234, 306, 306], 6544985/10^8, 220102750/10^8⟩
theorem cell9229_ok : cell9229.linearCheck = true ∨ cell9229.check = true :=
  Or.inr (by decide +kernel)

def cell9230 : QuadraticCell :=
  ⟨48, ![4, 24, 34, 37, 40], ![54, 294, 414, 450, 486], 6544985/10^8, 268943266/10^8⟩
theorem cell9230_ok : cell9230.linearCheck = true ∨ cell9230.check = true :=
  Or.inr (by decide +kernel)

def cell9231 : QuadraticCell :=
  ⟨48, ![4, 24, 35, 36, 40], ![54, 294, 426, 438, 486], 6544985/10^8, 271872907/10^8⟩
theorem cell9231_ok : cell9231.linearCheck = true ∨ cell9231.check = true :=
  Or.inr (by decide +kernel)

def cell9232 : QuadraticCell :=
  ⟨48, ![4, 24, 35, 36, 41], ![54, 294, 426, 438, 498], 6544985/10^8, 270642407/10^8⟩
theorem cell9232_ok : cell9232.linearCheck = true ∨ cell9232.check = true :=
  Or.inr (by decide +kernel)

def cell9233 : QuadraticCell :=
  ⟨48, ![4, 24, 35, 37, 40], ![54, 294, 426, 450, 486], 6544985/10^8, 277292501/10^8⟩
theorem cell9233_ok : cell9233.linearCheck = true ∨ cell9233.check = true :=
  Or.inr (by decide +kernel)

def cell9234 : QuadraticCell :=
  ⟨48, ![4, 24, 35, 37, 41], ![54, 294, 426, 450, 498], 6544985/10^8, 276622350/10^8⟩
theorem cell9234_ok : cell9234.linearCheck = true ∨ cell9234.check = true :=
  Or.inr (by decide +kernel)

def cell9235 : QuadraticCell :=
  ⟨48, ![4, 25, 34, 35, 40], ![54, 306, 414, 426, 486], 6544985/10^8, 270434369/10^8⟩
theorem cell9235_ok : cell9235.linearCheck = true ∨ cell9235.check = true :=
  Or.inr (by decide +kernel)

def cell9236 : QuadraticCell :=
  ⟨48, ![4, 25, 34, 36, 40], ![54, 306, 414, 438, 486], 6544985/10^8, 276230529/10^8⟩
theorem cell9236_ok : cell9236.linearCheck = true ∨ cell9236.check = true :=
  Or.inr (by decide +kernel)

def cell9237 : QuadraticCell :=
  ⟨48, ![4, 25, 34, 36, 41], ![54, 306, 414, 438, 498], 6544985/10^8, 274267500/10^8⟩
theorem cell9237_ok : cell9237.linearCheck = true ∨ cell9237.check = true :=
  Or.inr (by decide +kernel)

def cell9238 : QuadraticCell :=
  ⟨48, ![4, 25, 34, 37, 40], ![54, 306, 414, 450, 486], 6544985/10^8, 280978671/10^8⟩
theorem cell9238_ok : cell9238.linearCheck = true ∨ cell9238.check = true :=
  Or.inl (by decide +kernel)

def cell9239 : QuadraticCell :=
  ⟨48, ![4, 25, 34, 37, 41], ![54, 306, 414, 450, 498], 6544985/10^8, 279579556/10^8⟩
theorem cell9239_ok : cell9239.linearCheck = true ∨ cell9239.check = true :=
  Or.inl (by decide +kernel)

def cell9240 : QuadraticCell :=
  ⟨48, ![4, 25, 35, 35, 40], ![54, 306, 426, 426, 486], 6544985/10^8, 277694337/10^8⟩
theorem cell9240_ok : cell9240.linearCheck = true ∨ cell9240.check = true :=
  Or.inl (by decide +kernel)

def cell9241 : QuadraticCell :=
  ⟨48, ![4, 25, 35, 35, 41], ![54, 306, 426, 426, 498], 6544985/10^8, 275688206/10^8⟩
theorem cell9241_ok : cell9241.linearCheck = true ∨ cell9241.check = true :=
  Or.inr (by decide +kernel)

def cell9242 : QuadraticCell :=
  ⟨48, ![4, 25, 35, 36, 40], ![54, 306, 426, 438, 486], 6544985/10^8, 283940099/10^8⟩
theorem cell9242_ok : cell9242.linearCheck = true ∨ cell9242.check = true :=
  Or.inl (by decide +kernel)

def cell9243 : QuadraticCell :=
  ⟨48, ![4, 25, 35, 36, 41], ![54, 306, 426, 438, 498], 6544985/10^8, 282459399/10^8⟩
theorem cell9243_ok : cell9243.linearCheck = true ∨ cell9243.check = true :=
  Or.inl (by decide +kernel)

def cell9244 : QuadraticCell :=
  ⟨48, ![4, 25, 35, 37, 40], ![54, 306, 426, 450, 486], 6544985/10^8, 289133591/10^8⟩
theorem cell9244_ok : cell9244.linearCheck = true ∨ cell9244.check = true :=
  Or.inl (by decide +kernel)

def cell9245 : QuadraticCell :=
  ⟨48, ![4, 25, 35, 37, 41], ![54, 306, 426, 450, 498], 6544985/10^8, 288194247/10^8⟩
theorem cell9245_ok : cell9245.linearCheck = true ∨ cell9245.check = true :=
  Or.inl (by decide +kernel)

def cell9246 : QuadraticCell :=
  ⟨48, ![4, 26, 26, 32, 32], ![54, 318, 318, 390, 390], 6544985/10^8, 210597088/10^8⟩
theorem cell9246_ok : cell9246.linearCheck = true ∨ cell9246.check = true :=
  Or.inl (by decide +kernel)

def cell9247 : QuadraticCell :=
  ⟨48, ![4, 26, 26, 32, 33], ![54, 318, 318, 390, 402], 6544985/10^8, 210039621/10^8⟩
theorem cell9247_ok : cell9247.linearCheck = true ∨ cell9247.check = true :=
  Or.inl (by decide +kernel)

def cell9248 : QuadraticCell :=
  ⟨48, ![4, 26, 26, 33, 33], ![54, 318, 318, 402, 402], 6544985/10^8, 210295880/10^8⟩
theorem cell9248_ok : cell9248.linearCheck = true ∨ cell9248.check = true :=
  Or.inl (by decide +kernel)

def cell9249 : QuadraticCell :=
  ⟨48, ![4, 26, 26, 42, 42], ![54, 318, 318, 510, 510], 6544985/10^8, 201349221/10^8⟩
theorem cell9249_ok : cell9249.linearCheck = true ∨ cell9249.check = true :=
  Or.inl (by decide +kernel)

def cell9250 : QuadraticCell :=
  ⟨48, ![4, 26, 27, 32, 32], ![54, 318, 330, 390, 390], 6544985/10^8, 219364217/10^8⟩
theorem cell9250_ok : cell9250.linearCheck = true ∨ cell9250.check = true :=
  Or.inr (by decide +kernel)

def cell9251 : QuadraticCell :=
  ⟨48, ![4, 26, 27, 32, 33], ![54, 318, 330, 390, 402], 6544985/10^8, 219381277/10^8⟩
theorem cell9251_ok : cell9251.linearCheck = true ∨ cell9251.check = true :=
  Or.inr (by decide +kernel)

def cell9252 : QuadraticCell :=
  ⟨48, ![4, 26, 27, 33, 33], ![54, 318, 330, 402, 402], 6544985/10^8, 220176827/10^8⟩
theorem cell9252_ok : cell9252.linearCheck = true ∨ cell9252.check = true :=
  Or.inr (by decide +kernel)

def cell9253 : QuadraticCell :=
  ⟨48, ![4, 26, 27, 42, 42], ![54, 318, 330, 510, 510], 6544985/10^8, 213433446/10^8⟩
theorem cell9253_ok : cell9253.linearCheck = true ∨ cell9253.check = true :=
  Or.inr (by decide +kernel)

def cell9254 : QuadraticCell :=
  ⟨48, ![4, 27, 27, 32, 32], ![54, 330, 330, 390, 390], 6544985/10^8, 228544070/10^8⟩
theorem cell9254_ok : cell9254.linearCheck = true ∨ cell9254.check = true :=
  Or.inr (by decide +kernel)

def cell9255 : QuadraticCell :=
  ⟨48, ![4, 29, 29, 42, 42], ![54, 354, 354, 510, 510], 6544985/10^8, 277276514/10^8⟩
theorem cell9255_ok : cell9255.linearCheck = true ∨ cell9255.check = true :=
  Or.inr (by decide +kernel)

def cell9256 : QuadraticCell :=
  ⟨48, ![5, 5, 5, 20, 20], ![66, 66, 66, 246, 246], 6544985/10^8, 321424125/10^8⟩
theorem cell9256_ok : cell9256.linearCheck = true ∨ cell9256.check = true :=
  Or.inl (by decide +kernel)

def cell9257 : QuadraticCell :=
  ⟨48, ![5, 5, 5, 20, 21], ![66, 66, 66, 246, 258], 6544985/10^8, 308386485/10^8⟩
theorem cell9257_ok : cell9257.linearCheck = true ∨ cell9257.check = true :=
  Or.inl (by decide +kernel)

def cell9258 : QuadraticCell :=
  ⟨48, ![5, 5, 5, 21, 21], ![66, 66, 66, 258, 258], 6544985/10^8, 295352645/10^8⟩
theorem cell9258_ok : cell9258.linearCheck = true ∨ cell9258.check = true :=
  Or.inl (by decide +kernel)

def cell9259 : QuadraticCell :=
  ⟨48, ![5, 5, 6, 20, 22], ![66, 66, 78, 246, 270], 6544985/10^8, 299749037/10^8⟩
theorem cell9259_ok : cell9259.linearCheck = true ∨ cell9259.check = true :=
  Or.inl (by decide +kernel)

def cell9260 : QuadraticCell :=
  ⟨48, ![5, 5, 6, 20, 23], ![66, 66, 78, 246, 282], 6544985/10^8, 287329156/10^8⟩
theorem cell9260_ok : cell9260.linearCheck = true ∨ cell9260.check = true :=
  Or.inl (by decide +kernel)

def cell9261 : QuadraticCell :=
  ⟨48, ![5, 5, 6, 21, 22], ![66, 66, 78, 258, 270], 6544985/10^8, 286685834/10^8⟩
theorem cell9261_ok : cell9261.linearCheck = true ∨ cell9261.check = true :=
  Or.inl (by decide +kernel)

def cell9262 : QuadraticCell :=
  ⟨48, ![5, 5, 6, 21, 23], ![66, 66, 78, 258, 282], 6544985/10^8, 274276998/10^8⟩
theorem cell9262_ok : cell9262.linearCheck = true ∨ cell9262.check = true :=
  Or.inr (by decide +kernel)

def cell9263 : QuadraticCell :=
  ⟨48, ![5, 5, 7, 20, 22], ![66, 66, 90, 246, 270], 6544985/10^8, 302762943/10^8⟩
theorem cell9263_ok : cell9263.linearCheck = true ∨ cell9263.check = true :=
  Or.inl (by decide +kernel)

def cell9264 : QuadraticCell :=
  ⟨48, ![5, 5, 7, 20, 23], ![66, 66, 90, 246, 282], 6544985/10^8, 290177283/10^8⟩
theorem cell9264_ok : cell9264.linearCheck = true ∨ cell9264.check = true :=
  Or.inl (by decide +kernel)

def cell9265 : QuadraticCell :=
  ⟨48, ![5, 5, 7, 21, 22], ![66, 66, 90, 258, 270], 6544985/10^8, 289682780/10^8⟩
theorem cell9265_ok : cell9265.linearCheck = true ∨ cell9265.check = true :=
  Or.inl (by decide +kernel)

def cell9266 : QuadraticCell :=
  ⟨48, ![5, 5, 7, 21, 23], ![66, 66, 90, 258, 282], 6544985/10^8, 277099467/10^8⟩
theorem cell9266_ok : cell9266.linearCheck = true ∨ cell9266.check = true :=
  Or.inr (by decide +kernel)

def cell9267 : QuadraticCell :=
  ⟨48, ![5, 5, 10, 36, 36], ![66, 66, 126, 438, 438], 6544985/10^8, 284583399/10^8⟩
theorem cell9267_ok : cell9267.linearCheck = true ∨ cell9267.check = true :=
  Or.inl (by decide +kernel)

def cell9268 : QuadraticCell :=
  ⟨48, ![5, 5, 10, 36, 37], ![66, 66, 126, 438, 450], 6544985/10^8, 297660435/10^8⟩
theorem cell9268_ok : cell9268.linearCheck = true ∨ cell9268.check = true :=
  Or.inl (by decide +kernel)

def cell9269 : QuadraticCell :=
  ⟨48, ![5, 5, 10, 37, 37], ![66, 66, 126, 450, 450], 6544985/10^8, 310737774/10^8⟩
theorem cell9269_ok : cell9269.linearCheck = true ∨ cell9269.check = true :=
  Or.inl (by decide +kernel)

def cell9270 : QuadraticCell :=
  ⟨48, ![5, 5, 11, 36, 37], ![66, 66, 138, 438, 450], 6544985/10^8, 284968107/10^8⟩
theorem cell9270_ok : cell9270.linearCheck = true ∨ cell9270.check = true :=
  Or.inl (by decide +kernel)

def cell9271 : QuadraticCell :=
  ⟨48, ![5, 5, 11, 37, 37], ![66, 66, 138, 450, 450], 6544985/10^8, 298047826/10^8⟩
theorem cell9271_ok : cell9271.linearCheck = true ∨ cell9271.check = true :=
  Or.inl (by decide +kernel)

def cell9272 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 32, 34], ![66, 66, 150, 390, 414], 6544985/10^8, 185360687/10^8⟩
theorem cell9272_ok : cell9272.linearCheck = true ∨ cell9272.check = true :=
  Or.inl (by decide +kernel)

def cell9273 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 32, 35], ![66, 66, 150, 390, 426], 6544985/10^8, 197612964/10^8⟩
theorem cell9273_ok : cell9273.linearCheck = true ∨ cell9273.check = true :=
  Or.inl (by decide +kernel)

def cell9274 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 33, 34], ![66, 66, 150, 402, 414], 6544985/10^8, 196068946/10^8⟩
theorem cell9274_ok : cell9274.linearCheck = true ∨ cell9274.check = true :=
  Or.inl (by decide +kernel)

def cell9275 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 33, 35], ![66, 66, 150, 402, 426], 6544985/10^8, 208484715/10^8⟩
theorem cell9275_ok : cell9275.linearCheck = true ∨ cell9275.check = true :=
  Or.inl (by decide +kernel)

def cell9276 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 34, 34], ![66, 66, 150, 414, 414], 6544985/10^8, 207863114/10^8⟩
theorem cell9276_ok : cell9276.linearCheck = true ∨ cell9276.check = true :=
  Or.inl (by decide +kernel)

def cell9277 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 36, 38], ![66, 66, 150, 438, 462], 6544985/10^8, 284947443/10^8⟩
theorem cell9277_ok : cell9277.linearCheck = true ∨ cell9277.check = true :=
  Or.inl (by decide +kernel)

def cell9278 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 36, 39], ![66, 66, 150, 438, 474], 6544985/10^8, 297601420/10^8⟩
theorem cell9278_ok : cell9278.linearCheck = true ∨ cell9278.check = true :=
  Or.inl (by decide +kernel)

def cell9279 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 37, 37], ![66, 66, 150, 450, 450], 6544985/10^8, 285064564/10^8⟩
theorem cell9279_ok : cell9279.linearCheck = true ∨ cell9279.check = true :=
  Or.inl (by decide +kernel)

def cell9280 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 37, 38], ![66, 66, 150, 450, 462], 6544985/10^8, 298028068/10^8⟩
theorem cell9280_ok : cell9280.linearCheck = true ∨ cell9280.check = true :=
  Or.inl (by decide +kernel)

def cell9281 : QuadraticCell :=
  ⟨48, ![5, 5, 12, 37, 39], ![66, 66, 150, 450, 474], 6544985/10^8, 310681243/10^8⟩
theorem cell9281_ok : cell9281.linearCheck = true ∨ cell9281.check = true :=
  Or.inl (by decide +kernel)

def cell9282 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 32, 34], ![66, 66, 162, 390, 414], 6544985/10^8, 172362265/10^8⟩
theorem cell9282_ok : cell9282.linearCheck = true ∨ cell9282.check = true :=
  Or.inl (by decide +kernel)

def cell9283 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 32, 35], ![66, 66, 162, 390, 426], 6544985/10^8, 184581973/10^8⟩
theorem cell9283_ok : cell9283.linearCheck = true ∨ cell9283.check = true :=
  Or.inl (by decide +kernel)

def cell9284 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 33, 34], ![66, 66, 162, 402, 414], 6544985/10^8, 183021417/10^8⟩
theorem cell9284_ok : cell9284.linearCheck = true ∨ cell9284.check = true :=
  Or.inl (by decide +kernel)

def cell9285 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 33, 35], ![66, 66, 162, 402, 426], 6544985/10^8, 195420416/10^8⟩
theorem cell9285_ok : cell9285.linearCheck = true ∨ cell9285.check = true :=
  Or.inl (by decide +kernel)

def cell9286 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 34, 34], ![66, 66, 162, 414, 414], 6544985/10^8, 194794058/10^8⟩
theorem cell9286_ok : cell9286.linearCheck = true ∨ cell9286.check = true :=
  Or.inl (by decide +kernel)

def cell9287 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 34, 35], ![66, 66, 162, 414, 426], 6544985/10^8, 207307266/10^8⟩
theorem cell9287_ok : cell9287.linearCheck = true ∨ cell9287.check = true :=
  Or.inl (by decide +kernel)

def cell9288 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 36, 39], ![66, 66, 162, 438, 474], 6544985/10^8, 284521671/10^8⟩
theorem cell9288_ok : cell9288.linearCheck = true ∨ cell9288.check = true :=
  Or.inl (by decide +kernel)

def cell9289 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 37, 38], ![66, 66, 162, 450, 462], 6544985/10^8, 284947443/10^8⟩
theorem cell9289_ok : cell9289.linearCheck = true ∨ cell9289.check = true :=
  Or.inl (by decide +kernel)

def cell9290 : QuadraticCell :=
  ⟨48, ![5, 5, 13, 37, 39], ![66, 66, 162, 450, 474], 6544985/10^8, 297601420/10^8⟩
theorem cell9290_ok : cell9290.linearCheck = true ∨ cell9290.check = true :=
  Or.inl (by decide +kernel)

def cell9291 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 34, 34], ![66, 66, 174, 414, 414], 6544985/10^8, 181767006/10^8⟩
theorem cell9291_ok : cell9291.linearCheck = true ∨ cell9291.check = true :=
  Or.inl (by decide +kernel)

def cell9292 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 34, 35], ![66, 66, 174, 414, 426], 6544985/10^8, 194305598/10^8⟩
theorem cell9292_ok : cell9292.linearCheck = true ∨ cell9292.check = true :=
  Or.inl (by decide +kernel)

def cell9293 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 34, 36], ![66, 66, 174, 414, 438], 6544985/10^8, 207251774/10^8⟩
theorem cell9293_ok : cell9293.linearCheck = true ∨ cell9293.check = true :=
  Or.inl (by decide +kernel)

def cell9294 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 35, 35], ![66, 66, 174, 426, 426], 6544985/10^8, 206911313/10^8⟩
theorem cell9294_ok : cell9294.linearCheck = true ∨ cell9294.check = true :=
  Or.inl (by decide +kernel)

def cell9295 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 36, 40], ![66, 66, 174, 438, 486], 6544985/10^8, 283696278/10^8⟩
theorem cell9295_ok : cell9295.linearCheck = true ∨ cell9295.check = true :=
  Or.inl (by decide +kernel)

def cell9296 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 36, 41], ![66, 66, 174, 438, 498], 6544985/10^8, 295241634/10^8⟩
theorem cell9296_ok : cell9296.linearCheck = true ∨ cell9296.check = true :=
  Or.inl (by decide +kernel)

def cell9297 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 37, 39], ![66, 66, 174, 450, 474], 6544985/10^8, 284618483/10^8⟩
theorem cell9297_ok : cell9297.linearCheck = true ∨ cell9297.check = true :=
  Or.inl (by decide +kernel)

def cell9298 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 37, 40], ![66, 66, 174, 450, 486], 6544985/10^8, 296773450/10^8⟩
theorem cell9298_ok : cell9298.linearCheck = true ∨ cell9298.check = true :=
  Or.inl (by decide +kernel)

def cell9299 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 37, 41], ![66, 66, 174, 450, 498], 6544985/10^8, 308309721/10^8⟩
theorem cell9299_ok : cell9299.linearCheck = true ∨ cell9299.check = true :=
  Or.inl (by decide +kernel)

def cell9300 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 38, 38], ![66, 66, 174, 462, 462], 6544985/10^8, 284947443/10^8⟩
theorem cell9300_ok : cell9300.linearCheck = true ∨ cell9300.check = true :=
  Or.inl (by decide +kernel)

def cell9301 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 38, 39], ![66, 66, 174, 462, 474], 6544985/10^8, 297601420/10^8⟩
theorem cell9301_ok : cell9301.linearCheck = true ∨ cell9301.check = true :=
  Or.inl (by decide +kernel)

def cell9302 : QuadraticCell :=
  ⟨48, ![5, 5, 14, 39, 39], ![66, 66, 174, 474, 474], 6544985/10^8, 310290783/10^8⟩
theorem cell9302_ok : cell9302.linearCheck = true ∨ cell9302.check = true :=
  Or.inl (by decide +kernel)

def cell9303 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 34, 34], ![66, 66, 186, 414, 414], 6544985/10^8, 169040135/10^8⟩
theorem cell9303_ok : cell9303.linearCheck = true ∨ cell9303.check = true :=
  Or.inl (by decide +kernel)

def cell9304 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 34, 35], ![66, 66, 186, 414, 426], 6544985/10^8, 181641485/10^8⟩
theorem cell9304_ok : cell9304.linearCheck = true ∨ cell9304.check = true :=
  Or.inl (by decide +kernel)

def cell9305 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 34, 36], ![66, 66, 186, 414, 438], 6544985/10^8, 194617844/10^8⟩
theorem cell9305_ok : cell9305.linearCheck = true ∨ cell9305.check = true :=
  Or.inl (by decide +kernel)

def cell9306 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 34, 37], ![66, 66, 186, 414, 450], 6544985/10^8, 207697989/10^8⟩
theorem cell9306_ok : cell9306.linearCheck = true ∨ cell9306.check = true :=
  Or.inl (by decide +kernel)

def cell9307 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 35, 35], ![66, 66, 186, 426, 426], 6544985/10^8, 194306194/10^8⟩
theorem cell9307_ok : cell9307.linearCheck = true ∨ cell9307.check = true :=
  Or.inl (by decide +kernel)

def cell9308 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 35, 36], ![66, 66, 186, 426, 438], 6544985/10^8, 207308106/10^8⟩
theorem cell9308_ok : cell9308.linearCheck = true ∨ cell9308.check = true :=
  Or.inl (by decide +kernel)

def cell9309 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 36, 41], ![66, 66, 186, 438, 498], 6544985/10^8, 282481969/10^8⟩
theorem cell9309_ok : cell9309.linearCheck = true ∨ cell9309.check = true :=
  Or.inl (by decide +kernel)

def cell9310 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 37, 40], ![66, 66, 186, 450, 486], 6544985/10^8, 284082595/10^8⟩
theorem cell9310_ok : cell9310.linearCheck = true ∨ cell9310.check = true :=
  Or.inl (by decide +kernel)

def cell9311 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 37, 41], ![66, 66, 186, 450, 498], 6544985/10^8, 295555035/10^8⟩
theorem cell9311_ok : cell9311.linearCheck = true ∨ cell9311.check = true :=
  Or.inl (by decide +kernel)

def cell9312 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 38, 39], ![66, 66, 186, 462, 474], 6544985/10^8, 284947443/10^8⟩
theorem cell9312_ok : cell9312.linearCheck = true ∨ cell9312.check = true :=
  Or.inl (by decide +kernel)

def cell9313 : QuadraticCell :=
  ⟨48, ![5, 5, 15, 39, 39], ![66, 66, 186, 474, 474], 6544985/10^8, 297601420/10^8⟩
theorem cell9313_ok : cell9313.linearCheck = true ∨ cell9313.check = true :=
  Or.inl (by decide +kernel)

def cell9314 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 34, 36], ![66, 66, 198, 414, 438], 6544985/10^8, 182649320/10^8⟩
theorem cell9314_ok : cell9314.linearCheck = true ∨ cell9314.check = true :=
  Or.inl (by decide +kernel)

def cell9315 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 34, 37], ![66, 66, 198, 414, 450], 6544985/10^8, 195721656/10^8⟩
theorem cell9315_ok : cell9315.linearCheck = true ∨ cell9315.check = true :=
  Or.inl (by decide +kernel)

def cell9316 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 35, 36], ![66, 66, 198, 426, 438], 6544985/10^8, 195422184/10^8⟩
theorem cell9316_ok : cell9316.linearCheck = true ∨ cell9316.check = true :=
  Or.inl (by decide +kernel)

def cell9317 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 35, 37], ![66, 66, 198, 426, 450], 6544985/10^8, 208486372/10^8⟩
theorem cell9317_ok : cell9317.linearCheck = true ∨ cell9317.check = true :=
  Or.inl (by decide +kernel)

def cell9318 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 36, 36], ![66, 66, 198, 438, 438], 6544985/10^8, 208464459/10^8⟩
theorem cell9318_ok : cell9318.linearCheck = true ∨ cell9318.check = true :=
  Or.inl (by decide +kernel)

def cell9319 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 37, 41], ![66, 66, 198, 450, 498], 6544985/10^8, 283347806/10^8⟩
theorem cell9319_ok : cell9319.linearCheck = true ∨ cell9319.check = true :=
  Or.inl (by decide +kernel)

def cell9320 : QuadraticCell :=
  ⟨48, ![5, 5, 16, 39, 39], ![66, 66, 198, 474, 474], 6544985/10^8, 285502129/10^8⟩
theorem cell9320_ok : cell9320.linearCheck = true ∨ cell9320.check = true :=
  Or.inl (by decide +kernel)

def cell9321 : QuadraticCell :=
  ⟨48, ![5, 5, 17, 34, 36], ![66, 66, 210, 414, 438], 6544985/10^8, 171710695/10^8⟩
theorem cell9321_ok : cell9321.linearCheck = true ∨ cell9321.check = true :=
  Or.inl (by decide +kernel)

def cell9322 : QuadraticCell :=
  ⟨48, ![5, 5, 17, 34, 37], ![66, 66, 210, 414, 450], 6544985/10^8, 184754964/10^8⟩
theorem cell9322_ok : cell9322.linearCheck = true ∨ cell9322.check = true :=
  Or.inl (by decide +kernel)

def cell9323 : QuadraticCell :=
  ⟨48, ![5, 5, 17, 35, 36], ![66, 66, 210, 426, 438], 6544985/10^8, 184585055/10^8⟩
theorem cell9323_ok : cell9323.linearCheck = true ∨ cell9323.check = true :=
  Or.inl (by decide +kernel)

def cell9324 : QuadraticCell :=
  ⟨48, ![5, 5, 17, 35, 37], ![66, 66, 210, 426, 450], 6544985/10^8, 197615843/10^8⟩
theorem cell9324_ok : cell9324.linearCheck = true ∨ cell9324.check = true :=
  Or.inl (by decide +kernel)

def cell9325 : QuadraticCell :=
  ⟨48, ![5, 5, 17, 36, 36], ![66, 66, 210, 438, 438], 6544985/10^8, 197655644/10^8⟩
theorem cell9325_ok : cell9325.linearCheck = true ∨ cell9325.check = true :=
  Or.inl (by decide +kernel)

def cell9326 : QuadraticCell :=
  ⟨48, ![5, 5, 17, 36, 37], ![66, 66, 210, 438, 450], 6544985/10^8, 210683199/10^8⟩
theorem cell9326_ok : cell9326.linearCheck = true ∨ cell9326.check = true :=
  Or.inl (by decide +kernel)

def cell9327 : QuadraticCell :=
  ⟨48, ![5, 5, 18, 36, 36], ![66, 66, 222, 438, 438], 6544985/10^8, 188272909/10^8⟩
theorem cell9327_ok : cell9327.linearCheck = true ∨ cell9327.check = true :=
  Or.inl (by decide +kernel)

def cell9328 : QuadraticCell :=
  ⟨48, ![5, 5, 18, 36, 37], ![66, 66, 222, 438, 450], 6544985/10^8, 201233336/10^8⟩
theorem cell9328_ok : cell9328.linearCheck = true ∨ cell9328.check = true :=
  Or.inl (by decide +kernel)

def cell9329 : QuadraticCell :=
  ⟨48, ![5, 5, 18, 36, 38], ![66, 66, 222, 438, 462], 6544985/10^8, 213894084/10^8⟩
theorem cell9329_ok : cell9329.linearCheck = true ∨ cell9329.check = true :=
  Or.inr (by decide +kernel)

def cell9330 : QuadraticCell :=
  ⟨48, ![5, 5, 18, 37, 37], ![66, 66, 222, 450, 450], 6544985/10^8, 214208375/10^8⟩
theorem cell9330_ok : cell9330.linearCheck = true ∨ cell9330.check = true :=
  Or.inr (by decide +kernel)

def cell9331 : QuadraticCell :=
  ⟨48, ![5, 5, 19, 36, 36], ![66, 66, 234, 438, 438], 6544985/10^8, 180710244/10^8⟩
theorem cell9331_ok : cell9331.linearCheck = true ∨ cell9331.check = true :=
  Or.inl (by decide +kernel)

def cell9332 : QuadraticCell :=
  ⟨48, ![5, 5, 19, 36, 37], ![66, 66, 234, 438, 450], 6544985/10^8, 193552018/10^8⟩
theorem cell9332_ok : cell9332.linearCheck = true ∨ cell9332.check = true :=
  Or.inl (by decide +kernel)

def cell9333 : QuadraticCell :=
  ⟨48, ![5, 5, 19, 36, 38], ![66, 66, 234, 438, 462], 6544985/10^8, 206026012/10^8⟩
theorem cell9333_ok : cell9333.linearCheck = true ∨ cell9333.check = true :=
  Or.inl (by decide +kernel)

def cell9334 : QuadraticCell :=
  ⟨48, ![5, 5, 19, 36, 39], ![66, 66, 234, 438, 474], 6544985/10^8, 217999794/10^8⟩
theorem cell9334_ok : cell9334.linearCheck = true ∨ cell9334.check = true :=
  Or.inr (by decide +kernel)

def cell9335 : QuadraticCell :=
  ⟨48, ![5, 5, 19, 37, 37], ![66, 66, 234, 450, 450], 6544985/10^8, 206423788/10^8⟩
theorem cell9335_ok : cell9335.linearCheck = true ∨ cell9335.check = true :=
  Or.inl (by decide +kernel)

def cell9336 : QuadraticCell :=
  ⟨48, ![5, 5, 20, 20, 42], ![66, 66, 246, 246, 510], 6544985/10^8, 212614250/10^8⟩
theorem cell9336_ok : cell9336.linearCheck = true ∨ cell9336.check = true :=
  Or.inr (by decide +kernel)

def cell9337 : QuadraticCell :=
  ⟨48, ![5, 5, 20, 21, 42], ![66, 66, 246, 258, 510], 6544985/10^8, 200451571/10^8⟩
theorem cell9337_ok : cell9337.linearCheck = true ∨ cell9337.check = true :=
  Or.inl (by decide +kernel)

def cell9338 : QuadraticCell :=
  ⟨48, ![5, 5, 20, 36, 36], ![66, 66, 246, 438, 438], 6544985/10^8, 175339703/10^8⟩
theorem cell9338_ok : cell9338.linearCheck = true ∨ cell9338.check = true :=
  Or.inl (by decide +kernel)

def cell9339 : QuadraticCell :=
  ⟨48, ![5, 5, 20, 36, 37], ![66, 66, 246, 438, 450], 6544985/10^8, 187994364/10^8⟩
theorem cell9339_ok : cell9339.linearCheck = true ∨ cell9339.check = true :=
  Or.inl (by decide +kernel)

def cell9340 : QuadraticCell :=
  ⟨48, ![5, 5, 20, 37, 37], ![66, 66, 246, 450, 450], 6544985/10^8, 200703653/10^8⟩
theorem cell9340_ok : cell9340.linearCheck = true ∨ cell9340.check = true :=
  Or.inl (by decide +kernel)

def cell9341 : QuadraticCell :=
  ⟨48, ![5, 5, 21, 21, 42], ![66, 66, 258, 258, 510], 6544985/10^8, 188411917/10^8⟩
theorem cell9341_ok : cell9341.linearCheck = true ∨ cell9341.check = true :=
  Or.inl (by decide +kernel)

def cell9342 : QuadraticCell :=
  ⟨48, ![5, 5, 21, 36, 36], ![66, 66, 258, 438, 438], 6544985/10^8, 172461194/10^8⟩
theorem cell9342_ok : cell9342.linearCheck = true ∨ cell9342.check = true :=
  Or.inl (by decide +kernel)

def cell9343 : QuadraticCell :=
  ⟨48, ![5, 5, 21, 36, 37], ![66, 66, 258, 438, 450], 6544985/10^8, 184850292/10^8⟩
theorem cell9343_ok : cell9343.linearCheck = true ∨ cell9343.check = true :=
  Or.inl (by decide +kernel)

def cell9344 : QuadraticCell :=
  ⟨48, ![5, 5, 21, 37, 37], ![66, 66, 258, 450, 450], 6544985/10^8, 197328667/10^8⟩
theorem cell9344_ok : cell9344.linearCheck = true ∨ cell9344.check = true :=
  Or.inl (by decide +kernel)

def cell9345 : QuadraticCell :=
  ⟨48, ![5, 5, 30, 30, 42], ![66, 66, 366, 366, 510], 6544985/10^8, 211286570/10^8⟩
theorem cell9345_ok : cell9345.linearCheck = true ∨ cell9345.check = true :=
  Or.inl (by decide +kernel)

def cell9346 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 20, 22], ![66, 78, 78, 246, 270], 6544985/10^8, 304388110/10^8⟩
theorem cell9346_ok : cell9346.linearCheck = true ∨ cell9346.check = true :=
  Or.inl (by decide +kernel)

def cell9347 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 20, 23], ![66, 78, 78, 246, 282], 6544985/10^8, 291808771/10^8⟩
theorem cell9347_ok : cell9347.linearCheck = true ∨ cell9347.check = true :=
  Or.inl (by decide +kernel)

def cell9348 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 21, 22], ![66, 78, 78, 258, 270], 6544985/10^8, 291308166/10^8⟩
theorem cell9348_ok : cell9348.linearCheck = true ∨ cell9348.check = true :=
  Or.inl (by decide +kernel)

def cell9349 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 21, 23], ![66, 78, 78, 258, 282], 6544985/10^8, 278731466/10^8⟩
theorem cell9349_ok : cell9349.linearCheck = true ∨ cell9349.check = true :=
  Or.inl (by decide +kernel)

def cell9350 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 22, 22], ![66, 78, 78, 270, 270], 6544985/10^8, 278364070/10^8⟩
theorem cell9350_ok : cell9350.linearCheck = true ∨ cell9350.check = true :=
  Or.inl (by decide +kernel)

def cell9351 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 24, 25], ![66, 78, 78, 294, 306], 6544985/10^8, 219359198/10^8⟩
theorem cell9351_ok : cell9351.linearCheck = true ∨ cell9351.check = true :=
  Or.inr (by decide +kernel)

def cell9352 : QuadraticCell :=
  ⟨48, ![5, 6, 6, 25, 25], ![66, 78, 78, 306, 306], 6544985/10^8, 209111763/10^8⟩
theorem cell9352_ok : cell9352.linearCheck = true ∨ cell9352.check = true :=
  Or.inl (by decide +kernel)

def cell9353 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 20, 22], ![66, 78, 90, 246, 270], 6544985/10^8, 307907964/10^8⟩
theorem cell9353_ok : cell9353.linearCheck = true ∨ cell9353.check = true :=
  Or.inl (by decide +kernel)

def cell9354 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 20, 23], ![66, 78, 90, 246, 282], 6544985/10^8, 295188836/10^8⟩
theorem cell9354_ok : cell9354.linearCheck = true ∨ cell9354.check = true :=
  Or.inl (by decide +kernel)

def cell9355 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 21, 22], ![66, 78, 90, 258, 270], 6544985/10^8, 294833972/10^8⟩
theorem cell9355_ok : cell9355.linearCheck = true ∨ cell9355.check = true :=
  Or.inl (by decide +kernel)

def cell9356 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 21, 23], ![66, 78, 90, 258, 282], 6544985/10^8, 282111238/10^8⟩
theorem cell9356_ok : cell9356.linearCheck = true ∨ cell9356.check = true :=
  Or.inl (by decide +kernel)

def cell9357 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 22, 22], ![66, 78, 90, 270, 270], 6544985/10^8, 281819486/10^8⟩
theorem cell9357_ok : cell9357.linearCheck = true ∨ cell9357.check = true :=
  Or.inl (by decide +kernel)

def cell9358 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 22, 23], ![66, 78, 90, 270, 282], 6544985/10^8, 269111836/10^8⟩
theorem cell9358_ok : cell9358.linearCheck = true ∨ cell9358.check = true :=
  Or.inr (by decide +kernel)

def cell9359 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 24, 25], ![66, 78, 90, 294, 306], 6544985/10^8, 221479797/10^8⟩
theorem cell9359_ok : cell9359.linearCheck = true ∨ cell9359.check = true :=
  Or.inr (by decide +kernel)

def cell9360 : QuadraticCell :=
  ⟨48, ![5, 6, 7, 25, 25], ![66, 78, 90, 306, 306], 6544985/10^8, 210761943/10^8⟩
theorem cell9360_ok : cell9360.linearCheck = true ∨ cell9360.check = true :=
  Or.inl (by decide +kernel)

def cell9361 : QuadraticCell :=
  ⟨48, ![5, 6, 8, 20, 22], ![66, 78, 102, 246, 270], 6544985/10^8, 310287268/10^8⟩
theorem cell9361_ok : cell9361.linearCheck = true ∨ cell9361.check = true :=
  Or.inl (by decide +kernel)

def cell9362 : QuadraticCell :=
  ⟨48, ![5, 6, 8, 20, 23], ![66, 78, 102, 246, 282], 6544985/10^8, 297449771/10^8⟩
theorem cell9362_ok : cell9362.linearCheck = true ∨ cell9362.check = true :=
  Or.inl (by decide +kernel)

def cell9363 : QuadraticCell :=
  ⟨48, ![5, 6, 8, 21, 22], ![66, 78, 102, 258, 270], 6544985/10^8, 297242794/10^8⟩
theorem cell9363_ok : cell9363.linearCheck = true ∨ cell9363.check = true :=
  Or.inl (by decide +kernel)

def cell9364 : QuadraticCell :=
  ⟨48, ![5, 6, 8, 21, 23], ![66, 78, 102, 258, 282], 6544985/10^8, 284397612/10^8⟩
theorem cell9364_ok : cell9364.linearCheck = true ∨ cell9364.check = true :=
  Or.inl (by decide +kernel)

def cell9365 : QuadraticCell :=
  ⟨48, ![5, 6, 8, 24, 25], ![66, 78, 102, 294, 306], 6544985/10^8, 222662297/10^8⟩
theorem cell9365_ok : cell9365.linearCheck = true ∨ cell9365.check = true :=
  Or.inr (by decide +kernel)

def cell9366 : QuadraticCell :=
  ⟨48, ![5, 6, 8, 25, 25], ![66, 78, 102, 306, 306], 6544985/10^8, 211512348/10^8⟩
theorem cell9366_ok : cell9366.linearCheck = true ∨ cell9366.check = true :=
  Or.inl (by decide +kernel)

def cell9367 : QuadraticCell :=
  ⟨48, ![5, 6, 9, 20, 22], ![66, 78, 114, 246, 270], 6544985/10^8, 311511760/10^8⟩
theorem cell9367_ok : cell9367.linearCheck = true ∨ cell9367.check = true :=
  Or.inl (by decide +kernel)

def cell9368 : QuadraticCell :=
  ⟨48, ![5, 6, 9, 20, 23], ![66, 78, 114, 246, 282], 6544985/10^8, 298578608/10^8⟩
theorem cell9368_ok : cell9368.linearCheck = true ∨ cell9368.check = true :=
  Or.inl (by decide +kernel)

def cell9369 : QuadraticCell :=
  ⟨48, ![5, 6, 9, 21, 22], ![66, 78, 114, 258, 270], 6544985/10^8, 298520798/10^8⟩
theorem cell9369_ok : cell9369.linearCheck = true ∨ cell9369.check = true :=
  Or.inl (by decide +kernel)

def cell9370 : QuadraticCell :=
  ⟨48, ![5, 6, 9, 21, 23], ![66, 78, 114, 258, 282], 6544985/10^8, 285578047/10^8⟩
theorem cell9370_ok : cell9370.linearCheck = true ∨ cell9370.check = true :=
  Or.inl (by decide +kernel)

def cell9371 : QuadraticCell :=
  ⟨48, ![5, 6, 9, 24, 25], ![66, 78, 114, 294, 306], 6544985/10^8, 222901471/10^8⟩
theorem cell9371_ok : cell9371.linearCheck = true ∨ cell9371.check = true :=
  Or.inr (by decide +kernel)

def cell9372 : QuadraticCell :=
  ⟨48, ![5, 6, 9, 25, 25], ![66, 78, 114, 306, 306], 6544985/10^8, 211359735/10^8⟩
theorem cell9372_ok : cell9372.linearCheck = true ∨ cell9372.check = true :=
  Or.inl (by decide +kernel)

def cell9373 : QuadraticCell :=
  ⟨48, ![5, 6, 12, 36, 38], ![66, 78, 150, 438, 462], 6544985/10^8, 277178158/10^8⟩
theorem cell9373_ok : cell9373.linearCheck = true ∨ cell9373.check = true :=
  Or.inr (by decide +kernel)

def cell9374 : QuadraticCell :=
  ⟨48, ![5, 6, 12, 36, 39], ![66, 78, 150, 438, 474], 6544985/10^8, 289945400/10^8⟩
theorem cell9374_ok : cell9374.linearCheck = true ∨ cell9374.check = true :=
  Or.inl (by decide +kernel)

def cell9375 : QuadraticCell :=
  ⟨48, ![5, 6, 12, 37, 37], ![66, 78, 150, 450, 450], 6544985/10^8, 277231443/10^8⟩
theorem cell9375_ok : cell9375.linearCheck = true ∨ cell9375.check = true :=
  Or.inr (by decide +kernel)

def cell9376 : QuadraticCell :=
  ⟨48, ![5, 6, 12, 37, 38], ![66, 78, 150, 450, 462], 6544985/10^8, 290250055/10^8⟩
theorem cell9376_ok : cell9376.linearCheck = true ∨ cell9376.check = true :=
  Or.inl (by decide +kernel)

def cell9377 : QuadraticCell :=
  ⟨48, ![5, 6, 12, 37, 39], ![66, 78, 150, 450, 474], 6544985/10^8, 303011951/10^8⟩
theorem cell9377_ok : cell9377.linearCheck = true ∨ cell9377.check = true :=
  Or.inl (by decide +kernel)

def cell9378 : QuadraticCell :=
  ⟨48, ![5, 6, 13, 34, 36], ![66, 78, 162, 414, 438], 6544985/10^8, 212695506/10^8⟩
theorem cell9378_ok : cell9378.linearCheck = true ∨ cell9378.check = true :=
  Or.inr (by decide +kernel)

def cell9379 : QuadraticCell :=
  ⟨48, ![5, 6, 13, 36, 39], ![66, 78, 162, 438, 474], 6544985/10^8, 276880177/10^8⟩
theorem cell9379_ok : cell9379.linearCheck = true ∨ cell9379.check = true :=
  Or.inr (by decide +kernel)

def cell9380 : QuadraticCell :=
  ⟨48, ![5, 6, 13, 37, 38], ![66, 78, 162, 450, 462], 6544985/10^8, 277178158/10^8⟩
theorem cell9380_ok : cell9380.linearCheck = true ∨ cell9380.check = true :=
  Or.inr (by decide +kernel)

def cell9381 : QuadraticCell :=
  ⟨48, ![5, 6, 13, 37, 39], ![66, 78, 162, 450, 474], 6544985/10^8, 289945400/10^8⟩
theorem cell9381_ok : cell9381.linearCheck = true ∨ cell9381.check = true :=
  Or.inl (by decide +kernel)

def cell9382 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 34, 36], ![66, 78, 174, 414, 438], 6544985/10^8, 199645432/10^8⟩
theorem cell9382_ok : cell9382.linearCheck = true ∨ cell9382.check = true :=
  Or.inl (by decide +kernel)

def cell9383 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 34, 37], ![66, 78, 174, 414, 450], 6544985/10^8, 212703717/10^8⟩
theorem cell9383_ok : cell9383.linearCheck = true ∨ cell9383.check = true :=
  Or.inr (by decide +kernel)

def cell9384 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 35, 36], ![66, 78, 174, 426, 438], 6544985/10^8, 212093642/10^8⟩
theorem cell9384_ok : cell9384.linearCheck = true ∨ cell9384.check = true :=
  Or.inl (by decide +kernel)

def cell9385 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 37, 39], ![66, 78, 174, 450, 474], 6544985/10^8, 276912466/10^8⟩
theorem cell9385_ok : cell9385.linearCheck = true ∨ cell9385.check = true :=
  Or.inr (by decide +kernel)

def cell9386 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 38, 38], ![66, 78, 174, 462, 462], 6544985/10^8, 277178158/10^8⟩
theorem cell9386_ok : cell9386.linearCheck = true ∨ cell9386.check = true :=
  Or.inr (by decide +kernel)

def cell9387 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 38, 39], ![66, 78, 174, 462, 474], 6544985/10^8, 289945400/10^8⟩
theorem cell9387_ok : cell9387.linearCheck = true ∨ cell9387.check = true :=
  Or.inl (by decide +kernel)

def cell9388 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 38, 40], ![66, 78, 174, 462, 486], 6544985/10^8, 302286471/10^8⟩
theorem cell9388_ok : cell9388.linearCheck = true ∨ cell9388.check = true :=
  Or.inl (by decide +kernel)

def cell9389 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 38, 41], ![66, 78, 174, 462, 498], 6544985/10^8, 314052549/10^8⟩
theorem cell9389_ok : cell9389.linearCheck = true ∨ cell9389.check = true :=
  Or.inl (by decide +kernel)

def cell9390 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 39, 39], ![66, 78, 174, 474, 474], 6544985/10^8, 302739399/10^8⟩
theorem cell9390_ok : cell9390.linearCheck = true ∨ cell9390.check = true :=
  Or.inl (by decide +kernel)

def cell9391 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 39, 40], ![66, 78, 174, 474, 486], 6544985/10^8, 315117751/10^8⟩
theorem cell9391_ok : cell9391.linearCheck = true ∨ cell9391.check = true :=
  Or.inl (by decide +kernel)

def cell9392 : QuadraticCell :=
  ⟨48, ![5, 6, 14, 39, 41], ![66, 78, 174, 474, 498], 6544985/10^8, 326927569/10^8⟩
theorem cell9392_ok : cell9392.linearCheck = true ∨ cell9392.check = true :=
  Or.inl (by decide +kernel)

def cell9393 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 34, 36], ![66, 78, 186, 414, 438], 6544985/10^8, 186847698/10^8⟩
theorem cell9393_ok : cell9393.linearCheck = true ∨ cell9393.check = true :=
  Or.inl (by decide +kernel)

def cell9394 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 34, 37], ![66, 78, 186, 414, 450], 6544985/10^8, 199915207/10^8⟩
theorem cell9394_ok : cell9394.linearCheck = true ∨ cell9394.check = true :=
  Or.inl (by decide +kernel)

def cell9395 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 34, 38], ![66, 78, 186, 414, 462], 6544985/10^8, 212948749/10^8⟩
theorem cell9395_ok : cell9395.linearCheck = true ∨ cell9395.check = true :=
  Or.inr (by decide +kernel)

def cell9396 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 35, 36], ![66, 78, 186, 426, 438], 6544985/10^8, 199351744/10^8⟩
theorem cell9396_ok : cell9396.linearCheck = true ∨ cell9396.check = true :=
  Or.inl (by decide +kernel)

def cell9397 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 35, 37], ![66, 78, 186, 426, 450], 6544985/10^8, 212428084/10^8⟩
theorem cell9397_ok : cell9397.linearCheck = true ∨ cell9397.check = true :=
  Or.inr (by decide +kernel)

def cell9398 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 36, 36], ![66, 78, 186, 438, 438], 6544985/10^8, 212280714/10^8⟩
theorem cell9398_ok : cell9398.linearCheck = true ∨ cell9398.check = true :=
  Or.inr (by decide +kernel)

def cell9399 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 38, 39], ![66, 78, 186, 462, 474], 6544985/10^8, 277178158/10^8⟩
theorem cell9399_ok : cell9399.linearCheck = true ∨ cell9399.check = true :=
  Or.inr (by decide +kernel)

def cell9400 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 38, 40], ![66, 78, 186, 462, 486], 6544985/10^8, 289477510/10^8⟩
theorem cell9400_ok : cell9400.linearCheck = true ∨ cell9400.check = true :=
  Or.inl (by decide +kernel)

def cell9401 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 38, 41], ![66, 78, 186, 462, 498], 6544985/10^8, 301195247/10^8⟩
theorem cell9401_ok : cell9401.linearCheck = true ∨ cell9401.check = true :=
  Or.inl (by decide +kernel)

def cell9402 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 39, 39], ![66, 78, 186, 474, 474], 6544985/10^8, 289945400/10^8⟩
theorem cell9402_ok : cell9402.linearCheck = true ∨ cell9402.check = true :=
  Or.inl (by decide +kernel)

def cell9403 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 39, 40], ![66, 78, 186, 474, 486], 6544985/10^8, 302286471/10^8⟩
theorem cell9403_ok : cell9403.linearCheck = true ∨ cell9403.check = true :=
  Or.inl (by decide +kernel)

def cell9404 : QuadraticCell :=
  ⟨48, ![5, 6, 15, 39, 41], ![66, 78, 186, 474, 498], 6544985/10^8, 314052549/10^8⟩
theorem cell9404_ok : cell9404.linearCheck = true ∨ cell9404.check = true :=
  Or.inl (by decide +kernel)

def cell9405 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 36, 36], ![66, 78, 198, 438, 438], 6544985/10^8, 200171155/10^8⟩
theorem cell9405_ok : cell9405.linearCheck = true ∨ cell9405.check = true :=
  Or.inl (by decide +kernel)

def cell9406 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 36, 37], ![66, 78, 198, 438, 450], 6544985/10^8, 213251460/10^8⟩
theorem cell9406_ok : cell9406.linearCheck = true ∨ cell9406.check = true :=
  Or.inr (by decide +kernel)

def cell9407 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 37, 41], ![66, 78, 198, 450, 498], 6544985/10^8, 275762763/10^8⟩
theorem cell9407_ok : cell9407.linearCheck = true ∨ cell9407.check = true :=
  Or.inr (by decide +kernel)

def cell9408 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 38, 40], ![66, 78, 198, 462, 486], 6544985/10^8, 277178158/10^8⟩
theorem cell9408_ok : cell9408.linearCheck = true ∨ cell9408.check = true :=
  Or.inr (by decide +kernel)

def cell9409 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 38, 41], ![66, 78, 198, 462, 498], 6544985/10^8, 288807551/10^8⟩
theorem cell9409_ok : cell9409.linearCheck = true ∨ cell9409.check = true :=
  Or.inl (by decide +kernel)

def cell9410 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 39, 39], ![66, 78, 198, 474, 474], 6544985/10^8, 277672045/10^8⟩
theorem cell9410_ok : cell9410.linearCheck = true ∨ cell9410.check = true :=
  Or.inr (by decide +kernel)

def cell9411 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 39, 40], ![66, 78, 198, 474, 486], 6544985/10^8, 289945400/10^8⟩
theorem cell9411_ok : cell9411.linearCheck = true ∨ cell9411.check = true :=
  Or.inl (by decide +kernel)

def cell9412 : QuadraticCell :=
  ⟨48, ![5, 6, 16, 39, 41], ![66, 78, 198, 474, 498], 6544985/10^8, 301630486/10^8⟩
theorem cell9412_ok : cell9412.linearCheck = true ∨ cell9412.check = true :=
  Or.inl (by decide +kernel)

def cell9413 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 36, 36], ![66, 78, 210, 438, 438], 6544985/10^8, 189006563/10^8⟩
theorem cell9413_ok : cell9413.linearCheck = true ∨ cell9413.check = true :=
  Or.inl (by decide +kernel)

def cell9414 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 36, 37], ![66, 78, 210, 438, 450], 6544985/10^8, 202076263/10^8⟩
theorem cell9414_ok : cell9414.linearCheck = true ∨ cell9414.check = true :=
  Or.inl (by decide +kernel)

def cell9415 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 36, 38], ![66, 78, 210, 438, 462], 6544985/10^8, 214978827/10^8⟩
theorem cell9415_ok : cell9415.linearCheck = true ∨ cell9415.check = true :=
  Or.inr (by decide +kernel)

def cell9416 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 37, 37], ![66, 78, 210, 450, 450], 6544985/10^8, 215147291/10^8⟩
theorem cell9416_ok : cell9416.linearCheck = true ∨ cell9416.check = true :=
  Or.inr (by decide +kernel)

def cell9417 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 38, 41], ![66, 78, 210, 462, 498], 6544985/10^8, 277178158/10^8⟩
theorem cell9417_ok : cell9417.linearCheck = true ∨ cell9417.check = true :=
  Or.inr (by decide +kernel)

def cell9418 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 39, 40], ![66, 78, 210, 474, 486], 6544985/10^8, 278384492/10^8⟩
theorem cell9418_ok : cell9418.linearCheck = true ∨ cell9418.check = true :=
  Or.inl (by decide +kernel)

def cell9419 : QuadraticCell :=
  ⟨48, ![5, 6, 17, 39, 41], ![66, 78, 210, 474, 498], 6544985/10^8, 289945400/10^8⟩
theorem cell9419_ok : cell9419.linearCheck = true ∨ cell9419.check = true :=
  Or.inl (by decide +kernel)

def cell9420 : QuadraticCell :=
  ⟨48, ![5, 6, 18, 36, 36], ![66, 78, 222, 438, 438], 6544985/10^8, 179171470/10^8⟩
theorem cell9420_ok : cell9420.linearCheck = true ∨ cell9420.check = true :=
  Or.inl (by decide +kernel)

def cell9421 : QuadraticCell :=
  ⟨48, ![5, 6, 18, 36, 37], ![66, 78, 222, 438, 450], 6544985/10^8, 192203697/10^8⟩
theorem cell9421_ok : cell9421.linearCheck = true ∨ cell9421.check = true :=
  Or.inl (by decide +kernel)

def cell9422 : QuadraticCell :=
  ⟨48, ![5, 6, 18, 36, 38], ![66, 78, 222, 438, 462], 6544985/10^8, 205004835/10^8⟩
theorem cell9422_ok : cell9422.linearCheck = true ∨ cell9422.check = true :=
  Or.inl (by decide +kernel)

def cell9423 : QuadraticCell :=
  ⟨48, ![5, 6, 18, 37, 37], ![66, 78, 222, 450, 450], 6544985/10^8, 205242082/10^8⟩
theorem cell9423_ok : cell9423.linearCheck = true ∨ cell9423.check = true :=
  Or.inl (by decide +kernel)

def cell9424 : QuadraticCell :=
  ⟨48, ![5, 6, 19, 36, 36], ![66, 78, 234, 438, 438], 6544985/10^8, 171076745/10^8⟩
theorem cell9424_ok : cell9424.linearCheck = true ∨ cell9424.check = true :=
  Or.inl (by decide +kernel)

def cell9425 : QuadraticCell :=
  ⟨48, ![5, 6, 19, 36, 37], ![66, 78, 234, 438, 450], 6544985/10^8, 184024788/10^8⟩
theorem cell9425_ok : cell9425.linearCheck = true ∨ cell9425.check = true :=
  Or.inl (by decide +kernel)

def cell9426 : QuadraticCell :=
  ⟨48, ![5, 6, 19, 36, 38], ![66, 78, 234, 438, 462], 6544985/10^8, 196668131/10^8⟩
theorem cell9426_ok : cell9426.linearCheck = true ∨ cell9426.check = true :=
  Or.inl (by decide +kernel)

def cell9427 : QuadraticCell :=
  ⟨48, ![5, 6, 19, 36, 39], ![66, 78, 234, 438, 474], 6544985/10^8, 208865004/10^8⟩
theorem cell9427_ok : cell9427.linearCheck = true ∨ cell9427.check = true :=
  Or.inl (by decide +kernel)

def cell9428 : QuadraticCell :=
  ⟨48, ![5, 6, 19, 37, 37], ![66, 78, 234, 450, 450], 6544985/10^8, 196990349/10^8⟩
theorem cell9428_ok : cell9428.linearCheck = true ∨ cell9428.check = true :=
  Or.inl (by decide +kernel)

def cell9429 : QuadraticCell :=
  ⟨48, ![5, 6, 19, 37, 38], ![66, 78, 234, 450, 462], 6544985/10^8, 209660933/10^8⟩
theorem cell9429_ok : cell9429.linearCheck = true ∨ cell9429.check = true :=
  Or.inl (by decide +kernel)

def cell9430 : QuadraticCell :=
  ⟨48, ![5, 6, 20, 36, 38], ![66, 78, 246, 438, 462], 6544985/10^8, 190334721/10^8⟩
theorem cell9430_ok : cell9430.linearCheck = true ∨ cell9430.check = true :=
  Or.inl (by decide +kernel)

def cell9431 : QuadraticCell :=
  ⟨48, ![5, 6, 20, 36, 39], ![66, 78, 246, 438, 474], 6544985/10^8, 202242558/10^8⟩
theorem cell9431_ok : cell9431.linearCheck = true ∨ cell9431.check = true :=
  Or.inl (by decide +kernel)

def cell9432 : QuadraticCell :=
  ⟨48, ![5, 6, 20, 37, 38], ![66, 78, 246, 450, 462], 6544985/10^8, 203219924/10^8⟩
theorem cell9432_ok : cell9432.linearCheck = true ∨ cell9432.check = true :=
  Or.inl (by decide +kernel)

def cell9433 : QuadraticCell :=
  ⟨48, ![5, 6, 20, 37, 39], ![66, 78, 246, 450, 474], 6544985/10^8, 215182781/10^8⟩
theorem cell9433_ok : cell9433.linearCheck = true ∨ cell9433.check = true :=
  Or.inr (by decide +kernel)

def cell9434 : QuadraticCell :=
  ⟨48, ![5, 6, 21, 36, 38], ![66, 78, 258, 438, 462], 6544985/10^8, 186321704/10^8⟩
theorem cell9434_ok : cell9434.linearCheck = true ∨ cell9434.check = true :=
  Or.inl (by decide +kernel)

def cell9435 : QuadraticCell :=
  ⟨48, ![5, 6, 21, 36, 39], ![66, 78, 258, 438, 474], 6544985/10^8, 197859920/10^8⟩
theorem cell9435_ok : cell9435.linearCheck = true ∨ cell9435.check = true :=
  Or.inl (by decide +kernel)

def cell9436 : QuadraticCell :=
  ⟨48, ![5, 6, 21, 37, 38], ![66, 78, 258, 450, 462], 6544985/10^8, 199036947/10^8⟩
theorem cell9436_ok : cell9436.linearCheck = true ∨ cell9436.check = true :=
  Or.inl (by decide +kernel)

def cell9437 : QuadraticCell :=
  ⟨48, ![5, 6, 21, 37, 39], ![66, 78, 258, 450, 474], 6544985/10^8, 210663290/10^8⟩
theorem cell9437_ok : cell9437.linearCheck = true ∨ cell9437.check = true :=
  Or.inl (by decide +kernel)

def cell9438 : QuadraticCell :=
  ⟨48, ![5, 6, 22, 36, 38], ![66, 78, 270, 438, 462], 6544985/10^8, 184850293/10^8⟩
theorem cell9438_ok : cell9438.linearCheck = true ∨ cell9438.check = true :=
  Or.inl (by decide +kernel)

def cell9439 : QuadraticCell :=
  ⟨48, ![5, 6, 22, 36, 39], ![66, 78, 270, 438, 474], 6544985/10^8, 195944073/10^8⟩
theorem cell9439_ok : cell9439.linearCheck = true ∨ cell9439.check = true :=
  Or.inl (by decide +kernel)

def cell9440 : QuadraticCell :=
  ⟨48, ![5, 6, 22, 37, 38], ![66, 78, 270, 450, 462], 6544985/10^8, 197328668/10^8⟩
theorem cell9440_ok : cell9440.linearCheck = true ∨ cell9440.check = true :=
  Or.inl (by decide +kernel)

def cell9441 : QuadraticCell :=
  ⟨48, ![5, 6, 22, 37, 39], ![66, 78, 270, 450, 474], 6544985/10^8, 208551186/10^8⟩
theorem cell9441_ok : cell9441.linearCheck = true ∨ cell9441.check = true :=
  Or.inl (by decide +kernel)

def cell9442 : QuadraticCell :=
  ⟨48, ![5, 6, 23, 36, 38], ![66, 78, 282, 438, 462], 6544985/10^8, 186005943/10^8⟩
theorem cell9442_ok : cell9442.linearCheck = true ∨ cell9442.check = true :=
  Or.inl (by decide +kernel)

def cell9443 : QuadraticCell :=
  ⟨48, ![5, 6, 23, 36, 39], ![66, 78, 282, 438, 474], 6544985/10^8, 196599992/10^8⟩
theorem cell9443_ok : cell9443.linearCheck = true ∨ cell9443.check = true :=
  Or.inl (by decide +kernel)

def cell9444 : QuadraticCell :=
  ⟨48, ![5, 6, 23, 37, 38], ![66, 78, 282, 450, 462], 6544985/10^8, 198188329/10^8⟩
theorem cell9444_ok : cell9444.linearCheck = true ∨ cell9444.check = true :=
  Or.inl (by decide +kernel)

def cell9445 : QuadraticCell :=
  ⟨48, ![5, 6, 23, 37, 39], ![66, 78, 282, 450, 474], 6544985/10^8, 208955749/10^8⟩
theorem cell9445_ok : cell9445.linearCheck = true ∨ cell9445.check = true :=
  Or.inl (by decide +kernel)

def cell9446 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 20, 22], ![66, 90, 90, 246, 270], 6544985/10^8, 311937033/10^8⟩
theorem cell9446_ok : cell9446.linearCheck = true ∨ cell9446.check = true :=
  Or.inl (by decide +kernel)

def cell9447 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 20, 23], ![66, 90, 90, 246, 282], 6544985/10^8, 299103233/10^8⟩
theorem cell9447_ok : cell9447.linearCheck = true ∨ cell9447.check = true :=
  Or.inl (by decide +kernel)

def cell9448 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 21, 22], ![66, 90, 90, 258, 270], 6544985/10^8, 298891118/10^8⟩
theorem cell9448_ok : cell9448.linearCheck = true ∨ cell9448.check = true :=
  Or.inl (by decide +kernel)

def cell9449 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 21, 23], ![66, 90, 90, 258, 282], 6544985/10^8, 286049781/10^8⟩
theorem cell9449_ok : cell9449.linearCheck = true ∨ cell9449.check = true :=
  Or.inl (by decide +kernel)

def cell9450 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 22, 22], ![66, 90, 90, 270, 270], 6544985/10^8, 285832286/10^8⟩
theorem cell9450_ok : cell9450.linearCheck = true ∨ cell9450.check = true :=
  Or.inl (by decide +kernel)

def cell9451 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 22, 23], ![66, 90, 90, 270, 282], 6544985/10^8, 272998078/10^8⟩
theorem cell9451_ok : cell9451.linearCheck = true ∨ cell9451.check = true :=
  Or.inr (by decide +kernel)

def cell9452 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 24, 25], ![66, 90, 90, 294, 306], 6544985/10^8, 224344264/10^8⟩
theorem cell9452_ok : cell9452.linearCheck = true ∨ cell9452.check = true :=
  Or.inr (by decide +kernel)

def cell9453 : QuadraticCell :=
  ⟨48, ![5, 7, 7, 25, 25], ![66, 90, 90, 306, 306], 6544985/10^8, 213203351/10^8⟩
theorem cell9453_ok : cell9453.linearCheck = true ∨ cell9453.check = true :=
  Or.inr (by decide +kernel)

def cell9454 : QuadraticCell :=
  ⟨48, ![5, 7, 8, 20, 22], ![66, 90, 102, 246, 270], 6544985/10^8, 314825134/10^8⟩
theorem cell9454_ok : cell9454.linearCheck = true ∨ cell9454.check = true :=
  Or.inl (by decide +kernel)

def cell9455 : QuadraticCell :=
  ⟨48, ![5, 7, 8, 20, 23], ![66, 90, 102, 246, 282], 6544985/10^8, 301897234/10^8⟩
theorem cell9455_ok : cell9455.linearCheck = true ∨ cell9455.check = true :=
  Or.inl (by decide +kernel)

def cell9456 : QuadraticCell :=
  ⟨48, ![5, 7, 8, 21, 22], ![66, 90, 102, 258, 270], 6544985/10^8, 301830061/10^8⟩
theorem cell9456_ok : cell9456.linearCheck = true ∨ cell9456.check = true :=
  Or.inl (by decide +kernel)

def cell9457 : QuadraticCell :=
  ⟨48, ![5, 7, 8, 21, 23], ![66, 90, 102, 258, 282], 6544985/10^8, 288892724/10^8⟩
theorem cell9457_ok : cell9457.linearCheck = true ∨ cell9457.check = true :=
  Or.inl (by decide +kernel)

def cell9458 : QuadraticCell :=
  ⟨48, ![5, 7, 8, 25, 25], ![66, 90, 102, 306, 306], 6544985/10^8, 214736638/10^8⟩
theorem cell9458_ok : cell9458.linearCheck = true ∨ cell9458.check = true :=
  Or.inr (by decide +kernel)

def cell9459 : QuadraticCell :=
  ⟨48, ![5, 7, 9, 20, 22], ![66, 90, 114, 246, 270], 6544985/10^8, 316554574/10^8⟩
theorem cell9459_ok : cell9459.linearCheck = true ∨ cell9459.check = true :=
  Or.inl (by decide +kernel)

def cell9460 : QuadraticCell :=
  ⟨48, ![5, 7, 9, 20, 23], ![66, 90, 114, 246, 282], 6544985/10^8, 303554450/10^8⟩
theorem cell9460_ok : cell9460.linearCheck = true ∨ cell9460.check = true :=
  Or.inl (by decide +kernel)

def cell9461 : QuadraticCell :=
  ⟨48, ![5, 7, 9, 21, 22], ![66, 90, 114, 258, 270], 6544985/10^8, 303633527/10^8⟩
theorem cell9461_ok : cell9461.linearCheck = true ∨ cell9461.check = true :=
  Or.inl (by decide +kernel)

def cell9462 : QuadraticCell :=
  ⟨48, ![5, 7, 9, 21, 23], ![66, 90, 114, 258, 282], 6544985/10^8, 290624105/10^8⟩
theorem cell9462_ok : cell9462.linearCheck = true ∨ cell9462.check = true :=
  Or.inl (by decide +kernel)

def cell9463 : QuadraticCell :=
  ⟨48, ![5, 7, 9, 25, 25], ![66, 90, 114, 306, 306], 6544985/10^8, 215355133/10^8⟩
theorem cell9463_ok : cell9463.linearCheck = true ∨ cell9463.check = true :=
  Or.inr (by decide +kernel)

def cell9464 : QuadraticCell :=
  ⟨48, ![5, 7, 12, 36, 39], ![66, 90, 150, 438, 474], 6544985/10^8, 281311412/10^8⟩
theorem cell9464_ok : cell9464.linearCheck = true ∨ cell9464.check = true :=
  Or.inl (by decide +kernel)

def cell9465 : QuadraticCell :=
  ⟨48, ![5, 7, 12, 37, 38], ![66, 90, 150, 450, 462], 6544985/10^8, 281499550/10^8⟩
theorem cell9465_ok : cell9465.linearCheck = true ∨ cell9465.check = true :=
  Or.inl (by decide +kernel)

def cell9466 : QuadraticCell :=
  ⟨48, ![5, 7, 12, 37, 39], ![66, 90, 150, 450, 474], 6544985/10^8, 294350204/10^8⟩
theorem cell9466_ok : cell9466.linearCheck = true ∨ cell9466.check = true :=
  Or.inl (by decide +kernel)

def cell9467 : QuadraticCell :=
  ⟨48, ![5, 7, 13, 34, 36], ![66, 90, 162, 414, 438], 6544985/10^8, 204299728/10^8⟩
theorem cell9467_ok : cell9467.linearCheck = true ∨ cell9467.check = true :=
  Or.inl (by decide +kernel)

def cell9468 : QuadraticCell :=
  ⟨48, ![5, 7, 13, 37, 39], ![66, 90, 162, 450, 474], 6544985/10^8, 281311412/10^8⟩
theorem cell9468_ok : cell9468.linearCheck = true ∨ cell9468.check = true :=
  Or.inl (by decide +kernel)

def cell9469 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 34, 36], ![66, 90, 174, 414, 438], 6544985/10^8, 191221392/10^8⟩
theorem cell9469_ok : cell9469.linearCheck = true ∨ cell9469.check = true :=
  Or.inl (by decide +kernel)

def cell9470 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 34, 37], ![66, 90, 174, 414, 450], 6544985/10^8, 204225898/10^8⟩
theorem cell9470_ok : cell9470.linearCheck = true ∨ cell9470.check = true :=
  Or.inl (by decide +kernel)

def cell9471 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 35, 36], ![66, 90, 174, 426, 438], 6544985/10^8, 203456817/10^8⟩
theorem cell9471_ok : cell9471.linearCheck = true ∨ cell9471.check = true :=
  Or.inl (by decide +kernel)

def cell9472 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 38, 39], ![66, 90, 174, 462, 474], 6544985/10^8, 281311412/10^8⟩
theorem cell9472_ok : cell9472.linearCheck = true ∨ cell9472.check = true :=
  Or.inl (by decide +kernel)

def cell9473 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 38, 40], ![66, 90, 174, 462, 486], 6544985/10^8, 293792324/10^8⟩
theorem cell9473_ok : cell9473.linearCheck = true ∨ cell9473.check = true :=
  Or.inl (by decide +kernel)

def cell9474 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 38, 41], ![66, 90, 174, 462, 498], 6544985/10^8, 305740500/10^8⟩
theorem cell9474_ok : cell9474.linearCheck = true ∨ cell9474.check = true :=
  Or.inl (by decide +kernel)

def cell9475 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 39, 39], ![66, 90, 174, 474, 474], 6544985/10^8, 294190103/10^8⟩
theorem cell9475_ok : cell9475.linearCheck = true ∨ cell9475.check = true :=
  Or.inl (by decide +kernel)

def cell9476 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 39, 40], ![66, 90, 174, 474, 486], 6544985/10^8, 306700039/10^8⟩
theorem cell9476_ok : cell9476.linearCheck = true ∨ cell9476.check = true :=
  Or.inl (by decide +kernel)

def cell9477 : QuadraticCell :=
  ⟨48, ![5, 7, 14, 39, 41], ![66, 90, 174, 474, 498], 6544985/10^8, 318682887/10^8⟩
theorem cell9477_ok : cell9477.linearCheck = true ∨ cell9477.check = true :=
  Or.inl (by decide +kernel)

def cell9478 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 34, 36], ![66, 90, 186, 414, 438], 6544985/10^8, 178298870/10^8⟩
theorem cell9478_ok : cell9478.linearCheck = true ∨ cell9478.check = true :=
  Or.inl (by decide +kernel)

def cell9479 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 34, 37], ![66, 90, 186, 414, 450], 6544985/10^8, 191317900/10^8⟩
theorem cell9479_ok : cell9479.linearCheck = true ∨ cell9479.check = true :=
  Or.inl (by decide +kernel)

def cell9480 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 34, 38], ![66, 90, 186, 414, 462], 6544985/10^8, 204390061/10^8⟩
theorem cell9480_ok : cell9480.linearCheck = true ∨ cell9480.check = true :=
  Or.inl (by decide +kernel)

def cell9481 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 35, 36], ![66, 90, 186, 426, 438], 6544985/10^8, 190586422/10^8⟩
theorem cell9481_ok : cell9481.linearCheck = true ∨ cell9481.check = true :=
  Or.inl (by decide +kernel)

def cell9482 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 35, 37], ![66, 90, 186, 426, 450], 6544985/10^8, 203631483/10^8⟩
theorem cell9482_ok : cell9482.linearCheck = true ∨ cell9482.check = true :=
  Or.inl (by decide +kernel)

def cell9483 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 36, 36], ![66, 90, 186, 438, 438], 6544985/10^8, 203405206/10^8⟩
theorem cell9483_ok : cell9483.linearCheck = true ∨ cell9483.check = true :=
  Or.inl (by decide +kernel)

def cell9484 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 38, 40], ![66, 90, 186, 462, 486], 6544985/10^8, 280900607/10^8⟩
theorem cell9484_ok : cell9484.linearCheck = true ∨ cell9484.check = true :=
  Or.inl (by decide +kernel)

def cell9485 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 38, 41], ![66, 90, 186, 462, 498], 6544985/10^8, 292810399/10^8⟩
theorem cell9485_ok : cell9485.linearCheck = true ∨ cell9485.check = true :=
  Or.inl (by decide +kernel)

def cell9486 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 39, 39], ![66, 90, 186, 474, 474], 6544985/10^8, 281311412/10^8⟩
theorem cell9486_ok : cell9486.linearCheck = true ∨ cell9486.check = true :=
  Or.inl (by decide +kernel)

def cell9487 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 39, 40], ![66, 90, 186, 474, 486], 6544985/10^8, 293792324/10^8⟩
theorem cell9487_ok : cell9487.linearCheck = true ∨ cell9487.check = true :=
  Or.inl (by decide +kernel)

def cell9488 : QuadraticCell :=
  ⟨48, ![5, 7, 15, 39, 41], ![66, 90, 186, 474, 498], 6544985/10^8, 305740500/10^8⟩
theorem cell9488_ok : cell9488.linearCheck = true ∨ cell9488.check = true :=
  Or.inl (by decide +kernel)

def cell9489 : QuadraticCell :=
  ⟨48, ![5, 7, 16, 36, 36], ![66, 90, 198, 438, 438], 6544985/10^8, 191075963/10^8⟩
theorem cell9489_ok : cell9489.linearCheck = true ∨ cell9489.check = true :=
  Or.inl (by decide +kernel)

def cell9490 : QuadraticCell :=
  ⟨48, ![5, 7, 16, 36, 37], ![66, 90, 198, 438, 450], 6544985/10^8, 204146374/10^8⟩
theorem cell9490_ok : cell9490.linearCheck = true ∨ cell9490.check = true :=
  Or.inl (by decide +kernel)

def cell9491 : QuadraticCell :=
  ⟨48, ![5, 7, 16, 38, 41], ![66, 90, 198, 462, 498], 6544985/10^8, 280285766/10^8⟩
theorem cell9491_ok : cell9491.linearCheck = true ∨ cell9491.check = true :=
  Or.inl (by decide +kernel)

def cell9492 : QuadraticCell :=
  ⟨48, ![5, 7, 16, 39, 40], ![66, 90, 198, 474, 486], 6544985/10^8, 281311412/10^8⟩
theorem cell9492_ok : cell9492.linearCheck = true ∨ cell9492.check = true :=
  Or.inl (by decide +kernel)

def cell9493 : QuadraticCell :=
  ⟨48, ![5, 7, 16, 39, 41], ![66, 90, 198, 474, 498], 6544985/10^8, 293189625/10^8⟩
theorem cell9493_ok : cell9493.linearCheck = true ∨ cell9493.check = true :=
  Or.inl (by decide +kernel)

def cell9494 : QuadraticCell :=
  ⟨48, ![5, 7, 17, 36, 36], ![66, 90, 210, 438, 438], 6544985/10^8, 179592825/10^8⟩
theorem cell9494_ok : cell9494.linearCheck = true ∨ cell9494.check = true :=
  Or.inl (by decide +kernel)

def cell9495 : QuadraticCell :=
  ⟨48, ![5, 7, 17, 36, 37], ![66, 90, 210, 438, 450], 6544985/10^8, 192673149/10^8⟩
theorem cell9495_ok : cell9495.linearCheck = true ∨ cell9495.check = true :=
  Or.inl (by decide +kernel)

def cell9496 : QuadraticCell :=
  ⟨48, ![5, 7, 17, 36, 38], ![66, 90, 210, 438, 462], 6544985/10^8, 205659185/10^8⟩
theorem cell9496_ok : cell9496.linearCheck = true ∨ cell9496.check = true :=
  Or.inl (by decide +kernel)

def cell9497 : QuadraticCell :=
  ⟨48, ![5, 7, 17, 37, 37], ![66, 90, 210, 450, 450], 6544985/10^8, 205753511/10^8⟩
theorem cell9497_ok : cell9497.linearCheck = true ∨ cell9497.check = true :=
  Or.inl (by decide +kernel)

def cell9498 : QuadraticCell :=
  ⟨48, ![5, 7, 17, 39, 41], ![66, 90, 210, 474, 498], 6544985/10^8, 281311412/10^8⟩
theorem cell9498_ok : cell9498.linearCheck = true ∨ cell9498.check = true :=
  Or.inl (by decide +kernel)

def cell9499 : QuadraticCell :=
  ⟨48, ![5, 7, 18, 36, 36], ![66, 90, 222, 438, 438], 6544985/10^8, 169343392/10^8⟩
theorem cell9499_ok : cell9499.linearCheck = true ∨ cell9499.check = true :=
  Or.inl (by decide +kernel)

def cell9500 : QuadraticCell :=
  ⟨48, ![5, 7, 18, 36, 37], ![66, 90, 222, 438, 450], 6544985/10^8, 182414512/10^8⟩
theorem cell9500_ok : cell9500.linearCheck = true ∨ cell9500.check = true :=
  Or.inl (by decide +kernel)

def cell9501 : QuadraticCell :=
  ⟨48, ![5, 7, 18, 36, 38], ![66, 90, 222, 438, 462], 6544985/10^8, 195323971/10^8⟩
theorem cell9501_ok : cell9501.linearCheck = true ∨ cell9501.check = true :=
  Or.inl (by decide +kernel)

def cell9502 : QuadraticCell :=
  ⟨48, ![5, 7, 18, 36, 39], ![66, 90, 222, 438, 474], 6544985/10^8, 207901289/10^8⟩
theorem cell9502_ok : cell9502.linearCheck = true ∨ cell9502.check = true :=
  Or.inl (by decide +kernel)

def cell9503 : QuadraticCell :=
  ⟨48, ![5, 7, 18, 37, 37], ![66, 90, 222, 450, 450], 6544985/10^8, 195486903/10^8⟩
theorem cell9503_ok : cell9503.linearCheck = true ∨ cell9503.check = true :=
  Or.inl (by decide +kernel)

def cell9504 : QuadraticCell :=
  ⟨48, ![5, 7, 18, 37, 38], ![66, 90, 222, 450, 462], 6544985/10^8, 208400592/10^8⟩
theorem cell9504_ok : cell9504.linearCheck = true ∨ cell9504.check = true :=
  Or.inl (by decide +kernel)

def cell9505 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 36, 36], ![66, 90, 234, 438, 438], 6544985/10^8, 160754539/10^8⟩
theorem cell9505_ok : cell9505.linearCheck = true ∨ cell9505.check = true :=
  Or.inl (by decide +kernel)

def cell9506 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 36, 37], ![66, 90, 234, 438, 450], 6544985/10^8, 173775474/10^8⟩
theorem cell9506_ok : cell9506.linearCheck = true ∨ cell9506.check = true :=
  Or.inl (by decide +kernel)

def cell9507 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 36, 38], ![66, 90, 234, 438, 462], 6544985/10^8, 186555153/10^8⟩
theorem cell9507_ok : cell9507.linearCheck = true ∨ cell9507.check = true :=
  Or.inl (by decide +kernel)

def cell9508 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 36, 39], ![66, 90, 234, 438, 474], 6544985/10^8, 198942099/10^8⟩
theorem cell9508_ok : cell9508.linearCheck = true ∨ cell9508.check = true :=
  Or.inl (by decide +kernel)

def cell9509 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 37, 37], ![66, 90, 234, 450, 450], 6544985/10^8, 186804750/10^8⟩
theorem cell9509_ok : cell9509.linearCheck = true ∨ cell9509.check = true :=
  Or.inl (by decide +kernel)

def cell9510 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 37, 38], ![66, 90, 234, 450, 462], 6544985/10^8, 199600106/10^8⟩
theorem cell9510_ok : cell9510.linearCheck = true ∨ cell9510.check = true :=
  Or.inl (by decide +kernel)

def cell9511 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 37, 39], ![66, 90, 234, 450, 474], 6544985/10^8, 212004436/10^8⟩
theorem cell9511_ok : cell9511.linearCheck = true ∨ cell9511.check = true :=
  Or.inl (by decide +kernel)

def cell9512 : QuadraticCell :=
  ⟨48, ![5, 7, 19, 38, 38], ![66, 90, 234, 462, 462], 6544985/10^8, 212430213/10^8⟩
theorem cell9512_ok : cell9512.linearCheck = true ∨ cell9512.check = true :=
  Or.inr (by decide +kernel)

def cell9513 : QuadraticCell :=
  ⟨48, ![5, 7, 20, 36, 38], ![66, 90, 246, 438, 462], 6544985/10^8, 179741789/10^8⟩
theorem cell9513_ok : cell9513.linearCheck = true ∨ cell9513.check = true :=
  Or.inl (by decide +kernel)

def cell9514 : QuadraticCell :=
  ⟨48, ![5, 7, 20, 36, 39], ![66, 90, 246, 438, 474], 6544985/10^8, 191861289/10^8⟩
theorem cell9514_ok : cell9514.linearCheck = true ∨ cell9514.check = true :=
  Or.inl (by decide +kernel)

def cell9515 : QuadraticCell :=
  ⟨48, ![5, 7, 20, 37, 38], ![66, 90, 246, 450, 462], 6544985/10^8, 192707463/10^8⟩
theorem cell9515_ok : cell9515.linearCheck = true ∨ cell9515.check = true :=
  Or.inl (by decide +kernel)

def cell9516 : QuadraticCell :=
  ⟨48, ![5, 7, 20, 37, 39], ![66, 90, 246, 450, 474], 6544985/10^8, 204866676/10^8⟩
theorem cell9516_ok : cell9516.linearCheck = true ∨ cell9516.check = true :=
  Or.inl (by decide +kernel)

def cell9517 : QuadraticCell :=
  ⟨48, ![5, 7, 21, 36, 38], ![66, 90, 258, 438, 462], 6544985/10^8, 175234165/10^8⟩
theorem cell9517_ok : cell9517.linearCheck = true ∨ cell9517.check = true :=
  Or.inl (by decide +kernel)

def cell9518 : QuadraticCell :=
  ⟨48, ![5, 7, 21, 36, 39], ![66, 90, 258, 438, 474], 6544985/10^8, 186999146/10^8⟩
theorem cell9518_ok : cell9518.linearCheck = true ∨ cell9518.check = true :=
  Or.inl (by decide +kernel)

def cell9519 : QuadraticCell :=
  ⟨48, ![5, 7, 21, 37, 38], ![66, 90, 258, 450, 462], 6544985/10^8, 188055751/10^8⟩
theorem cell9519_ok : cell9519.linearCheck = true ∨ cell9519.check = true :=
  Or.inl (by decide +kernel)

def cell9520 : QuadraticCell :=
  ⟨48, ![5, 7, 21, 37, 39], ![66, 90, 258, 450, 474], 6544985/10^8, 199892918/10^8⟩
theorem cell9520_ok : cell9520.linearCheck = true ∨ cell9520.check = true :=
  Or.inl (by decide +kernel)

def cell9521 : QuadraticCell :=
  ⟨48, ![5, 7, 22, 36, 38], ![66, 90, 270, 438, 462], 6544985/10^8, 173291401/10^8⟩
theorem cell9521_ok : cell9521.linearCheck = true ∨ cell9521.check = true :=
  Or.inl (by decide +kernel)

def cell9522 : QuadraticCell :=
  ⟨48, ![5, 7, 22, 36, 39], ![66, 90, 270, 438, 474], 6544985/10^8, 184616510/10^8⟩
theorem cell9522_ok : cell9522.linearCheck = true ∨ cell9522.check = true :=
  Or.inl (by decide +kernel)

def cell9523 : QuadraticCell :=
  ⟨48, ![5, 7, 22, 37, 38], ![66, 90, 270, 450, 462], 6544985/10^8, 185894880/10^8⟩
theorem cell9523_ok : cell9523.linearCheck = true ∨ cell9523.check = true :=
  Or.inl (by decide +kernel)

def cell9524 : QuadraticCell :=
  ⟨48, ![5, 7, 22, 37, 39], ![66, 90, 270, 450, 474], 6544985/10^8, 197334228/10^8⟩
theorem cell9524_ok : cell9524.linearCheck = true ∨ cell9524.check = true :=
  Or.inl (by decide +kernel)

def cell9525 : QuadraticCell :=
  ⟨48, ![5, 7, 23, 36, 38], ![66, 90, 282, 438, 462], 6544985/10^8, 174032718/10^8⟩
theorem cell9525_ok : cell9525.linearCheck = true ∨ cell9525.check = true :=
  Or.inl (by decide +kernel)

def cell9526 : QuadraticCell :=
  ⟨48, ![5, 7, 23, 36, 39], ![66, 90, 282, 438, 474], 6544985/10^8, 184850292/10^8⟩
theorem cell9526_ok : cell9526.linearCheck = true ∨ cell9526.check = true :=
  Or.inl (by decide +kernel)

def cell9527 : QuadraticCell :=
  ⟨48, ![5, 7, 23, 37, 38], ![66, 90, 282, 450, 462], 6544985/10^8, 186348636/10^8⟩
theorem cell9527_ok : cell9527.linearCheck = true ∨ cell9527.check = true :=
  Or.inl (by decide +kernel)

def cell9528 : QuadraticCell :=
  ⟨48, ![5, 7, 23, 37, 39], ![66, 90, 282, 450, 474], 6544985/10^8, 197328667/10^8⟩
theorem cell9528_ok : cell9528.linearCheck = true ∨ cell9528.check = true :=
  Or.inl (by decide +kernel)

def cell9529 : QuadraticCell :=
  ⟨48, ![5, 8, 8, 22, 22], ![66, 102, 102, 270, 270], 6544985/10^8, 292226168/10^8⟩
theorem cell9529_ok : cell9529.linearCheck = true ∨ cell9529.check = true :=
  Or.inl (by decide +kernel)

def cell9530 : QuadraticCell :=
  ⟨48, ![5, 8, 8, 22, 23], ![66, 102, 102, 270, 282], 6544985/10^8, 279216897/10^8⟩
theorem cell9530_ok : cell9530.linearCheck = true ∨ cell9530.check = true :=
  Or.inl (by decide +kernel)

def cell9531 : QuadraticCell :=
  ⟨48, ![5, 8, 8, 25, 25], ![66, 102, 102, 306, 306], 6544985/10^8, 217048805/10^8⟩
theorem cell9531_ok : cell9531.linearCheck = true ∨ cell9531.check = true :=
  Or.inr (by decide +kernel)

def cell9532 : QuadraticCell :=
  ⟨48, ![5, 8, 9, 22, 22], ![66, 102, 114, 270, 270], 6544985/10^8, 294588998/10^8⟩
theorem cell9532_ok : cell9532.linearCheck = true ∨ cell9532.check = true :=
  Or.inl (by decide +kernel)

def cell9533 : QuadraticCell :=
  ⟨48, ![5, 8, 9, 22, 23], ![66, 102, 114, 270, 282], 6544985/10^8, 281531615/10^8⟩
theorem cell9533_ok : cell9533.linearCheck = true ∨ cell9533.check = true :=
  Or.inl (by decide +kernel)

def cell9534 : QuadraticCell :=
  ⟨48, ![5, 8, 9, 22, 24], ![66, 102, 114, 270, 294], 6544985/10^8, 268702660/10^8⟩
theorem cell9534_ok : cell9534.linearCheck = true ∨ cell9534.check = true :=
  Or.inr (by decide +kernel)

def cell9535 : QuadraticCell :=
  ⟨48, ![5, 8, 9, 25, 25], ![66, 102, 114, 306, 306], 6544985/10^8, 218438713/10^8⟩
theorem cell9535_ok : cell9535.linearCheck = true ∨ cell9535.check = true :=
  Or.inr (by decide +kernel)

def cell9536 : QuadraticCell :=
  ⟨48, ![5, 8, 14, 34, 36], ![66, 102, 174, 414, 438], 6544985/10^8, 182020889/10^8⟩
theorem cell9536_ok : cell9536.linearCheck = true ∨ cell9536.check = true :=
  Or.inl (by decide +kernel)

def cell9537 : QuadraticCell :=
  ⟨48, ![5, 8, 14, 34, 37], ![66, 102, 174, 414, 450], 6544985/10^8, 194942840/10^8⟩
theorem cell9537_ok : cell9537.linearCheck = true ∨ cell9537.check = true :=
  Or.inl (by decide +kernel)

def cell9538 : QuadraticCell :=
  ⟨48, ![5, 8, 14, 35, 36], ![66, 102, 174, 426, 438], 6544985/10^8, 194021913/10^8⟩
theorem cell9538_ok : cell9538.linearCheck = true ∨ cell9538.check = true :=
  Or.inl (by decide +kernel)

def cell9539 : QuadraticCell :=
  ⟨48, ![5, 8, 14, 35, 37], ![66, 102, 174, 426, 450], 6544985/10^8, 206993128/10^8⟩
theorem cell9539_ok : cell9539.linearCheck = true ∨ cell9539.check = true :=
  Or.inl (by decide +kernel)

def cell9540 : QuadraticCell :=
  ⟨48, ![5, 8, 14, 36, 36], ![66, 102, 174, 438, 438], 6544985/10^8, 206675578/10^8⟩
theorem cell9540_ok : cell9540.linearCheck = true ∨ cell9540.check = true :=
  Or.inl (by decide +kernel)

def cell9541 : QuadraticCell :=
  ⟨48, ![5, 8, 15, 34, 36], ![66, 102, 186, 414, 438], 6544985/10^8, 169011218/10^8⟩
theorem cell9541_ok : cell9541.linearCheck = true ∨ cell9541.check = true :=
  Or.inl (by decide +kernel)

def cell9542 : QuadraticCell :=
  ⟨48, ![5, 8, 15, 34, 37], ![66, 102, 186, 414, 450], 6544985/10^8, 181948767/10^8⟩
theorem cell9542_ok : cell9542.linearCheck = true ∨ cell9542.check = true :=
  Or.inl (by decide +kernel)

def cell9543 : QuadraticCell :=
  ⟨48, ![5, 8, 15, 35, 36], ![66, 102, 186, 426, 438], 6544985/10^8, 181056158/10^8⟩
theorem cell9543_ok : cell9543.linearCheck = true ∨ cell9543.check = true :=
  Or.inl (by decide +kernel)

def cell9544 : QuadraticCell :=
  ⟨48, ![5, 8, 15, 35, 37], ![66, 102, 186, 426, 450], 6544985/10^8, 194042364/10^8⟩
theorem cell9544_ok : cell9544.linearCheck = true ∨ cell9544.check = true :=
  Or.inl (by decide +kernel)

def cell9545 : QuadraticCell :=
  ⟨48, ![5, 8, 15, 36, 36], ![66, 102, 186, 438, 438], 6544985/10^8, 193740722/10^8⟩
theorem cell9545_ok : cell9545.linearCheck = true ∨ cell9545.check = true :=
  Or.inl (by decide +kernel)

def cell9546 : QuadraticCell :=
  ⟨48, ![5, 8, 15, 36, 37], ![66, 102, 186, 438, 450], 6544985/10^8, 206750701/10^8⟩
theorem cell9546_ok : cell9546.linearCheck = true ∨ cell9546.check = true :=
  Or.inl (by decide +kernel)

def cell9547 : QuadraticCell :=
  ⟨48, ![5, 8, 16, 36, 36], ![66, 102, 198, 438, 438], 6544985/10^8, 181226146/10^8⟩
theorem cell9547_ok : cell9547.linearCheck = true ∨ cell9547.check = true :=
  Or.inl (by decide +kernel)

def cell9548 : QuadraticCell :=
  ⟨48, ![5, 8, 16, 36, 37], ![66, 102, 198, 438, 450], 6544985/10^8, 194260506/10^8⟩
theorem cell9548_ok : cell9548.linearCheck = true ∨ cell9548.check = true :=
  Or.inl (by decide +kernel)

def cell9549 : QuadraticCell :=
  ⟨48, ![5, 8, 16, 36, 38], ![66, 102, 198, 438, 462], 6544985/10^8, 207326032/10^8⟩
theorem cell9549_ok : cell9549.linearCheck = true ∨ cell9549.check = true :=
  Or.inl (by decide +kernel)

def cell9550 : QuadraticCell :=
  ⟨48, ![5, 8, 16, 37, 37], ![66, 102, 198, 450, 450], 6544985/10^8, 207300695/10^8⟩
theorem cell9550_ok : cell9550.linearCheck = true ∨ cell9550.check = true :=
  Or.inl (by decide +kernel)

def cell9551 : QuadraticCell :=
  ⟨48, ![5, 8, 17, 36, 36], ![66, 102, 210, 438, 438], 6544985/10^8, 169462183/10^8⟩
theorem cell9551_ok : cell9551.linearCheck = true ∨ cell9551.check = true :=
  Or.inl (by decide +kernel)

def cell9552 : QuadraticCell :=
  ⟨48, ![5, 8, 17, 36, 37], ![66, 102, 210, 438, 450], 6544985/10^8, 182524795/10^8⟩
theorem cell9552_ok : cell9552.linearCheck = true ∨ cell9552.check = true :=
  Or.inl (by decide +kernel)

def cell9553 : QuadraticCell :=
  ⟨48, ![5, 8, 17, 36, 38], ![66, 102, 210, 438, 462], 6544985/10^8, 195566059/10^8⟩
theorem cell9553_ok : cell9553.linearCheck = true ∨ cell9553.check = true :=
  Or.inl (by decide +kernel)

def cell9554 : QuadraticCell :=
  ⟨48, ![5, 8, 17, 36, 39], ![66, 102, 210, 438, 474], 6544985/10^8, 208387645/10^8⟩
theorem cell9554_ok : cell9554.linearCheck = true ∨ cell9554.check = true :=
  Or.inl (by decide +kernel)

def cell9555 : QuadraticCell :=
  ⟨48, ![5, 8, 17, 37, 37], ![66, 102, 210, 450, 450], 6544985/10^8, 195589816/10^8⟩
theorem cell9555_ok : cell9555.linearCheck = true ∨ cell9555.check = true :=
  Or.inl (by decide +kernel)

def cell9556 : QuadraticCell :=
  ⟨48, ![5, 8, 17, 37, 38], ![66, 102, 210, 450, 462], 6544985/10^8, 208627506/10^8⟩
theorem cell9556_ok : cell9556.linearCheck = true ∨ cell9556.check = true :=
  Or.inl (by decide +kernel)

def cell9557 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 18, 38], ![66, 102, 222, 222, 462], 6544985/10^8, 217738954/10^8⟩
theorem cell9557_ok : cell9557.linearCheck = true ∨ cell9557.check = true :=
  Or.inr (by decide +kernel)

def cell9558 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 19, 38], ![66, 102, 222, 234, 462], 6544985/10^8, 204861612/10^8⟩
theorem cell9558_ok : cell9558.linearCheck = true ∨ cell9558.check = true :=
  Or.inl (by decide +kernel)

def cell9559 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 19, 39], ![66, 102, 222, 234, 474], 6544985/10^8, 214985896/10^8⟩
theorem cell9559_ok : cell9559.linearCheck = true ∨ cell9559.check = true :=
  Or.inr (by decide +kernel)

def cell9560 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 20, 40], ![66, 102, 222, 246, 486], 6544985/10^8, 213256820/10^8⟩
theorem cell9560_ok : cell9560.linearCheck = true ∨ cell9560.check = true :=
  Or.inr (by decide +kernel)

def cell9561 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 21, 40], ![66, 102, 222, 258, 486], 6544985/10^8, 200332184/10^8⟩
theorem cell9561_ok : cell9561.linearCheck = true ∨ cell9561.check = true :=
  Or.inl (by decide +kernel)

def cell9562 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 21, 41], ![66, 102, 222, 258, 498], 6544985/10^8, 212606512/10^8⟩
theorem cell9562_ok : cell9562.linearCheck = true ∨ cell9562.check = true :=
  Or.inr (by decide +kernel)

def cell9563 : QuadraticCell :=
  ⟨48, ![5, 8, 18, 38, 38], ![66, 102, 222, 462, 462], 6544985/10^8, 210983829/10^8⟩
theorem cell9563_ok : cell9563.linearCheck = true ∨ cell9563.check = true :=
  Or.inl (by decide +kernel)

def cell9564 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 19, 38], ![66, 102, 234, 234, 462], 6544985/10^8, 192011754/10^8⟩
theorem cell9564_ok : cell9564.linearCheck = true ∨ cell9564.check = true :=
  Or.inl (by decide +kernel)

def cell9565 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 19, 39], ![66, 102, 234, 234, 474], 6544985/10^8, 202046555/10^8⟩
theorem cell9565_ok : cell9565.linearCheck = true ∨ cell9565.check = true :=
  Or.inl (by decide +kernel)

def cell9566 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 19, 40], ![66, 102, 234, 234, 486], 6544985/10^8, 213343296/10^8⟩
theorem cell9566_ok : cell9566.linearCheck = true ∨ cell9566.check = true :=
  Or.inr (by decide +kernel)

def cell9567 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 20, 40], ![66, 102, 234, 246, 486], 6544985/10^8, 200263495/10^8⟩
theorem cell9567_ok : cell9567.linearCheck = true ∨ cell9567.check = true :=
  Or.inl (by decide +kernel)

def cell9568 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 20, 41], ![66, 102, 234, 246, 498], 6544985/10^8, 212461352/10^8⟩
theorem cell9568_ok : cell9568.linearCheck = true ∨ cell9568.check = true :=
  Or.inr (by decide +kernel)

def cell9569 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 21, 40], ![66, 102, 234, 258, 486], 6544985/10^8, 187324652/10^8⟩
theorem cell9569_ok : cell9569.linearCheck = true ∨ cell9569.check = true :=
  Or.inl (by decide +kernel)

def cell9570 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 21, 41], ![66, 102, 234, 258, 498], 6544985/10^8, 199570852/10^8⟩
theorem cell9570_ok : cell9570.linearCheck = true ∨ cell9570.check = true :=
  Or.inl (by decide +kernel)

def cell9571 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 38, 38], ![66, 102, 234, 462, 462], 6544985/10^8, 201734351/10^8⟩
theorem cell9571_ok : cell9571.linearCheck = true ∨ cell9571.check = true :=
  Or.inl (by decide +kernel)

def cell9572 : QuadraticCell :=
  ⟨48, ![5, 8, 19, 38, 39], ![66, 102, 234, 462, 474], 6544985/10^8, 214320749/10^8⟩
theorem cell9572_ok : cell9572.linearCheck = true ∨ cell9572.check = true :=
  Or.inr (by decide +kernel)

def cell9573 : QuadraticCell :=
  ⟨48, ![5, 8, 20, 38, 38], ![66, 102, 246, 462, 462], 6544985/10^8, 194295488/10^8⟩
theorem cell9573_ok : cell9573.linearCheck = true ∨ cell9573.check = true :=
  Or.inl (by decide +kernel)

def cell9574 : QuadraticCell :=
  ⟨48, ![5, 8, 20, 38, 39], ![66, 102, 246, 462, 474], 6544985/10^8, 206678208/10^8⟩
theorem cell9574_ok : cell9574.linearCheck = true ∨ cell9574.check = true :=
  Or.inl (by decide +kernel)

def cell9575 : QuadraticCell :=
  ⟨48, ![5, 8, 21, 38, 38], ![66, 102, 258, 462, 462], 6544985/10^8, 189014676/10^8⟩
theorem cell9575_ok : cell9575.linearCheck = true ∨ cell9575.check = true :=
  Or.inl (by decide +kernel)

def cell9576 : QuadraticCell :=
  ⟨48, ![5, 8, 21, 38, 39], ![66, 102, 258, 462, 474], 6544985/10^8, 201121150/10^8⟩
theorem cell9576_ok : cell9576.linearCheck = true ∨ cell9576.check = true :=
  Or.inl (by decide +kernel)

def cell9577 : QuadraticCell :=
  ⟨48, ![5, 8, 21, 39, 39], ![66, 102, 258, 474, 474], 6544985/10^8, 213342663/10^8⟩
theorem cell9577_ok : cell9577.linearCheck = true ∨ cell9577.check = true :=
  Or.inr (by decide +kernel)

def cell9578 : QuadraticCell :=
  ⟨48, ![5, 9, 9, 22, 22], ![66, 114, 114, 270, 270], 6544985/10^8, 297508702/10^8⟩
theorem cell9578_ok : cell9578.linearCheck = true ∨ cell9578.check = true :=
  Or.inl (by decide +kernel)

def cell9579 : QuadraticCell :=
  ⟨48, ![5, 9, 9, 22, 23], ![66, 114, 114, 270, 282], 6544985/10^8, 284429659/10^8⟩
theorem cell9579_ok : cell9579.linearCheck = true ∨ cell9579.check = true :=
  Or.inl (by decide +kernel)

def cell9580 : QuadraticCell :=
  ⟨48, ![5, 9, 9, 22, 24], ![66, 114, 114, 270, 294], 6544985/10^8, 271496489/10^8⟩
theorem cell9580_ok : cell9580.linearCheck = true ∨ cell9580.check = true :=
  Or.inr (by decide +kernel)

def cell9581 : QuadraticCell :=
  ⟨48, ![5, 9, 9, 23, 23], ![66, 114, 114, 282, 282], 6544985/10^8, 271350769/10^8⟩
theorem cell9581_ok : cell9581.linearCheck = true ∨ cell9581.check = true :=
  Or.inr (by decide +kernel)

def cell9582 : QuadraticCell :=
  ⟨48, ![5, 9, 9, 25, 25], ![66, 114, 114, 306, 306], 6544985/10^8, 220596837/10^8⟩
theorem cell9582_ok : cell9582.linearCheck = true ∨ cell9582.check = true :=
  Or.inr (by decide +kernel)

def cell9583 : QuadraticCell :=
  ⟨48, ![5, 9, 9, 34, 34], ![66, 114, 114, 414, 414], 6544985/10^8, 209002527/10^8⟩
theorem cell9583_ok : cell9583.linearCheck = true ∨ cell9583.check = true :=
  Or.inl (by decide +kernel)

def cell9584 : QuadraticCell :=
  ⟨48, ![5, 9, 14, 34, 36], ![66, 114, 174, 414, 438], 6544985/10^8, 172090107/10^8⟩
theorem cell9584_ok : cell9584.linearCheck = true ∨ cell9584.check = true :=
  Or.inl (by decide +kernel)

def cell9585 : QuadraticCell :=
  ⟨48, ![5, 9, 14, 34, 37], ![66, 114, 174, 414, 450], 6544985/10^8, 184904714/10^8⟩
theorem cell9585_ok : cell9585.linearCheck = true ∨ cell9585.check = true :=
  Or.inl (by decide +kernel)

def cell9586 : QuadraticCell :=
  ⟨48, ![5, 9, 14, 35, 36], ![66, 114, 174, 426, 438], 6544985/10^8, 183840580/10^8⟩
theorem cell9586_ok : cell9586.linearCheck = true ∨ cell9586.check = true :=
  Or.inl (by decide +kernel)

def cell9587 : QuadraticCell :=
  ⟨48, ![5, 9, 14, 35, 37], ![66, 114, 174, 426, 450], 6544985/10^8, 196729897/10^8⟩
theorem cell9587_ok : cell9587.linearCheck = true ∨ cell9587.check = true :=
  Or.inl (by decide +kernel)

def cell9588 : QuadraticCell :=
  ⟨48, ![5, 9, 14, 36, 36], ![66, 114, 174, 438, 438], 6544985/10^8, 196345343/10^8⟩
theorem cell9588_ok : cell9588.linearCheck = true ∨ cell9588.check = true :=
  Or.inl (by decide +kernel)

def cell9589 : QuadraticCell :=
  ⟨48, ![5, 9, 14, 36, 37], ![66, 114, 174, 438, 450], 6544985/10^8, 209275095/10^8⟩
theorem cell9589_ok : cell9589.linearCheck = true ∨ cell9589.check = true :=
  Or.inl (by decide +kernel)

def cell9590 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 34, 36], ![66, 114, 186, 414, 438], 6544985/10^8, 159028830/10^8⟩
theorem cell9590_ok : cell9590.linearCheck = true ∨ cell9590.check = true :=
  Or.inl (by decide +kernel)

def cell9591 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 34, 37], ![66, 114, 186, 414, 450], 6544985/10^8, 171855672/10^8⟩
theorem cell9591_ok : cell9591.linearCheck = true ∨ cell9591.check = true :=
  Or.inl (by decide +kernel)

def cell9592 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 35, 36], ![66, 114, 186, 426, 438], 6544985/10^8, 170810316/10^8⟩
theorem cell9592_ok : cell9592.linearCheck = true ∨ cell9592.check = true :=
  Or.inl (by decide +kernel)

def cell9593 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 35, 37], ![66, 114, 186, 426, 450], 6544985/10^8, 183714213/10^8⟩
theorem cell9593_ok : cell9593.linearCheck = true ∨ cell9593.check = true :=
  Or.inl (by decide +kernel)

def cell9594 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 36, 36], ![66, 114, 186, 438, 438], 6544985/10^8, 183341600/10^8⟩
theorem cell9594_ok : cell9594.linearCheck = true ∨ cell9594.check = true :=
  Or.inl (by decide +kernel)

def cell9595 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 36, 37], ![66, 114, 186, 438, 450], 6544985/10^8, 196285936/10^8⟩
theorem cell9595_ok : cell9595.linearCheck = true ∨ cell9595.check = true :=
  Or.inl (by decide +kernel)

def cell9596 : QuadraticCell :=
  ⟨48, ![5, 9, 15, 37, 37], ![66, 114, 186, 450, 450], 6544985/10^8, 209247223/10^8⟩
theorem cell9596_ok : cell9596.linearCheck = true ∨ cell9596.check = true :=
  Or.inl (by decide +kernel)

def cell9597 : QuadraticCell :=
  ⟨48, ![5, 9, 16, 36, 36], ![66, 114, 198, 438, 438], 6544985/10^8, 170674874/10^8⟩
theorem cell9597_ok : cell9597.linearCheck = true ∨ cell9597.check = true :=
  Or.inl (by decide +kernel)

def cell9598 : QuadraticCell :=
  ⟨48, ![5, 9, 16, 36, 37], ![66, 114, 198, 438, 450], 6544985/10^8, 183651251/10^8⟩
theorem cell9598_ok : cell9598.linearCheck = true ∨ cell9598.check = true :=
  Or.inl (by decide +kernel)

def cell9599 : QuadraticCell :=
  ⟨48, ![5, 9, 16, 36, 38], ![66, 114, 198, 438, 462], 6544985/10^8, 196731368/10^8⟩
theorem cell9599_ok : cell9599.linearCheck = true ∨ cell9599.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell9216, cell9217, cell9218, cell9219, cell9220, cell9221, cell9222, cell9223, cell9224, cell9225, cell9226, cell9227]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9216_ok
  · exact cell9217_ok
  · exact cell9218_ok
  · exact cell9219_ok
  · exact cell9220_ok
  · exact cell9221_ok
  · exact cell9222_ok
  · exact cell9223_ok
  · exact cell9224_ok
  · exact cell9225_ok
  · exact cell9226_ok
  · exact cell9227_ok

def part1 : List QuadraticCell := [cell9228, cell9229, cell9230, cell9231, cell9232, cell9233, cell9234, cell9235, cell9236, cell9237, cell9238, cell9239]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9228_ok
  · exact cell9229_ok
  · exact cell9230_ok
  · exact cell9231_ok
  · exact cell9232_ok
  · exact cell9233_ok
  · exact cell9234_ok
  · exact cell9235_ok
  · exact cell9236_ok
  · exact cell9237_ok
  · exact cell9238_ok
  · exact cell9239_ok

def part2 : List QuadraticCell := [cell9240, cell9241, cell9242, cell9243, cell9244, cell9245, cell9246, cell9247, cell9248, cell9249, cell9250, cell9251]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9240_ok
  · exact cell9241_ok
  · exact cell9242_ok
  · exact cell9243_ok
  · exact cell9244_ok
  · exact cell9245_ok
  · exact cell9246_ok
  · exact cell9247_ok
  · exact cell9248_ok
  · exact cell9249_ok
  · exact cell9250_ok
  · exact cell9251_ok

def part3 : List QuadraticCell := [cell9252, cell9253, cell9254, cell9255, cell9256, cell9257, cell9258, cell9259, cell9260, cell9261, cell9262, cell9263]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9252_ok
  · exact cell9253_ok
  · exact cell9254_ok
  · exact cell9255_ok
  · exact cell9256_ok
  · exact cell9257_ok
  · exact cell9258_ok
  · exact cell9259_ok
  · exact cell9260_ok
  · exact cell9261_ok
  · exact cell9262_ok
  · exact cell9263_ok

def part4 : List QuadraticCell := [cell9264, cell9265, cell9266, cell9267, cell9268, cell9269, cell9270, cell9271, cell9272, cell9273, cell9274, cell9275]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9264_ok
  · exact cell9265_ok
  · exact cell9266_ok
  · exact cell9267_ok
  · exact cell9268_ok
  · exact cell9269_ok
  · exact cell9270_ok
  · exact cell9271_ok
  · exact cell9272_ok
  · exact cell9273_ok
  · exact cell9274_ok
  · exact cell9275_ok

def part5 : List QuadraticCell := [cell9276, cell9277, cell9278, cell9279, cell9280, cell9281, cell9282, cell9283, cell9284, cell9285, cell9286, cell9287]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9276_ok
  · exact cell9277_ok
  · exact cell9278_ok
  · exact cell9279_ok
  · exact cell9280_ok
  · exact cell9281_ok
  · exact cell9282_ok
  · exact cell9283_ok
  · exact cell9284_ok
  · exact cell9285_ok
  · exact cell9286_ok
  · exact cell9287_ok

def part6 : List QuadraticCell := [cell9288, cell9289, cell9290, cell9291, cell9292, cell9293, cell9294, cell9295, cell9296, cell9297, cell9298, cell9299]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9288_ok
  · exact cell9289_ok
  · exact cell9290_ok
  · exact cell9291_ok
  · exact cell9292_ok
  · exact cell9293_ok
  · exact cell9294_ok
  · exact cell9295_ok
  · exact cell9296_ok
  · exact cell9297_ok
  · exact cell9298_ok
  · exact cell9299_ok

def part7 : List QuadraticCell := [cell9300, cell9301, cell9302, cell9303, cell9304, cell9305, cell9306, cell9307, cell9308, cell9309, cell9310, cell9311]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9300_ok
  · exact cell9301_ok
  · exact cell9302_ok
  · exact cell9303_ok
  · exact cell9304_ok
  · exact cell9305_ok
  · exact cell9306_ok
  · exact cell9307_ok
  · exact cell9308_ok
  · exact cell9309_ok
  · exact cell9310_ok
  · exact cell9311_ok

def part8 : List QuadraticCell := [cell9312, cell9313, cell9314, cell9315, cell9316, cell9317, cell9318, cell9319, cell9320, cell9321, cell9322, cell9323]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9312_ok
  · exact cell9313_ok
  · exact cell9314_ok
  · exact cell9315_ok
  · exact cell9316_ok
  · exact cell9317_ok
  · exact cell9318_ok
  · exact cell9319_ok
  · exact cell9320_ok
  · exact cell9321_ok
  · exact cell9322_ok
  · exact cell9323_ok

def part9 : List QuadraticCell := [cell9324, cell9325, cell9326, cell9327, cell9328, cell9329, cell9330, cell9331, cell9332, cell9333, cell9334, cell9335]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9324_ok
  · exact cell9325_ok
  · exact cell9326_ok
  · exact cell9327_ok
  · exact cell9328_ok
  · exact cell9329_ok
  · exact cell9330_ok
  · exact cell9331_ok
  · exact cell9332_ok
  · exact cell9333_ok
  · exact cell9334_ok
  · exact cell9335_ok

def part10 : List QuadraticCell := [cell9336, cell9337, cell9338, cell9339, cell9340, cell9341, cell9342, cell9343, cell9344, cell9345, cell9346, cell9347]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9336_ok
  · exact cell9337_ok
  · exact cell9338_ok
  · exact cell9339_ok
  · exact cell9340_ok
  · exact cell9341_ok
  · exact cell9342_ok
  · exact cell9343_ok
  · exact cell9344_ok
  · exact cell9345_ok
  · exact cell9346_ok
  · exact cell9347_ok

def part11 : List QuadraticCell := [cell9348, cell9349, cell9350, cell9351, cell9352, cell9353, cell9354, cell9355, cell9356, cell9357, cell9358, cell9359]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9348_ok
  · exact cell9349_ok
  · exact cell9350_ok
  · exact cell9351_ok
  · exact cell9352_ok
  · exact cell9353_ok
  · exact cell9354_ok
  · exact cell9355_ok
  · exact cell9356_ok
  · exact cell9357_ok
  · exact cell9358_ok
  · exact cell9359_ok

def part12 : List QuadraticCell := [cell9360, cell9361, cell9362, cell9363, cell9364, cell9365, cell9366, cell9367, cell9368, cell9369, cell9370, cell9371]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9360_ok
  · exact cell9361_ok
  · exact cell9362_ok
  · exact cell9363_ok
  · exact cell9364_ok
  · exact cell9365_ok
  · exact cell9366_ok
  · exact cell9367_ok
  · exact cell9368_ok
  · exact cell9369_ok
  · exact cell9370_ok
  · exact cell9371_ok

def part13 : List QuadraticCell := [cell9372, cell9373, cell9374, cell9375, cell9376, cell9377, cell9378, cell9379, cell9380, cell9381, cell9382, cell9383]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9372_ok
  · exact cell9373_ok
  · exact cell9374_ok
  · exact cell9375_ok
  · exact cell9376_ok
  · exact cell9377_ok
  · exact cell9378_ok
  · exact cell9379_ok
  · exact cell9380_ok
  · exact cell9381_ok
  · exact cell9382_ok
  · exact cell9383_ok

def part14 : List QuadraticCell := [cell9384, cell9385, cell9386, cell9387, cell9388, cell9389, cell9390, cell9391, cell9392, cell9393, cell9394, cell9395]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9384_ok
  · exact cell9385_ok
  · exact cell9386_ok
  · exact cell9387_ok
  · exact cell9388_ok
  · exact cell9389_ok
  · exact cell9390_ok
  · exact cell9391_ok
  · exact cell9392_ok
  · exact cell9393_ok
  · exact cell9394_ok
  · exact cell9395_ok

def part15 : List QuadraticCell := [cell9396, cell9397, cell9398, cell9399, cell9400, cell9401, cell9402, cell9403, cell9404, cell9405, cell9406, cell9407]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9396_ok
  · exact cell9397_ok
  · exact cell9398_ok
  · exact cell9399_ok
  · exact cell9400_ok
  · exact cell9401_ok
  · exact cell9402_ok
  · exact cell9403_ok
  · exact cell9404_ok
  · exact cell9405_ok
  · exact cell9406_ok
  · exact cell9407_ok

def part16 : List QuadraticCell := [cell9408, cell9409, cell9410, cell9411, cell9412, cell9413, cell9414, cell9415, cell9416, cell9417, cell9418, cell9419]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9408_ok
  · exact cell9409_ok
  · exact cell9410_ok
  · exact cell9411_ok
  · exact cell9412_ok
  · exact cell9413_ok
  · exact cell9414_ok
  · exact cell9415_ok
  · exact cell9416_ok
  · exact cell9417_ok
  · exact cell9418_ok
  · exact cell9419_ok

def part17 : List QuadraticCell := [cell9420, cell9421, cell9422, cell9423, cell9424, cell9425, cell9426, cell9427, cell9428, cell9429, cell9430, cell9431]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9420_ok
  · exact cell9421_ok
  · exact cell9422_ok
  · exact cell9423_ok
  · exact cell9424_ok
  · exact cell9425_ok
  · exact cell9426_ok
  · exact cell9427_ok
  · exact cell9428_ok
  · exact cell9429_ok
  · exact cell9430_ok
  · exact cell9431_ok

def part18 : List QuadraticCell := [cell9432, cell9433, cell9434, cell9435, cell9436, cell9437, cell9438, cell9439, cell9440, cell9441, cell9442, cell9443]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9432_ok
  · exact cell9433_ok
  · exact cell9434_ok
  · exact cell9435_ok
  · exact cell9436_ok
  · exact cell9437_ok
  · exact cell9438_ok
  · exact cell9439_ok
  · exact cell9440_ok
  · exact cell9441_ok
  · exact cell9442_ok
  · exact cell9443_ok

def part19 : List QuadraticCell := [cell9444, cell9445, cell9446, cell9447, cell9448, cell9449, cell9450, cell9451, cell9452, cell9453, cell9454, cell9455]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9444_ok
  · exact cell9445_ok
  · exact cell9446_ok
  · exact cell9447_ok
  · exact cell9448_ok
  · exact cell9449_ok
  · exact cell9450_ok
  · exact cell9451_ok
  · exact cell9452_ok
  · exact cell9453_ok
  · exact cell9454_ok
  · exact cell9455_ok

def part20 : List QuadraticCell := [cell9456, cell9457, cell9458, cell9459, cell9460, cell9461, cell9462, cell9463, cell9464, cell9465, cell9466, cell9467]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9456_ok
  · exact cell9457_ok
  · exact cell9458_ok
  · exact cell9459_ok
  · exact cell9460_ok
  · exact cell9461_ok
  · exact cell9462_ok
  · exact cell9463_ok
  · exact cell9464_ok
  · exact cell9465_ok
  · exact cell9466_ok
  · exact cell9467_ok

def part21 : List QuadraticCell := [cell9468, cell9469, cell9470, cell9471, cell9472, cell9473, cell9474, cell9475, cell9476, cell9477, cell9478, cell9479]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9468_ok
  · exact cell9469_ok
  · exact cell9470_ok
  · exact cell9471_ok
  · exact cell9472_ok
  · exact cell9473_ok
  · exact cell9474_ok
  · exact cell9475_ok
  · exact cell9476_ok
  · exact cell9477_ok
  · exact cell9478_ok
  · exact cell9479_ok

def part22 : List QuadraticCell := [cell9480, cell9481, cell9482, cell9483, cell9484, cell9485, cell9486, cell9487, cell9488, cell9489, cell9490, cell9491]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9480_ok
  · exact cell9481_ok
  · exact cell9482_ok
  · exact cell9483_ok
  · exact cell9484_ok
  · exact cell9485_ok
  · exact cell9486_ok
  · exact cell9487_ok
  · exact cell9488_ok
  · exact cell9489_ok
  · exact cell9490_ok
  · exact cell9491_ok

def part23 : List QuadraticCell := [cell9492, cell9493, cell9494, cell9495, cell9496, cell9497, cell9498, cell9499, cell9500, cell9501, cell9502, cell9503]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9492_ok
  · exact cell9493_ok
  · exact cell9494_ok
  · exact cell9495_ok
  · exact cell9496_ok
  · exact cell9497_ok
  · exact cell9498_ok
  · exact cell9499_ok
  · exact cell9500_ok
  · exact cell9501_ok
  · exact cell9502_ok
  · exact cell9503_ok

def part24 : List QuadraticCell := [cell9504, cell9505, cell9506, cell9507, cell9508, cell9509, cell9510, cell9511, cell9512, cell9513, cell9514, cell9515]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9504_ok
  · exact cell9505_ok
  · exact cell9506_ok
  · exact cell9507_ok
  · exact cell9508_ok
  · exact cell9509_ok
  · exact cell9510_ok
  · exact cell9511_ok
  · exact cell9512_ok
  · exact cell9513_ok
  · exact cell9514_ok
  · exact cell9515_ok

def part25 : List QuadraticCell := [cell9516, cell9517, cell9518, cell9519, cell9520, cell9521, cell9522, cell9523, cell9524, cell9525, cell9526, cell9527]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9516_ok
  · exact cell9517_ok
  · exact cell9518_ok
  · exact cell9519_ok
  · exact cell9520_ok
  · exact cell9521_ok
  · exact cell9522_ok
  · exact cell9523_ok
  · exact cell9524_ok
  · exact cell9525_ok
  · exact cell9526_ok
  · exact cell9527_ok

def part26 : List QuadraticCell := [cell9528, cell9529, cell9530, cell9531, cell9532, cell9533, cell9534, cell9535, cell9536, cell9537, cell9538, cell9539]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9528_ok
  · exact cell9529_ok
  · exact cell9530_ok
  · exact cell9531_ok
  · exact cell9532_ok
  · exact cell9533_ok
  · exact cell9534_ok
  · exact cell9535_ok
  · exact cell9536_ok
  · exact cell9537_ok
  · exact cell9538_ok
  · exact cell9539_ok

def part27 : List QuadraticCell := [cell9540, cell9541, cell9542, cell9543, cell9544, cell9545, cell9546, cell9547, cell9548, cell9549, cell9550, cell9551]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9540_ok
  · exact cell9541_ok
  · exact cell9542_ok
  · exact cell9543_ok
  · exact cell9544_ok
  · exact cell9545_ok
  · exact cell9546_ok
  · exact cell9547_ok
  · exact cell9548_ok
  · exact cell9549_ok
  · exact cell9550_ok
  · exact cell9551_ok

def part28 : List QuadraticCell := [cell9552, cell9553, cell9554, cell9555, cell9556, cell9557, cell9558, cell9559, cell9560, cell9561, cell9562, cell9563]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9552_ok
  · exact cell9553_ok
  · exact cell9554_ok
  · exact cell9555_ok
  · exact cell9556_ok
  · exact cell9557_ok
  · exact cell9558_ok
  · exact cell9559_ok
  · exact cell9560_ok
  · exact cell9561_ok
  · exact cell9562_ok
  · exact cell9563_ok

def part29 : List QuadraticCell := [cell9564, cell9565, cell9566, cell9567, cell9568, cell9569, cell9570, cell9571, cell9572, cell9573, cell9574, cell9575]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9564_ok
  · exact cell9565_ok
  · exact cell9566_ok
  · exact cell9567_ok
  · exact cell9568_ok
  · exact cell9569_ok
  · exact cell9570_ok
  · exact cell9571_ok
  · exact cell9572_ok
  · exact cell9573_ok
  · exact cell9574_ok
  · exact cell9575_ok

def part30 : List QuadraticCell := [cell9576, cell9577, cell9578, cell9579, cell9580, cell9581, cell9582, cell9583, cell9584, cell9585, cell9586, cell9587]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9576_ok
  · exact cell9577_ok
  · exact cell9578_ok
  · exact cell9579_ok
  · exact cell9580_ok
  · exact cell9581_ok
  · exact cell9582_ok
  · exact cell9583_ok
  · exact cell9584_ok
  · exact cell9585_ok
  · exact cell9586_ok
  · exact cell9587_ok

def part31 : List QuadraticCell := [cell9588, cell9589, cell9590, cell9591, cell9592, cell9593, cell9594, cell9595, cell9596, cell9597, cell9598, cell9599]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell9588_ok
  · exact cell9589_ok
  · exact cell9590_ok
  · exact cell9591_ok
  · exact cell9592_ok
  · exact cell9593_ok
  · exact cell9594_ok
  · exact cell9595_ok
  · exact cell9596_ok
  · exact cell9597_ok
  · exact cell9598_ok
  · exact cell9599_ok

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
end Profiles48_9216_9600
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_9216_9600.all_physical
