module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_7296_7680

def cell7296 : QuadraticCell :=
  ⟨24, ![2, 14, 18, 20, 20], ![60, 348, 444, 492, 492], 13089970/10^8, 348714779/10^8⟩
theorem cell7296_ok : cell7296.linearCheck = true ∨ cell7296.check = true :=
  Or.inl (by decide +kernel)

def cell7297 : QuadraticCell :=
  ⟨24, ![2, 14, 19, 19, 20], ![60, 348, 468, 468, 492], 13089970/10^8, 355133213/10^8⟩
theorem cell7297_ok : cell7297.linearCheck = true ∨ cell7297.check = true :=
  Or.inl (by decide +kernel)

def cell7298 : QuadraticCell :=
  ⟨24, ![2, 14, 19, 20, 20], ![60, 348, 468, 492, 492], 13089970/10^8, 361443162/10^8⟩
theorem cell7298_ok : cell7298.linearCheck = true ∨ cell7298.check = true :=
  Or.inl (by decide +kernel)

def cell7299 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 17, 17], ![60, 372, 372, 420, 420], 13089970/10^8, 297752061/10^8⟩
theorem cell7299_ok : cell7299.linearCheck = true ∨ cell7299.check = true :=
  Or.inr (by decide +kernel)

def cell7300 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 17, 18], ![60, 372, 372, 420, 444], 13089970/10^8, 301630975/10^8⟩
theorem cell7300_ok : cell7300.linearCheck = true ∨ cell7300.check = true :=
  Or.inr (by decide +kernel)

def cell7301 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 18, 18], ![60, 372, 372, 444, 444], 13089970/10^8, 307683550/10^8⟩
theorem cell7301_ok : cell7301.linearCheck = true ∨ cell7301.check = true :=
  Or.inr (by decide +kernel)

def cell7302 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 18, 19], ![60, 372, 372, 444, 468], 13089970/10^8, 309144264/10^8⟩
theorem cell7302_ok : cell7302.linearCheck = true ∨ cell7302.check = true :=
  Or.inr (by decide +kernel)

def cell7303 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 18, 20], ![60, 372, 372, 444, 492], 13089970/10^8, 305978545/10^8⟩
theorem cell7303_ok : cell7303.linearCheck = true ∨ cell7303.check = true :=
  Or.inr (by decide +kernel)

def cell7304 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 19, 19], ![60, 372, 372, 468, 468], 13089970/10^8, 312784513/10^8⟩
theorem cell7304_ok : cell7304.linearCheck = true ∨ cell7304.check = true :=
  Or.inl (by decide +kernel)

def cell7305 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 19, 20], ![60, 372, 372, 468, 492], 13089970/10^8, 311774552/10^8⟩
theorem cell7305_ok : cell7305.linearCheck = true ∨ cell7305.check = true :=
  Or.inl (by decide +kernel)

def cell7306 : QuadraticCell :=
  ⟨24, ![2, 15, 15, 20, 20], ![60, 372, 372, 492, 492], 13089970/10^8, 312946573/10^8⟩
theorem cell7306_ok : cell7306.linearCheck = true ∨ cell7306.check = true :=
  Or.inl (by decide +kernel)

def cell7307 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 16, 18], ![60, 372, 396, 396, 444], 13089970/10^8, 307336423/10^8⟩
theorem cell7307_ok : cell7307.linearCheck = true ∨ cell7307.check = true :=
  Or.inr (by decide +kernel)

def cell7308 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 16, 19], ![60, 372, 396, 396, 468], 13089970/10^8, 306306317/10^8⟩
theorem cell7308_ok : cell7308.linearCheck = true ∨ cell7308.check = true :=
  Or.inr (by decide +kernel)

def cell7309 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 17, 18], ![60, 372, 396, 420, 444], 13089970/10^8, 319367673/10^8⟩
theorem cell7309_ok : cell7309.linearCheck = true ∨ cell7309.check = true :=
  Or.inl (by decide +kernel)

def cell7310 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 17, 19], ![60, 372, 396, 420, 468], 13089970/10^8, 320224855/10^8⟩
theorem cell7310_ok : cell7310.linearCheck = true ∨ cell7310.check = true :=
  Or.inl (by decide +kernel)

def cell7311 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 18, 18], ![60, 372, 396, 444, 444], 13089970/10^8, 326900591/10^8⟩
theorem cell7311_ok : cell7311.linearCheck = true ∨ cell7311.check = true :=
  Or.inl (by decide +kernel)

def cell7312 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 18, 19], ![60, 372, 396, 444, 468], 13089970/10^8, 329740457/10^8⟩
theorem cell7312_ok : cell7312.linearCheck = true ∨ cell7312.check = true :=
  Or.inl (by decide +kernel)

def cell7313 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 18, 20], ![60, 372, 396, 444, 492], 13089970/10^8, 327815415/10^8⟩
theorem cell7313_ok : cell7313.linearCheck = true ∨ cell7313.check = true :=
  Or.inl (by decide +kernel)

def cell7314 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 19, 19], ![60, 372, 396, 468, 468], 13089970/10^8, 334599026/10^8⟩
theorem cell7314_ok : cell7314.linearCheck = true ∨ cell7314.check = true :=
  Or.inl (by decide +kernel)

def cell7315 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 19, 20], ![60, 372, 396, 468, 492], 13089970/10^8, 334674784/10^8⟩
theorem cell7315_ok : cell7315.linearCheck = true ∨ cell7315.check = true :=
  Or.inl (by decide +kernel)

def cell7316 : QuadraticCell :=
  ⟨24, ![2, 15, 16, 20, 20], ![60, 372, 396, 492, 492], 13089970/10^8, 336780167/10^8⟩
theorem cell7316_ok : cell7316.linearCheck = true ∨ cell7316.check = true :=
  Or.inl (by decide +kernel)

def cell7317 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 17, 18], ![60, 372, 420, 420, 444], 13089970/10^8, 333014581/10^8⟩
theorem cell7317_ok : cell7317.linearCheck = true ∨ cell7317.check = true :=
  Or.inl (by decide +kernel)

def cell7318 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 17, 19], ![60, 372, 420, 420, 468], 13089970/10^8, 335599945/10^8⟩
theorem cell7318_ok : cell7318.linearCheck = true ∨ cell7318.check = true :=
  Or.inl (by decide +kernel)

def cell7319 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 18, 18], ![60, 372, 420, 444, 444], 13089970/10^8, 342174695/10^8⟩
theorem cell7319_ok : cell7319.linearCheck = true ∨ cell7319.check = true :=
  Or.inl (by decide +kernel)

def cell7320 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 18, 19], ![60, 372, 420, 444, 468], 13089970/10^8, 346595814/10^8⟩
theorem cell7320_ok : cell7320.linearCheck = true ∨ cell7320.check = true :=
  Or.inl (by decide +kernel)

def cell7321 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 18, 20], ![60, 372, 420, 444, 492], 13089970/10^8, 346159789/10^8⟩
theorem cell7321_ok : cell7321.linearCheck = true ∨ cell7321.check = true :=
  Or.inl (by decide +kernel)

def cell7322 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 19, 19], ![60, 372, 420, 468, 468], 13089970/10^8, 352897665/10^8⟩
theorem cell7322_ok : cell7322.linearCheck = true ∨ cell7322.check = true :=
  Or.inl (by decide +kernel)

def cell7323 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 19, 20], ![60, 372, 420, 468, 492], 13089970/10^8, 354332087/10^8⟩
theorem cell7323_ok : cell7323.linearCheck = true ∨ cell7323.check = true :=
  Or.inl (by decide +kernel)

def cell7324 : QuadraticCell :=
  ⟨24, ![2, 15, 17, 20, 20], ![60, 372, 420, 492, 492], 13089970/10^8, 357671163/10^8⟩
theorem cell7324_ok : cell7324.linearCheck = true ∨ cell7324.check = true :=
  Or.inl (by decide +kernel)

def cell7325 : QuadraticCell :=
  ⟨24, ![2, 15, 18, 18, 20], ![60, 372, 444, 444, 492], 13089970/10^8, 360376562/10^8⟩
theorem cell7325_ok : cell7325.linearCheck = true ∨ cell7325.check = true :=
  Or.inl (by decide +kernel)

def cell7326 : QuadraticCell :=
  ⟨24, ![2, 15, 18, 19, 20], ![60, 372, 444, 468, 492], 13089970/10^8, 370016783/10^8⟩
theorem cell7326_ok : cell7326.linearCheck = true ∨ cell7326.check = true :=
  Or.inl (by decide +kernel)

def cell7327 : QuadraticCell :=
  ⟨24, ![2, 15, 18, 20, 20], ![60, 372, 444, 492, 492], 13089970/10^8, 374793565/10^8⟩
theorem cell7327_ok : cell7327.linearCheck = true ∨ cell7327.check = true :=
  Or.inl (by decide +kernel)

def cell7328 : QuadraticCell :=
  ⟨24, ![2, 15, 19, 19, 20], ![60, 372, 468, 468, 492], 13089970/10^8, 381204065/10^8⟩
theorem cell7328_ok : cell7328.linearCheck = true ∨ cell7328.check = true :=
  Or.inl (by decide +kernel)

def cell7329 : QuadraticCell :=
  ⟨24, ![2, 15, 19, 20, 20], ![60, 372, 468, 492, 492], 13089970/10^8, 387544657/10^8⟩
theorem cell7329_ok : cell7329.linearCheck = true ∨ cell7329.check = true :=
  Or.inl (by decide +kernel)

def cell7330 : QuadraticCell :=
  ⟨24, ![2, 16, 16, 18, 18], ![60, 396, 396, 444, 444], 13089970/10^8, 347018433/10^8⟩
theorem cell7330_ok : cell7330.linearCheck = true ∨ cell7330.check = true :=
  Or.inl (by decide +kernel)

def cell7331 : QuadraticCell :=
  ⟨24, ![2, 16, 16, 18, 19], ![60, 396, 396, 444, 468], 13089970/10^8, 351070262/10^8⟩
theorem cell7331_ok : cell7331.linearCheck = true ∨ cell7331.check = true :=
  Or.inl (by decide +kernel)

def cell7332 : QuadraticCell :=
  ⟨24, ![2, 16, 16, 19, 19], ![60, 396, 396, 468, 468], 13089970/10^8, 356989959/10^8⟩
theorem cell7332_ok : cell7332.linearCheck = true ∨ cell7332.check = true :=
  Or.inl (by decide +kernel)

def cell7333 : QuadraticCell :=
  ⟨24, ![2, 16, 16, 20, 20], ![60, 396, 396, 492, 492], 13089970/10^8, 360928207/10^8⟩
theorem cell7333_ok : cell7333.linearCheck = true ∨ cell7333.check = true :=
  Or.inl (by decide +kernel)

def cell7334 : QuadraticCell :=
  ⟨24, ![2, 16, 17, 18, 18], ![60, 396, 420, 444, 444], 13089970/10^8, 363260022/10^8⟩
theorem cell7334_ok : cell7334.linearCheck = true ∨ cell7334.check = true :=
  Or.inl (by decide +kernel)

def cell7335 : QuadraticCell :=
  ⟨24, ![2, 16, 17, 18, 19], ![60, 396, 420, 444, 468], 13089970/10^8, 368736686/10^8⟩
theorem cell7335_ok : cell7335.linearCheck = true ∨ cell7335.check = true :=
  Or.inl (by decide +kernel)

def cell7336 : QuadraticCell :=
  ⟨24, ![2, 16, 17, 19, 19], ![60, 396, 420, 468, 468], 13089970/10^8, 375950276/10^8⟩
theorem cell7336_ok : cell7336.linearCheck = true ∨ cell7336.check = true :=
  Or.inl (by decide +kernel)

def cell7337 : QuadraticCell :=
  ⟨24, ![2, 16, 17, 20, 20], ![60, 396, 420, 492, 492], 13089970/10^8, 382221763/10^8⟩
theorem cell7337_ok : cell7337.linearCheck = true ∨ cell7337.check = true :=
  Or.inl (by decide +kernel)

def cell7338 : QuadraticCell :=
  ⟨24, ![2, 17, 17, 18, 18], ![60, 420, 420, 444, 444], 13089970/10^8, 380600659/10^8⟩
theorem cell7338_ok : cell7338.linearCheck = true ∨ cell7338.check = true :=
  Or.inl (by decide +kernel)

def cell7339 : QuadraticCell :=
  ⟨24, ![2, 17, 17, 18, 19], ![60, 420, 420, 444, 468], 13089970/10^8, 387357877/10^8⟩
theorem cell7339_ok : cell7339.linearCheck = true ∨ cell7339.check = true :=
  Or.inl (by decide +kernel)

def cell7340 : QuadraticCell :=
  ⟨24, ![2, 17, 17, 19, 19], ![60, 420, 420, 468, 468], 13089970/10^8, 395725101/10^8⟩
theorem cell7340_ok : cell7340.linearCheck = true ∨ cell7340.check = true :=
  Or.inl (by decide +kernel)

def cell7341 : QuadraticCell :=
  ⟨24, ![2, 17, 17, 20, 20], ![60, 420, 420, 492, 492], 13089970/10^8, 404080126/10^8⟩
theorem cell7341_ok : cell7341.linearCheck = true ∨ cell7341.check = true :=
  Or.inl (by decide +kernel)

def cell7342 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 8, 10], ![84, 84, 84, 204, 252], 13089970/10^8, 378409005/10^8⟩
theorem cell7342_ok : cell7342.linearCheck = true ∨ cell7342.check = true :=
  Or.inl (by decide +kernel)

def cell7343 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 8, 11], ![84, 84, 84, 204, 276], 13089970/10^8, 352410043/10^8⟩
theorem cell7343_ok : cell7343.linearCheck = true ∨ cell7343.check = true :=
  Or.inl (by decide +kernel)

def cell7344 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 9, 10], ![84, 84, 84, 228, 252], 13089970/10^8, 354923094/10^8⟩
theorem cell7344_ok : cell7344.linearCheck = true ∨ cell7344.check = true :=
  Or.inl (by decide +kernel)

def cell7345 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 9, 11], ![84, 84, 84, 228, 276], 13089970/10^8, 328862023/10^8⟩
theorem cell7345_ok : cell7345.linearCheck = true ∨ cell7345.check = true :=
  Or.inl (by decide +kernel)

def cell7346 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 10, 10], ![84, 84, 84, 252, 252], 13089970/10^8, 329411929/10^8⟩
theorem cell7346_ok : cell7346.linearCheck = true ∨ cell7346.check = true :=
  Or.inl (by decide +kernel)

def cell7347 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 10, 11], ![84, 84, 84, 252, 276], 13089970/10^8, 303329148/10^8⟩
theorem cell7347_ok : cell7347.linearCheck = true ∨ cell7347.check = true :=
  Or.inr (by decide +kernel)

def cell7348 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 12, 14], ![84, 84, 84, 300, 348], 13089970/10^8, 194340612/10^8⟩
theorem cell7348_ok : cell7348.linearCheck = true ∨ cell7348.check = true :=
  Or.inr (by decide +kernel)

def cell7349 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 12, 15], ![84, 84, 84, 300, 372], 13089970/10^8, 190360944/10^8⟩
theorem cell7349_ok : cell7349.linearCheck = true ∨ cell7349.check = true :=
  Or.inr (by decide +kernel)

def cell7350 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 13, 13], ![84, 84, 84, 324, 324], 13089970/10^8, 188805340/10^8⟩
theorem cell7350_ok : cell7350.linearCheck = true ∨ cell7350.check = true :=
  Or.inr (by decide +kernel)

def cell7351 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 13, 14], ![84, 84, 84, 324, 348], 13089970/10^8, 177714578/10^8⟩
theorem cell7351_ok : cell7351.linearCheck = true ∨ cell7351.check = true :=
  Or.inl (by decide +kernel)

def cell7352 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 13, 15], ![84, 84, 84, 324, 372], 13089970/10^8, 176725354/10^8⟩
theorem cell7352_ok : cell7352.linearCheck = true ∨ cell7352.check = true :=
  Or.inl (by decide +kernel)

def cell7353 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 14, 14], ![84, 84, 84, 348, 348], 13089970/10^8, 169942500/10^8⟩
theorem cell7353_ok : cell7353.linearCheck = true ∨ cell7353.check = true :=
  Or.inl (by decide +kernel)

def cell7354 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 14, 15], ![84, 84, 84, 348, 372], 13089970/10^8, 172760984/10^8⟩
theorem cell7354_ok : cell7354.linearCheck = true ∨ cell7354.check = true :=
  Or.inl (by decide +kernel)

def cell7355 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 14, 16], ![84, 84, 84, 348, 396], 13089970/10^8, 185511077/10^8⟩
theorem cell7355_ok : cell7355.linearCheck = true ∨ cell7355.check = true :=
  Or.inr (by decide +kernel)

def cell7356 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 15, 15], ![84, 84, 84, 372, 372], 13089970/10^8, 179374549/10^8⟩
theorem cell7356_ok : cell7356.linearCheck = true ∨ cell7356.check = true :=
  Or.inl (by decide +kernel)

def cell7357 : QuadraticCell :=
  ⟨24, ![3, 3, 3, 15, 16], ![84, 84, 84, 372, 396], 13089970/10^8, 195089097/10^8⟩
theorem cell7357_ok : cell7357.linearCheck = true ∨ cell7357.check = true :=
  Or.inr (by decide +kernel)

def cell7358 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 8, 10], ![84, 84, 108, 204, 252], 13089970/10^8, 383808348/10^8⟩
theorem cell7358_ok : cell7358.linearCheck = true ∨ cell7358.check = true :=
  Or.inl (by decide +kernel)

def cell7359 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 8, 11], ![84, 84, 108, 204, 276], 13089970/10^8, 357708750/10^8⟩
theorem cell7359_ok : cell7359.linearCheck = true ∨ cell7359.check = true :=
  Or.inl (by decide +kernel)

def cell7360 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 8, 12], ![84, 84, 108, 204, 300], 13089970/10^8, 332724396/10^8⟩
theorem cell7360_ok : cell7360.linearCheck = true ∨ cell7360.check = true :=
  Or.inl (by decide +kernel)

def cell7361 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 8, 13], ![84, 84, 108, 204, 324], 13089970/10^8, 311021431/10^8⟩
theorem cell7361_ok : cell7361.linearCheck = true ∨ cell7361.check = true :=
  Or.inl (by decide +kernel)

def cell7362 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 8, 20], ![84, 84, 108, 204, 492], 13089970/10^8, 361443162/10^8⟩
theorem cell7362_ok : cell7362.linearCheck = true ∨ cell7362.check = true :=
  Or.inl (by decide +kernel)

def cell7363 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 9, 10], ![84, 84, 108, 228, 252], 13089970/10^8, 361162896/10^8⟩
theorem cell7363_ok : cell7363.linearCheck = true ∨ cell7363.check = true :=
  Or.inl (by decide +kernel)

def cell7364 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 9, 11], ![84, 84, 108, 228, 276], 13089970/10^8, 335060745/10^8⟩
theorem cell7364_ok : cell7364.linearCheck = true ∨ cell7364.check = true :=
  Or.inl (by decide +kernel)

def cell7365 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 9, 12], ![84, 84, 108, 228, 300], 13089970/10^8, 309805488/10^8⟩
theorem cell7365_ok : cell7365.linearCheck = true ∨ cell7365.check = true :=
  Or.inr (by decide +kernel)

def cell7366 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 9, 20], ![84, 84, 108, 228, 492], 13089970/10^8, 335342248/10^8⟩
theorem cell7366_ok : cell7366.linearCheck = true ∨ cell7366.check = true :=
  Or.inl (by decide +kernel)

def cell7367 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 10, 10], ![84, 84, 108, 252, 252], 13089970/10^8, 336125652/10^8⟩
theorem cell7367_ok : cell7367.linearCheck = true ∨ cell7367.check = true :=
  Or.inl (by decide +kernel)

def cell7368 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 10, 11], ![84, 84, 108, 252, 276], 13089970/10^8, 310038779/10^8⟩
theorem cell7368_ok : cell7368.linearCheck = true ∨ cell7368.check = true :=
  Or.inr (by decide +kernel)

def cell7369 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 12, 14], ![84, 84, 108, 300, 348], 13089970/10^8, 194997156/10^8⟩
theorem cell7369_ok : cell7369.linearCheck = true ∨ cell7369.check = true :=
  Or.inr (by decide +kernel)

def cell7370 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 12, 15], ![84, 84, 108, 300, 372], 13089970/10^8, 187553675/10^8⟩
theorem cell7370_ok : cell7370.linearCheck = true ∨ cell7370.check = true :=
  Or.inr (by decide +kernel)

def cell7371 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 13, 13], ![84, 84, 108, 324, 324], 13089970/10^8, 190051767/10^8⟩
theorem cell7371_ok : cell7371.linearCheck = true ∨ cell7371.check = true :=
  Or.inr (by decide +kernel)

def cell7372 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 13, 14], ![84, 84, 108, 324, 348], 13089970/10^8, 175710914/10^8⟩
theorem cell7372_ok : cell7372.linearCheck = true ∨ cell7372.check = true :=
  Or.inl (by decide +kernel)

def cell7373 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 13, 15], ![84, 84, 108, 324, 372], 13089970/10^8, 170901081/10^8⟩
theorem cell7373_ok : cell7373.linearCheck = true ∨ cell7373.check = true :=
  Or.inl (by decide +kernel)

def cell7374 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 14, 16], ![84, 84, 108, 348, 396], 13089970/10^8, 172760984/10^8⟩
theorem cell7374_ok : cell7374.linearCheck = true ∨ cell7374.check = true :=
  Or.inl (by decide +kernel)

def cell7375 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 14, 17], ![84, 84, 108, 348, 420], 13089970/10^8, 190758041/10^8⟩
theorem cell7375_ok : cell7375.linearCheck = true ∨ cell7375.check = true :=
  Or.inr (by decide +kernel)

def cell7376 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 15, 16], ![84, 84, 108, 372, 396], 13089970/10^8, 179374549/10^8⟩
theorem cell7376_ok : cell7376.linearCheck = true ∨ cell7376.check = true :=
  Or.inl (by decide +kernel)

def cell7377 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 18, 19], ![84, 84, 108, 444, 468], 13089970/10^8, 316980998/10^8⟩
theorem cell7377_ok : cell7377.linearCheck = true ∨ cell7377.check = true :=
  Or.inl (by decide +kernel)

def cell7378 : QuadraticCell :=
  ⟨24, ![3, 3, 4, 19, 19], ![84, 84, 108, 468, 468], 13089970/10^8, 343022193/10^8⟩
theorem cell7378_ok : cell7378.linearCheck = true ∨ cell7378.check = true :=
  Or.inl (by decide +kernel)

def cell7379 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 8, 10], ![84, 84, 132, 204, 252], 13089970/10^8, 384172100/10^8⟩
theorem cell7379_ok : cell7379.linearCheck = true ∨ cell7379.check = true :=
  Or.inl (by decide +kernel)

def cell7380 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 8, 11], ![84, 84, 132, 204, 276], 13089970/10^8, 358099015/10^8⟩
theorem cell7380_ok : cell7380.linearCheck = true ∨ cell7380.check = true :=
  Or.inl (by decide +kernel)

def cell7381 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 8, 12], ![84, 84, 132, 204, 300], 13089970/10^8, 332614066/10^8⟩
theorem cell7381_ok : cell7381.linearCheck = true ∨ cell7381.check = true :=
  Or.inl (by decide +kernel)

def cell7382 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 8, 13], ![84, 84, 132, 204, 324], 13089970/10^8, 309805488/10^8⟩
theorem cell7382_ok : cell7382.linearCheck = true ∨ cell7382.check = true :=
  Or.inr (by decide +kernel)

def cell7383 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 8, 20], ![84, 84, 132, 204, 492], 13089970/10^8, 348714779/10^8⟩
theorem cell7383_ok : cell7383.linearCheck = true ∨ cell7383.check = true :=
  Or.inl (by decide +kernel)

def cell7384 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 9, 10], ![84, 84, 132, 228, 252], 13089970/10^8, 362490656/10^8⟩
theorem cell7384_ok : cell7384.linearCheck = true ∨ cell7384.check = true :=
  Or.inl (by decide +kernel)

def cell7385 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 9, 11], ![84, 84, 132, 228, 276], 13089970/10^8, 336491517/10^8⟩
theorem cell7385_ok : cell7385.linearCheck = true ∨ cell7385.check = true :=
  Or.inl (by decide +kernel)

def cell7386 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 9, 12], ![84, 84, 132, 228, 300], 13089970/10^8, 310785323/10^8⟩
theorem cell7386_ok : cell7386.linearCheck = true ∨ cell7386.check = true :=
  Or.inl (by decide +kernel)

def cell7387 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 9, 20], ![84, 84, 132, 228, 492], 13089970/10^8, 322640272/10^8⟩
theorem cell7387_ok : cell7387.linearCheck = true ∨ cell7387.check = true :=
  Or.inl (by decide +kernel)

def cell7388 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 10, 10], ![84, 84, 132, 252, 252], 13089970/10^8, 338074036/10^8⟩
theorem cell7388_ok : cell7388.linearCheck = true ∨ cell7388.check = true :=
  Or.inl (by decide +kernel)

def cell7389 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 10, 11], ![84, 84, 132, 252, 276], 13089970/10^8, 312150036/10^8⟩
theorem cell7389_ok : cell7389.linearCheck = true ∨ cell7389.check = true :=
  Or.inl (by decide +kernel)

def cell7390 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 12, 14], ![84, 84, 132, 300, 348], 13089970/10^8, 192319319/10^8⟩
theorem cell7390_ok : cell7390.linearCheck = true ∨ cell7390.check = true :=
  Or.inr (by decide +kernel)

def cell7391 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 12, 15], ![84, 84, 132, 300, 372], 13089970/10^8, 181545716/10^8⟩
theorem cell7391_ok : cell7391.linearCheck = true ∨ cell7391.check = true :=
  Or.inr (by decide +kernel)

def cell7392 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 13, 13], ![84, 84, 132, 324, 324], 13089970/10^8, 188055268/10^8⟩
theorem cell7392_ok : cell7392.linearCheck = true ∨ cell7392.check = true :=
  Or.inr (by decide +kernel)

def cell7393 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 13, 14], ![84, 84, 132, 324, 348], 13089970/10^8, 170750319/10^8⟩
theorem cell7393_ok : cell7393.linearCheck = true ∨ cell7393.check = true :=
  Or.inl (by decide +kernel)

def cell7394 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 13, 15], ![84, 84, 132, 324, 372], 13089970/10^8, 162197910/10^8⟩
theorem cell7394_ok : cell7394.linearCheck = true ∨ cell7394.check = true :=
  Or.inl (by decide +kernel)

def cell7395 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 14, 16], ![84, 84, 132, 348, 396], 13089970/10^8, 157057479/10^8⟩
theorem cell7395_ok : cell7395.linearCheck = true ∨ cell7395.check = true :=
  Or.inl (by decide +kernel)

def cell7396 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 14, 17], ![84, 84, 132, 348, 420], 13089970/10^8, 172760984/10^8⟩
theorem cell7396_ok : cell7396.linearCheck = true ∨ cell7396.check = true :=
  Or.inl (by decide +kernel)

def cell7397 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 15, 16], ![84, 84, 132, 372, 396], 13089970/10^8, 160672210/10^8⟩
theorem cell7397_ok : cell7397.linearCheck = true ∨ cell7397.check = true :=
  Or.inl (by decide +kernel)

def cell7398 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 15, 17], ![84, 84, 132, 372, 420], 13089970/10^8, 179374549/10^8⟩
theorem cell7398_ok : cell7398.linearCheck = true ∨ cell7398.check = true :=
  Or.inl (by decide +kernel)

def cell7399 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 16, 16], ![84, 84, 132, 396, 396], 13089970/10^8, 174308809/10^8⟩
theorem cell7399_ok : cell7399.linearCheck = true ∨ cell7399.check = true :=
  Or.inl (by decide +kernel)

def cell7400 : QuadraticCell :=
  ⟨24, ![3, 3, 5, 19, 19], ![84, 84, 132, 468, 468], 13089970/10^8, 319794181/10^8⟩
theorem cell7400_ok : cell7400.linearCheck = true ∨ cell7400.check = true :=
  Or.inl (by decide +kernel)

def cell7401 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 10], ![84, 84, 156, 156, 252], 13089970/10^8, 408494308/10^8⟩
theorem cell7401_ok : cell7401.linearCheck = true ∨ cell7401.check = true :=
  Or.inl (by decide +kernel)

def cell7402 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 11], ![84, 84, 156, 156, 276], 13089970/10^8, 382389614/10^8⟩
theorem cell7402_ok : cell7402.linearCheck = true ∨ cell7402.check = true :=
  Or.inl (by decide +kernel)

def cell7403 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 12], ![84, 84, 156, 156, 300], 13089970/10^8, 357190123/10^8⟩
theorem cell7403_ok : cell7403.linearCheck = true ∨ cell7403.check = true :=
  Or.inl (by decide +kernel)

def cell7404 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 13], ![84, 84, 156, 156, 324], 13089970/10^8, 335002364/10^8⟩
theorem cell7404_ok : cell7404.linearCheck = true ∨ cell7404.check = true :=
  Or.inl (by decide +kernel)

def cell7405 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 18], ![84, 84, 156, 156, 444], 13089970/10^8, 331698967/10^8⟩
theorem cell7405_ok : cell7405.linearCheck = true ∨ cell7405.check = true :=
  Or.inl (by decide +kernel)

def cell7406 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 19], ![84, 84, 156, 156, 468], 13089970/10^8, 353149526/10^8⟩
theorem cell7406_ok : cell7406.linearCheck = true ∨ cell7406.check = true :=
  Or.inl (by decide +kernel)

def cell7407 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 6, 20], ![84, 84, 156, 156, 492], 13089970/10^8, 377993920/10^8⟩
theorem cell7407_ok : cell7407.linearCheck = true ∨ cell7407.check = true :=
  Or.inl (by decide +kernel)

def cell7408 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 10], ![84, 84, 156, 180, 252], 13089970/10^8, 396233310/10^8⟩
theorem cell7408_ok : cell7408.linearCheck = true ∨ cell7408.check = true :=
  Or.inl (by decide +kernel)

def cell7409 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 11], ![84, 84, 156, 180, 276], 13089970/10^8, 370184462/10^8⟩
theorem cell7409_ok : cell7409.linearCheck = true ∨ cell7409.check = true :=
  Or.inl (by decide +kernel)

def cell7410 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 12], ![84, 84, 156, 180, 300], 13089970/10^8, 344604505/10^8⟩
theorem cell7410_ok : cell7410.linearCheck = true ∨ cell7410.check = true :=
  Or.inl (by decide +kernel)

def cell7411 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 13], ![84, 84, 156, 180, 324], 13089970/10^8, 321549475/10^8⟩
theorem cell7411_ok : cell7411.linearCheck = true ∨ cell7411.check = true :=
  Or.inl (by decide +kernel)

def cell7412 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 18], ![84, 84, 156, 180, 444], 13089970/10^8, 310961073/10^8⟩
theorem cell7412_ok : cell7412.linearCheck = true ∨ cell7412.check = true :=
  Or.inl (by decide +kernel)

def cell7413 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 19], ![84, 84, 156, 180, 468], 13089970/10^8, 331698967/10^8⟩
theorem cell7413_ok : cell7413.linearCheck = true ∨ cell7413.check = true :=
  Or.inl (by decide +kernel)

def cell7414 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 7, 20], ![84, 84, 156, 180, 492], 13089970/10^8, 356191655/10^8⟩
theorem cell7414_ok : cell7414.linearCheck = true ∨ cell7414.check = true :=
  Or.inl (by decide +kernel)

def cell7415 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 8, 10], ![84, 84, 156, 204, 252], 13089970/10^8, 379489659/10^8⟩
theorem cell7415_ok : cell7415.linearCheck = true ∨ cell7415.check = true :=
  Or.inl (by decide +kernel)

def cell7416 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 8, 11], ![84, 84, 156, 204, 276], 13089970/10^8, 353570170/10^8⟩
theorem cell7416_ok : cell7416.linearCheck = true ∨ cell7416.check = true :=
  Or.inl (by decide +kernel)

def cell7417 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 8, 12], ![84, 84, 156, 204, 300], 13089970/10^8, 327733242/10^8⟩
theorem cell7417_ok : cell7417.linearCheck = true ∨ cell7417.check = true :=
  Or.inl (by decide +kernel)

def cell7418 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 8, 13], ![84, 84, 156, 204, 324], 13089970/10^8, 303979669/10^8⟩
theorem cell7418_ok : cell7418.linearCheck = true ∨ cell7418.check = true :=
  Or.inr (by decide +kernel)

def cell7419 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 8, 19], ![84, 84, 156, 204, 468], 13089970/10^8, 307471758/10^8⟩
theorem cell7419_ok : cell7419.linearCheck = true ∨ cell7419.check = true :=
  Or.inr (by decide +kernel)

def cell7420 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 8, 20], ![84, 84, 156, 204, 492], 13089970/10^8, 331698967/10^8⟩
theorem cell7420_ok : cell7420.linearCheck = true ∨ cell7420.check = true :=
  Or.inl (by decide +kernel)

def cell7421 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 9, 10], ![84, 84, 156, 228, 252], 13089970/10^8, 358869667/10^8⟩
theorem cell7421_ok : cell7421.linearCheck = true ∨ cell7421.check = true :=
  Or.inl (by decide +kernel)

def cell7422 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 9, 11], ![84, 84, 156, 228, 276], 13089970/10^8, 333117495/10^8⟩
theorem cell7422_ok : cell7422.linearCheck = true ∨ cell7422.check = true :=
  Or.inl (by decide +kernel)

def cell7423 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 9, 12], ![84, 84, 156, 228, 300], 13089970/10^8, 307129030/10^8⟩
theorem cell7423_ok : cell7423.linearCheck = true ∨ cell7423.check = true :=
  Or.inr (by decide +kernel)

def cell7424 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 9, 20], ![84, 84, 156, 228, 492], 13089970/10^8, 305749433/10^8⟩
theorem cell7424_ok : cell7424.linearCheck = true ∨ cell7424.check = true :=
  Or.inr (by decide +kernel)

def cell7425 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 10, 10], ![84, 84, 156, 252, 252], 13089970/10^8, 335206652/10^8⟩
theorem cell7425_ok : cell7425.linearCheck = true ∨ cell7425.check = true :=
  Or.inl (by decide +kernel)

def cell7426 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 10, 11], ![84, 84, 156, 252, 276], 13089970/10^8, 309612423/10^8⟩
theorem cell7426_ok : cell7426.linearCheck = true ∨ cell7426.check = true :=
  Or.inr (by decide +kernel)

def cell7427 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 11, 15], ![84, 84, 156, 276, 372], 13089970/10^8, 197621669/10^8⟩
theorem cell7427_ok : cell7427.linearCheck = true ∨ cell7427.check = true :=
  Or.inr (by decide +kernel)

def cell7428 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 12, 14], ![84, 84, 156, 300, 348], 13089970/10^8, 186353010/10^8⟩
theorem cell7428_ok : cell7428.linearCheck = true ∨ cell7428.check = true :=
  Or.inr (by decide +kernel)

def cell7429 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 12, 15], ![84, 84, 156, 300, 372], 13089970/10^8, 172440737/10^8⟩
theorem cell7429_ok : cell7429.linearCheck = true ∨ cell7429.check = true :=
  Or.inl (by decide +kernel)

def cell7430 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 13, 13], ![84, 84, 156, 324, 324], 13089970/10^8, 182850293/10^8⟩
theorem cell7430_ok : cell7430.linearCheck = true ∨ cell7430.check = true :=
  Or.inr (by decide +kernel)

def cell7431 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 13, 14], ![84, 84, 156, 324, 348], 13089970/10^8, 162922171/10^8⟩
theorem cell7431_ok : cell7431.linearCheck = true ∨ cell7431.check = true :=
  Or.inl (by decide +kernel)

def cell7432 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 13, 15], ![84, 84, 156, 324, 372], 13089970/10^8, 150772547/10^8⟩
theorem cell7432_ok : cell7432.linearCheck = true ∨ cell7432.check = true :=
  Or.inl (by decide +kernel)

def cell7433 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 14, 18], ![84, 84, 156, 348, 444], 13089970/10^8, 172760984/10^8⟩
theorem cell7433_ok : cell7433.linearCheck = true ∨ cell7433.check = true :=
  Or.inl (by decide +kernel)

def cell7434 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 14, 19], ![84, 84, 156, 348, 468], 13089970/10^8, 197564263/10^8⟩
theorem cell7434_ok : cell7434.linearCheck = true ∨ cell7434.check = true :=
  Or.inr (by decide +kernel)

def cell7435 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 15, 18], ![84, 84, 156, 372, 444], 13089970/10^8, 179374549/10^8⟩
theorem cell7435_ok : cell7435.linearCheck = true ∨ cell7435.check = true :=
  Or.inl (by decide +kernel)

def cell7436 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 16, 16], ![84, 84, 156, 396, 396], 13089970/10^8, 151002601/10^8⟩
theorem cell7436_ok : cell7436.linearCheck = true ∨ cell7436.check = true :=
  Or.inl (by decide +kernel)

def cell7437 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 16, 17], ![84, 84, 156, 396, 420], 13089970/10^8, 170767255/10^8⟩
theorem cell7437_ok : cell7437.linearCheck = true ∨ cell7437.check = true :=
  Or.inl (by decide +kernel)

def cell7438 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 19, 20], ![84, 84, 156, 468, 492], 13089970/10^8, 319655803/10^8⟩
theorem cell7438_ok : cell7438.linearCheck = true ∨ cell7438.check = true :=
  Or.inl (by decide +kernel)

def cell7439 : QuadraticCell :=
  ⟨24, ![3, 3, 6, 20, 20], ![84, 84, 156, 492, 492], 13089970/10^8, 345004526/10^8⟩
theorem cell7439_ok : cell7439.linearCheck = true ∨ cell7439.check = true :=
  Or.inl (by decide +kernel)

def cell7440 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 7, 10], ![84, 84, 180, 180, 252], 13089970/10^8, 385353135/10^8⟩
theorem cell7440_ok : cell7440.linearCheck = true ∨ cell7440.check = true :=
  Or.inl (by decide +kernel)

def cell7441 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 7, 11], ![84, 84, 180, 180, 276], 13089970/10^8, 359463799/10^8⟩
theorem cell7441_ok : cell7441.linearCheck = true ∨ cell7441.check = true :=
  Or.inl (by decide +kernel)

def cell7442 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 7, 12], ![84, 84, 180, 180, 300], 13089970/10^8, 333590637/10^8⟩
theorem cell7442_ok : cell7442.linearCheck = true ∨ cell7442.check = true :=
  Or.inl (by decide +kernel)

def cell7443 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 7, 13], ![84, 84, 180, 180, 324], 13089970/10^8, 309716828/10^8⟩
theorem cell7443_ok : cell7443.linearCheck = true ∨ cell7443.check = true :=
  Or.inr (by decide +kernel)

def cell7444 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 7, 19], ![84, 84, 180, 180, 468], 13089970/10^8, 310961073/10^8⟩
theorem cell7444_ok : cell7444.linearCheck = true ∨ cell7444.check = true :=
  Or.inl (by decide +kernel)

def cell7445 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 7, 20], ![84, 84, 180, 180, 492], 13089970/10^8, 335005304/10^8⟩
theorem cell7445_ok : cell7445.linearCheck = true ∨ cell7445.check = true :=
  Or.inl (by decide +kernel)

def cell7446 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 8, 10], ![84, 84, 180, 204, 252], 13089970/10^8, 369898810/10^8⟩
theorem cell7446_ok : cell7446.linearCheck = true ∨ cell7446.check = true :=
  Or.inl (by decide +kernel)

def cell7447 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 8, 11], ![84, 84, 180, 204, 276], 13089970/10^8, 344247116/10^8⟩
theorem cell7447_ok : cell7447.linearCheck = true ∨ cell7447.check = true :=
  Or.inl (by decide +kernel)

def cell7448 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 8, 12], ![84, 84, 180, 204, 300], 13089970/10^8, 318207560/10^8⟩
theorem cell7448_ok : cell7448.linearCheck = true ∨ cell7448.check = true :=
  Or.inl (by decide +kernel)

def cell7449 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 8, 20], ![84, 84, 180, 204, 492], 13089970/10^8, 310961073/10^8⟩
theorem cell7449_ok : cell7449.linearCheck = true ∨ cell7449.check = true :=
  Or.inl (by decide +kernel)

def cell7450 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 9, 10], ![84, 84, 180, 228, 252], 13089970/10^8, 350400527/10^8⟩
theorem cell7450_ok : cell7450.linearCheck = true ∨ cell7450.check = true :=
  Or.inl (by decide +kernel)

def cell7451 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 9, 11], ![84, 84, 180, 228, 276], 13089970/10^8, 325025908/10^8⟩
theorem cell7451_ok : cell7451.linearCheck = true ∨ cell7451.check = true :=
  Or.inl (by decide +kernel)

def cell7452 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 10, 10], ![84, 84, 180, 252, 252], 13089970/10^8, 327597855/10^8⟩
theorem cell7452_ok : cell7452.linearCheck = true ∨ cell7452.check = true :=
  Or.inl (by decide +kernel)

def cell7453 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 11, 15], ![84, 84, 180, 276, 372], 13089970/10^8, 186259665/10^8⟩
theorem cell7453_ok : cell7453.linearCheck = true ∨ cell7453.check = true :=
  Or.inr (by decide +kernel)

def cell7454 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 12, 14], ![84, 84, 180, 300, 348], 13089970/10^8, 177200532/10^8⟩
theorem cell7454_ok : cell7454.linearCheck = true ∨ cell7454.check = true :=
  Or.inl (by decide +kernel)

def cell7455 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 12, 15], ![84, 84, 180, 300, 372], 13089970/10^8, 160396098/10^8⟩
theorem cell7455_ok : cell7455.linearCheck = true ∨ cell7455.check = true :=
  Or.inl (by decide +kernel)

def cell7456 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 13, 13], ![84, 84, 180, 324, 324], 13089970/10^8, 174526718/10^8⟩
theorem cell7456_ok : cell7456.linearCheck = true ∨ cell7456.check = true :=
  Or.inl (by decide +kernel)

def cell7457 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 13, 14], ![84, 84, 180, 324, 348], 13089970/10^8, 152368690/10^8⟩
theorem cell7457_ok : cell7457.linearCheck = true ∨ cell7457.check = true :=
  Or.inl (by decide +kernel)

def cell7458 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 13, 15], ![84, 84, 180, 324, 372], 13089970/10^8, 136833700/10^8⟩
theorem cell7458_ok : cell7458.linearCheck = true ∨ cell7458.check = true :=
  Or.inl (by decide +kernel)

def cell7459 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 14, 18], ![84, 84, 180, 348, 444], 13089970/10^8, 148405000/10^8⟩
theorem cell7459_ok : cell7459.linearCheck = true ∨ cell7459.check = true :=
  Or.inl (by decide +kernel)

def cell7460 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 14, 19], ![84, 84, 180, 348, 468], 13089970/10^8, 172760984/10^8⟩
theorem cell7460_ok : cell7460.linearCheck = true ∨ cell7460.check = true :=
  Or.inl (by decide +kernel)

def cell7461 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 15, 18], ![84, 84, 180, 372, 444], 13089970/10^8, 153855230/10^8⟩
theorem cell7461_ok : cell7461.linearCheck = true ∨ cell7461.check = true :=
  Or.inl (by decide +kernel)

def cell7462 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 15, 19], ![84, 84, 180, 372, 468], 13089970/10^8, 179374549/10^8⟩
theorem cell7462_ok : cell7462.linearCheck = true ∨ cell7462.check = true :=
  Or.inl (by decide +kernel)

def cell7463 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 16, 16], ![84, 84, 180, 396, 396], 13089970/10^8, 125821756/10^8⟩
theorem cell7463_ok : cell7463.linearCheck = true ∨ cell7463.check = true :=
  Or.inl (by decide +kernel)

def cell7464 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 16, 17], ![84, 84, 180, 396, 420], 13089970/10^8, 144949716/10^8⟩
theorem cell7464_ok : cell7464.linearCheck = true ∨ cell7464.check = true :=
  Or.inl (by decide +kernel)

def cell7465 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 16, 18], ![84, 84, 180, 396, 444], 13089970/10^8, 169092270/10^8⟩
theorem cell7465_ok : cell7465.linearCheck = true ∨ cell7465.check = true :=
  Or.inl (by decide +kernel)

def cell7466 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 17, 17], ![84, 84, 180, 420, 420], 13089970/10^8, 165990038/10^8⟩
theorem cell7466_ok : cell7466.linearCheck = true ∨ cell7466.check = true :=
  Or.inl (by decide +kernel)

def cell7467 : QuadraticCell :=
  ⟨24, ![3, 3, 7, 20, 20], ![84, 84, 180, 492, 492], 13089970/10^8, 318911727/10^8⟩
theorem cell7467_ok : cell7467.linearCheck = true ∨ cell7467.check = true :=
  Or.inl (by decide +kernel)

def cell7468 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 13, 13], ![84, 84, 204, 324, 324], 13089970/10^8, 163228487/10^8⟩
theorem cell7468_ok : cell7468.linearCheck = true ∨ cell7468.check = true :=
  Or.inl (by decide +kernel)

def cell7469 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 14, 18], ![84, 84, 204, 348, 444], 13089970/10^8, 122595412/10^8⟩
theorem cell7469_ok : cell7469.linearCheck = true ∨ cell7469.check = true :=
  Or.inl (by decide +kernel)

def cell7470 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 14, 19], ![84, 84, 204, 348, 468], 13089970/10^8, 146749527/10^8⟩
theorem cell7470_ok : cell7470.linearCheck = true ∨ cell7470.check = true :=
  Or.inl (by decide +kernel)

def cell7471 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 15, 18], ![84, 84, 204, 372, 444], 13089970/10^8, 127766432/10^8⟩
theorem cell7471_ok : cell7471.linearCheck = true ∨ cell7471.check = true :=
  Or.inl (by decide +kernel)

def cell7472 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 15, 19], ![84, 84, 204, 372, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell7472_ok : cell7472.linearCheck = true ∨ cell7472.check = true :=
  Or.inl (by decide +kernel)

def cell7473 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 16, 18], ![84, 84, 204, 396, 444], 13089970/10^8, 143399935/10^8⟩
theorem cell7473_ok : cell7473.linearCheck = true ∨ cell7473.check = true :=
  Or.inl (by decide +kernel)

def cell7474 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 16, 19], ![84, 84, 204, 396, 468], 13089970/10^8, 169453760/10^8⟩
theorem cell7474_ok : cell7474.linearCheck = true ∨ cell7474.check = true :=
  Or.inl (by decide +kernel)

def cell7475 : QuadraticCell :=
  ⟨24, ![3, 3, 8, 17, 18], ![84, 84, 204, 420, 444], 13089970/10^8, 165706294/10^8⟩
theorem cell7475_ok : cell7475.linearCheck = true ∨ cell7475.check = true :=
  Or.inl (by decide +kernel)

def cell7476 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 9, 16], ![84, 84, 228, 228, 396], 13089970/10^8, 189665127/10^8⟩
theorem cell7476_ok : cell7476.linearCheck = true ∨ cell7476.check = true :=
  Or.inr (by decide +kernel)

def cell7477 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 9, 17], ![84, 84, 228, 228, 420], 13089970/10^8, 188055268/10^8⟩
theorem cell7477_ok : cell7477.linearCheck = true ∨ cell7477.check = true :=
  Or.inr (by decide +kernel)

def cell7478 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 9, 18], ![84, 84, 228, 228, 444], 13089970/10^8, 196617154/10^8⟩
theorem cell7478_ok : cell7478.linearCheck = true ∨ cell7478.check = true :=
  Or.inr (by decide +kernel)

def cell7479 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 11, 20], ![84, 84, 228, 276, 492], 13089970/10^8, 185301959/10^8⟩
theorem cell7479_ok : cell7479.linearCheck = true ∨ cell7479.check = true :=
  Or.inr (by decide +kernel)

def cell7480 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 12, 13], ![84, 84, 228, 300, 324], 13089970/10^8, 175249158/10^8⟩
theorem cell7480_ok : cell7480.linearCheck = true ∨ cell7480.check = true :=
  Or.inl (by decide +kernel)

def cell7481 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 13, 13], ![84, 84, 228, 324, 324], 13089970/10^8, 149151524/10^8⟩
theorem cell7481_ok : cell7481.linearCheck = true ∨ cell7481.check = true :=
  Or.inl (by decide +kernel)

def cell7482 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 14, 18], ![84, 84, 228, 348, 444], 13089970/10^8, 96642581/10^8⟩
theorem cell7482_ok : cell7482.linearCheck = true ∨ cell7482.check = true :=
  Or.inl (by decide +kernel)

def cell7483 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 14, 19], ![84, 84, 228, 348, 468], 13089970/10^8, 121100012/10^8⟩
theorem cell7483_ok : cell7483.linearCheck = true ∨ cell7483.check = true :=
  Or.inl (by decide +kernel)

def cell7484 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 15, 18], ![84, 84, 228, 372, 444], 13089970/10^8, 103123297/10^8⟩
theorem cell7484_ok : cell7484.linearCheck = true ∨ cell7484.check = true :=
  Or.inl (by decide +kernel)

def cell7485 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 15, 19], ![84, 84, 228, 372, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell7485_ok : cell7485.linearCheck = true ∨ cell7485.check = true :=
  Or.inl (by decide +kernel)

def cell7486 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 16, 18], ![84, 84, 228, 396, 444], 13089970/10^8, 120502834/10^8⟩
theorem cell7486_ok : cell7486.linearCheck = true ∨ cell7486.check = true :=
  Or.inl (by decide +kernel)

def cell7487 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 16, 19], ![84, 84, 228, 396, 468], 13089970/10^8, 146600151/10^8⟩
theorem cell7487_ok : cell7487.linearCheck = true ∨ cell7487.check = true :=
  Or.inl (by decide +kernel)

def cell7488 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 16, 20], ![84, 84, 228, 396, 492], 13089970/10^8, 171814605/10^8⟩
theorem cell7488_ok : cell7488.linearCheck = true ∨ cell7488.check = true :=
  Or.inl (by decide +kernel)

def cell7489 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 17, 18], ![84, 84, 228, 420, 444], 13089970/10^8, 143994736/10^8⟩
theorem cell7489_ok : cell7489.linearCheck = true ∨ cell7489.check = true :=
  Or.inl (by decide +kernel)

def cell7490 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 17, 19], ![84, 84, 228, 420, 468], 13089970/10^8, 169957404/10^8⟩
theorem cell7490_ok : cell7490.linearCheck = true ∨ cell7490.check = true :=
  Or.inl (by decide +kernel)

def cell7491 : QuadraticCell :=
  ⟨24, ![3, 3, 9, 18, 18], ![84, 84, 228, 444, 444], 13089970/10^8, 169857659/10^8⟩
theorem cell7491_ok : cell7491.linearCheck = true ∨ cell7491.check = true :=
  Or.inl (by decide +kernel)

def cell7492 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 10, 20], ![84, 84, 252, 252, 492], 13089970/10^8, 184041308/10^8⟩
theorem cell7492_ok : cell7492.linearCheck = true ∨ cell7492.check = true :=
  Or.inr (by decide +kernel)

def cell7493 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 11, 20], ![84, 84, 252, 276, 492], 13089970/10^8, 159278207/10^8⟩
theorem cell7493_ok : cell7493.linearCheck = true ∨ cell7493.check = true :=
  Or.inl (by decide +kernel)

def cell7494 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 16, 18], ![84, 84, 252, 396, 444], 13089970/10^8, 104288848/10^8⟩
theorem cell7494_ok : cell7494.linearCheck = true ∨ cell7494.check = true :=
  Or.inl (by decide +kernel)

def cell7495 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 16, 19], ![84, 84, 252, 396, 468], 13089970/10^8, 129934876/10^8⟩
theorem cell7495_ok : cell7495.linearCheck = true ∨ cell7495.check = true :=
  Or.inl (by decide +kernel)

def cell7496 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 16, 20], ![84, 84, 252, 396, 492], 13089970/10^8, 154049869/10^8⟩
theorem cell7496_ok : cell7496.linearCheck = true ∨ cell7496.check = true :=
  Or.inl (by decide +kernel)

def cell7497 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 17, 18], ![84, 84, 252, 420, 444], 13089970/10^8, 129371377/10^8⟩
theorem cell7497_ok : cell7497.linearCheck = true ∨ cell7497.check = true :=
  Or.inl (by decide +kernel)

def cell7498 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 17, 19], ![84, 84, 252, 420, 468], 13089970/10^8, 154674578/10^8⟩
theorem cell7498_ok : cell7498.linearCheck = true ∨ cell7498.check = true :=
  Or.inl (by decide +kernel)

def cell7499 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 17, 20], ![84, 84, 252, 420, 492], 13089970/10^8, 178146789/10^8⟩
theorem cell7499_ok : cell7499.linearCheck = true ∨ cell7499.check = true :=
  Or.inl (by decide +kernel)

def cell7500 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 18, 18], ![84, 84, 252, 444, 444], 13089970/10^8, 155475432/10^8⟩
theorem cell7500_ok : cell7500.linearCheck = true ∨ cell7500.check = true :=
  Or.inl (by decide +kernel)

def cell7501 : QuadraticCell :=
  ⟨24, ![3, 3, 10, 18, 19], ![84, 84, 252, 444, 468], 13089970/10^8, 180766167/10^8⟩
theorem cell7501_ok : cell7501.linearCheck = true ∨ cell7501.check = true :=
  Or.inr (by decide +kernel)

def cell7502 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 11, 20], ![84, 84, 276, 276, 492], 13089970/10^8, 135021696/10^8⟩
theorem cell7502_ok : cell7502.linearCheck = true ∨ cell7502.check = true :=
  Or.inl (by decide +kernel)

def cell7503 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 16, 18], ![84, 84, 276, 396, 444], 13089970/10^8, 99386212/10^8⟩
theorem cell7503_ok : cell7503.linearCheck = true ∨ cell7503.check = true :=
  Or.inl (by decide +kernel)

def cell7504 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 16, 19], ![84, 84, 276, 396, 468], 13089970/10^8, 123300623/10^8⟩
theorem cell7504_ok : cell7504.linearCheck = true ∨ cell7504.check = true :=
  Or.inl (by decide +kernel)

def cell7505 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 16, 20], ![84, 84, 276, 396, 492], 13089970/10^8, 145215601/10^8⟩
theorem cell7505_ok : cell7505.linearCheck = true ∨ cell7505.check = true :=
  Or.inl (by decide +kernel)

def cell7506 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 17, 18], ![84, 84, 276, 420, 444], 13089970/10^8, 125452813/10^8⟩
theorem cell7506_ok : cell7506.linearCheck = true ∨ cell7506.check = true :=
  Or.inl (by decide +kernel)

def cell7507 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 17, 19], ![84, 84, 276, 420, 468], 13089970/10^8, 149144886/10^8⟩
theorem cell7507_ok : cell7507.linearCheck = true ∨ cell7507.check = true :=
  Or.inl (by decide +kernel)

def cell7508 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 17, 20], ![84, 84, 276, 420, 492], 13089970/10^8, 170565199/10^8⟩
theorem cell7508_ok : cell7508.linearCheck = true ∨ cell7508.check = true :=
  Or.inl (by decide +kernel)

def cell7509 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 18, 18], ![84, 84, 276, 444, 444], 13089970/10^8, 151067215/10^8⟩
theorem cell7509_ok : cell7509.linearCheck = true ∨ cell7509.check = true :=
  Or.inl (by decide +kernel)

def cell7510 : QuadraticCell :=
  ⟨24, ![3, 3, 11, 18, 19], ![84, 84, 276, 444, 468], 13089970/10^8, 175053183/10^8⟩
theorem cell7510_ok : cell7510.linearCheck = true ∨ cell7510.check = true :=
  Or.inl (by decide +kernel)

def cell7511 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 14, 20], ![84, 84, 300, 348, 492], 13089970/10^8, 104288848/10^8⟩
theorem cell7511_ok : cell7511.linearCheck = true ∨ cell7511.check = true :=
  Or.inl (by decide +kernel)

def cell7512 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 15, 20], ![84, 84, 300, 372, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell7512_ok : cell7512.linearCheck = true ∨ cell7512.check = true :=
  Or.inl (by decide +kernel)

def cell7513 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 16, 16], ![84, 84, 300, 396, 396], 13089970/10^8, 60463918/10^8⟩
theorem cell7513_ok : cell7513.linearCheck = true ∨ cell7513.check = true :=
  Or.inl (by decide +kernel)

def cell7514 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 16, 17], ![84, 84, 300, 396, 420], 13089970/10^8, 84793541/10^8⟩
theorem cell7514_ok : cell7514.linearCheck = true ∨ cell7514.check = true :=
  Or.inl (by decide +kernel)

def cell7515 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 16, 18], ![84, 84, 300, 396, 444], 13089970/10^8, 107672410/10^8⟩
theorem cell7515_ok : cell7515.linearCheck = true ∨ cell7515.check = true :=
  Or.inl (by decide +kernel)

def cell7516 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 16, 19], ![84, 84, 300, 396, 468], 13089970/10^8, 128709015/10^8⟩
theorem cell7516_ok : cell7516.linearCheck = true ∨ cell7516.check = true :=
  Or.inl (by decide +kernel)

def cell7517 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 16, 20], ![84, 84, 300, 396, 492], 13089970/10^8, 147543397/10^8⟩
theorem cell7517_ok : cell7517.linearCheck = true ∨ cell7517.check = true :=
  Or.inl (by decide +kernel)

def cell7518 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 17, 17], ![84, 84, 300, 420, 420], 13089970/10^8, 109940760/10^8⟩
theorem cell7518_ok : cell7518.linearCheck = true ∨ cell7518.check = true :=
  Or.inl (by decide +kernel)

def cell7519 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 17, 18], ![84, 84, 300, 420, 444], 13089970/10^8, 133442493/10^8⟩
theorem cell7519_ok : cell7519.linearCheck = true ∨ cell7519.check = true :=
  Or.inl (by decide +kernel)

def cell7520 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 17, 19], ![84, 84, 300, 420, 468], 13089970/10^8, 154789940/10^8⟩
theorem cell7520_ok : cell7520.linearCheck = true ∨ cell7520.check = true :=
  Or.inl (by decide +kernel)

def cell7521 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 17, 20], ![84, 84, 300, 420, 492], 13089970/10^8, 173570540/10^8⟩
theorem cell7521_ok : cell7521.linearCheck = true ∨ cell7521.check = true :=
  Or.inl (by decide +kernel)

def cell7522 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 18, 18], ![84, 84, 300, 444, 444], 13089970/10^8, 157764996/10^8⟩
theorem cell7522_ok : cell7522.linearCheck = true ∨ cell7522.check = true :=
  Or.inl (by decide +kernel)

def cell7523 : QuadraticCell :=
  ⟨24, ![3, 3, 12, 18, 19], ![84, 84, 300, 444, 468], 13089970/10^8, 179887036/10^8⟩
theorem cell7523_ok : cell7523.linearCheck = true ∨ cell7523.check = true :=
  Or.inr (by decide +kernel)

def cell7524 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 14, 20], ![84, 84, 324, 348, 492], 13089970/10^8, 112660344/10^8⟩
theorem cell7524_ok : cell7524.linearCheck = true ∨ cell7524.check = true :=
  Or.inl (by decide +kernel)

def cell7525 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 15, 20], ![84, 84, 324, 372, 492], 13089970/10^8, 134905882/10^8⟩
theorem cell7525_ok : cell7525.linearCheck = true ∨ cell7525.check = true :=
  Or.inl (by decide +kernel)

def cell7526 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 16, 16], ![84, 84, 324, 396, 396], 13089970/10^8, 83274956/10^8⟩
theorem cell7526_ok : cell7526.linearCheck = true ∨ cell7526.check = true :=
  Or.inl (by decide +kernel)

def cell7527 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 16, 17], ![84, 84, 324, 396, 420], 13089970/10^8, 105594796/10^8⟩
theorem cell7527_ok : cell7527.linearCheck = true ∨ cell7527.check = true :=
  Or.inl (by decide +kernel)

def cell7528 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 16, 18], ![84, 84, 324, 396, 444], 13089970/10^8, 126120680/10^8⟩
theorem cell7528_ok : cell7528.linearCheck = true ∨ cell7528.check = true :=
  Or.inl (by decide +kernel)

def cell7529 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 16, 19], ![84, 84, 324, 396, 468], 13089970/10^8, 144495982/10^8⟩
theorem cell7529_ok : cell7529.linearCheck = true ∨ cell7529.check = true :=
  Or.inl (by decide +kernel)

def cell7530 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 16, 20], ![84, 84, 324, 396, 492], 13089970/10^8, 160403773/10^8⟩
theorem cell7530_ok : cell7530.linearCheck = true ∨ cell7530.check = true :=
  Or.inl (by decide +kernel)

def cell7531 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 17, 17], ![84, 84, 324, 420, 420], 13089970/10^8, 129339749/10^8⟩
theorem cell7531_ok : cell7531.linearCheck = true ∨ cell7531.check = true :=
  Or.inl (by decide +kernel)

def cell7532 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 17, 18], ![84, 84, 324, 420, 444], 13089970/10^8, 151001525/10^8⟩
theorem cell7532_ok : cell7532.linearCheck = true ∨ cell7532.check = true :=
  Or.inl (by decide +kernel)

def cell7533 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 17, 19], ![84, 84, 324, 420, 468], 13089970/10^8, 170160181/10^8⟩
theorem cell7533_ok : cell7533.linearCheck = true ∨ cell7533.check = true :=
  Or.inl (by decide +kernel)

def cell7534 : QuadraticCell :=
  ⟨24, ![3, 3, 13, 18, 18], ![84, 84, 324, 444, 444], 13089970/10^8, 173888233/10^8⟩
theorem cell7534_ok : cell7534.linearCheck = true ∨ cell7534.check = true :=
  Or.inl (by decide +kernel)

def cell7535 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 14, 18], ![84, 84, 348, 348, 444], 13089970/10^8, 98328583/10^8⟩
theorem cell7535_ok : cell7535.linearCheck = true ∨ cell7535.check = true :=
  Or.inl (by decide +kernel)

def cell7536 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 14, 19], ![84, 84, 348, 348, 468], 13089970/10^8, 115536522/10^8⟩
theorem cell7536_ok : cell7536.linearCheck = true ∨ cell7536.check = true :=
  Or.inl (by decide +kernel)

def cell7537 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 14, 20], ![84, 84, 348, 348, 492], 13089970/10^8, 131014215/10^8⟩
theorem cell7537_ok : cell7537.linearCheck = true ∨ cell7537.check = true :=
  Or.inl (by decide +kernel)

def cell7538 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 15, 18], ![84, 84, 348, 372, 444], 13089970/10^8, 124330341/10^8⟩
theorem cell7538_ok : cell7538.linearCheck = true ∨ cell7538.check = true :=
  Or.inl (by decide +kernel)

def cell7539 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 15, 19], ![84, 84, 348, 372, 468], 13089970/10^8, 140782438/10^8⟩
theorem cell7539_ok : cell7539.linearCheck = true ∨ cell7539.check = true :=
  Or.inl (by decide +kernel)

def cell7540 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 15, 20], ![84, 84, 348, 372, 492], 13089970/10^8, 154882191/10^8⟩
theorem cell7540_ok : cell7540.linearCheck = true ∨ cell7540.check = true :=
  Or.inl (by decide +kernel)

def cell7541 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 16, 18], ![84, 84, 348, 396, 444], 13089970/10^8, 150076396/10^8⟩
theorem cell7541_ok : cell7541.linearCheck = true ∨ cell7541.check = true :=
  Or.inl (by decide +kernel)

def cell7542 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 16, 19], ![84, 84, 348, 396, 468], 13089970/10^8, 166878246/10^8⟩
theorem cell7542_ok : cell7542.linearCheck = true ∨ cell7542.check = true :=
  Or.inl (by decide +kernel)

def cell7543 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 16, 20], ![84, 84, 348, 396, 492], 13089970/10^8, 180827627/10^8⟩
theorem cell7543_ok : cell7543.linearCheck = true ∨ cell7543.check = true :=
  Or.inr (by decide +kernel)

def cell7544 : QuadraticCell :=
  ⟨24, ![3, 3, 14, 17, 18], ![84, 84, 348, 420, 444], 13089970/10^8, 174303535/10^8⟩
theorem cell7544_ok : cell7544.linearCheck = true ∨ cell7544.check = true :=
  Or.inl (by decide +kernel)

def cell7545 : QuadraticCell :=
  ⟨24, ![3, 3, 15, 15, 18], ![84, 84, 372, 372, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell7545_ok : cell7545.linearCheck = true ∨ cell7545.check = true :=
  Or.inl (by decide +kernel)

def cell7546 : QuadraticCell :=
  ⟨24, ![3, 3, 15, 15, 19], ![84, 84, 372, 372, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell7546_ok : cell7546.linearCheck = true ∨ cell7546.check = true :=
  Or.inl (by decide +kernel)

def cell7547 : QuadraticCell :=
  ⟨24, ![3, 3, 15, 15, 20], ![84, 84, 372, 372, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell7547_ok : cell7547.linearCheck = true ∨ cell7547.check = true :=
  Or.inl (by decide +kernel)

def cell7548 : QuadraticCell :=
  ⟨24, ![3, 3, 15, 16, 18], ![84, 84, 372, 396, 444], 13089970/10^8, 176045278/10^8⟩
theorem cell7548_ok : cell7548.linearCheck = true ∨ cell7548.check = true :=
  Or.inl (by decide +kernel)

def cell7549 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 8, 10], ![84, 108, 108, 204, 252], 13089970/10^8, 390880145/10^8⟩
theorem cell7549_ok : cell7549.linearCheck = true ∨ cell7549.check = true :=
  Or.inl (by decide +kernel)

def cell7550 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 8, 11], ![84, 108, 108, 204, 276], 13089970/10^8, 364802998/10^8⟩
theorem cell7550_ok : cell7550.linearCheck = true ∨ cell7550.check = true :=
  Or.inl (by decide +kernel)

def cell7551 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 8, 12], ![84, 108, 108, 204, 300], 13089970/10^8, 339337175/10^8⟩
theorem cell7551_ok : cell7551.linearCheck = true ∨ cell7551.check = true :=
  Or.inl (by decide +kernel)

def cell7552 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 8, 13], ![84, 108, 108, 204, 324], 13089970/10^8, 316567153/10^8⟩
theorem cell7552_ok : cell7552.linearCheck = true ∨ cell7552.check = true :=
  Or.inl (by decide +kernel)

def cell7553 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 8, 20], ![84, 108, 108, 204, 492], 13089970/10^8, 355133213/10^8⟩
theorem cell7553_ok : cell7553.linearCheck = true ∨ cell7553.check = true :=
  Or.inl (by decide +kernel)

def cell7554 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 9, 10], ![84, 108, 108, 228, 252], 13089970/10^8, 369147449/10^8⟩
theorem cell7554_ok : cell7554.linearCheck = true ∨ cell7554.check = true :=
  Or.inl (by decide +kernel)

def cell7555 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 9, 11], ![84, 108, 108, 228, 276], 13089970/10^8, 343138664/10^8⟩
theorem cell7555_ok : cell7555.linearCheck = true ∨ cell7555.check = true :=
  Or.inl (by decide +kernel)

def cell7556 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 9, 12], ![84, 108, 108, 228, 300], 13089970/10^8, 317452984/10^8⟩
theorem cell7556_ok : cell7556.linearCheck = true ∨ cell7556.check = true :=
  Or.inl (by decide +kernel)

def cell7557 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 9, 13], ![84, 108, 108, 228, 324], 13089970/10^8, 294147793/10^8⟩
theorem cell7557_ok : cell7557.linearCheck = true ∨ cell7557.check = true :=
  Or.inr (by decide +kernel)

def cell7558 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 9, 20], ![84, 108, 108, 228, 492], 13089970/10^8, 329067812/10^8⟩
theorem cell7558_ok : cell7558.linearCheck = true ∨ cell7558.check = true :=
  Or.inl (by decide +kernel)

def cell7559 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 10, 10], ![84, 108, 108, 252, 252], 13089970/10^8, 344690666/10^8⟩
theorem cell7559_ok : cell7559.linearCheck = true ∨ cell7559.check = true :=
  Or.inl (by decide +kernel)

def cell7560 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 10, 11], ![84, 108, 108, 252, 276], 13089970/10^8, 318751446/10^8⟩
theorem cell7560_ok : cell7560.linearCheck = true ∨ cell7560.check = true :=
  Or.inl (by decide +kernel)

def cell7561 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 10, 20], ![84, 108, 108, 252, 492], 13089970/10^8, 303552247/10^8⟩
theorem cell7561_ok : cell7561.linearCheck = true ∨ cell7561.check = true :=
  Or.inr (by decide +kernel)

def cell7562 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 11, 15], ![84, 108, 108, 276, 372], 13089970/10^8, 212428054/10^8⟩
theorem cell7562_ok : cell7562.linearCheck = true ∨ cell7562.check = true :=
  Or.inr (by decide +kernel)

def cell7563 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 12, 14], ![84, 108, 108, 300, 348], 13089970/10^8, 199104180/10^8⟩
theorem cell7563_ok : cell7563.linearCheck = true ∨ cell7563.check = true :=
  Or.inr (by decide +kernel)

def cell7564 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 12, 15], ![84, 108, 108, 300, 372], 13089970/10^8, 188357214/10^8⟩
theorem cell7564_ok : cell7564.linearCheck = true ∨ cell7564.check = true :=
  Or.inr (by decide +kernel)

def cell7565 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 13, 13], ![84, 108, 108, 324, 324], 13089970/10^8, 194820069/10^8⟩
theorem cell7565_ok : cell7565.linearCheck = true ∨ cell7565.check = true :=
  Or.inr (by decide +kernel)

def cell7566 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 13, 14], ![84, 108, 108, 324, 348], 13089970/10^8, 177564484/10^8⟩
theorem cell7566_ok : cell7566.linearCheck = true ∨ cell7566.check = true :=
  Or.inl (by decide +kernel)

def cell7567 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 13, 15], ![84, 108, 108, 324, 372], 13089970/10^8, 168954063/10^8⟩
theorem cell7567_ok : cell7567.linearCheck = true ∨ cell7567.check = true :=
  Or.inl (by decide +kernel)

def cell7568 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 14, 16], ![84, 108, 108, 348, 396], 13089970/10^8, 163221697/10^8⟩
theorem cell7568_ok : cell7568.linearCheck = true ∨ cell7568.check = true :=
  Or.inl (by decide +kernel)

def cell7569 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 14, 17], ![84, 108, 108, 348, 420], 13089970/10^8, 178513501/10^8⟩
theorem cell7569_ok : cell7569.linearCheck = true ∨ cell7569.check = true :=
  Or.inl (by decide +kernel)

def cell7570 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 15, 16], ![84, 108, 108, 372, 396], 13089970/10^8, 166293923/10^8⟩
theorem cell7570_ok : cell7570.linearCheck = true ∨ cell7570.check = true :=
  Or.inl (by decide +kernel)

def cell7571 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 15, 17], ![84, 108, 108, 372, 420], 13089970/10^8, 184552920/10^8⟩
theorem cell7571_ok : cell7571.linearCheck = true ∨ cell7571.check = true :=
  Or.inr (by decide +kernel)

def cell7572 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 16, 16], ![84, 108, 108, 396, 396], 13089970/10^8, 179374549/10^8⟩
theorem cell7572_ok : cell7572.linearCheck = true ∨ cell7572.check = true :=
  Or.inl (by decide +kernel)

def cell7573 : QuadraticCell :=
  ⟨24, ![3, 4, 4, 19, 19], ![84, 108, 108, 468, 468], 13089970/10^8, 323818458/10^8⟩
theorem cell7573_ok : cell7573.linearCheck = true ∨ cell7573.check = true :=
  Or.inl (by decide +kernel)

def cell7574 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 8, 10], ![84, 108, 132, 204, 252], 13089970/10^8, 392916235/10^8⟩
theorem cell7574_ok : cell7574.linearCheck = true ∨ cell7574.check = true :=
  Or.inl (by decide +kernel)

def cell7575 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 8, 11], ![84, 108, 132, 204, 276], 13089970/10^8, 366983797/10^8⟩
theorem cell7575_ok : cell7575.linearCheck = true ∨ cell7575.check = true :=
  Or.inl (by decide +kernel)

def cell7576 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 8, 12], ![84, 108, 132, 204, 300], 13089970/10^8, 341163944/10^8⟩
theorem cell7576_ok : cell7576.linearCheck = true ∨ cell7576.check = true :=
  Or.inl (by decide +kernel)

def cell7577 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 8, 13], ![84, 108, 132, 204, 324], 13089970/10^8, 317452984/10^8⟩
theorem cell7577_ok : cell7577.linearCheck = true ∨ cell7577.check = true :=
  Or.inl (by decide +kernel)

def cell7578 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 8, 20], ![84, 108, 132, 204, 492], 13089970/10^8, 344088596/10^8⟩
theorem cell7578_ok : cell7578.linearCheck = true ∨ cell7578.check = true :=
  Or.inl (by decide +kernel)

def cell7579 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 9, 10], ![84, 108, 132, 228, 252], 13089970/10^8, 372219293/10^8⟩
theorem cell7579_ok : cell7579.linearCheck = true ∨ cell7579.check = true :=
  Or.inl (by decide +kernel)

def cell7580 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 9, 11], ![84, 108, 132, 228, 276], 13089970/10^8, 346441202/10^8⟩
theorem cell7580_ok : cell7580.linearCheck = true ∨ cell7580.check = true :=
  Or.inl (by decide +kernel)

def cell7581 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 9, 12], ![84, 108, 132, 228, 300], 13089970/10^8, 320469965/10^8⟩
theorem cell7581_ok : cell7581.linearCheck = true ∨ cell7581.check = true :=
  Or.inl (by decide +kernel)

def cell7582 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 9, 13], ![84, 108, 132, 228, 324], 13089970/10^8, 296253341/10^8⟩
theorem cell7582_ok : cell7582.linearCheck = true ∨ cell7582.check = true :=
  Or.inr (by decide +kernel)

def cell7583 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 9, 20], ![84, 108, 132, 228, 492], 13089970/10^8, 318189365/10^8⟩
theorem cell7583_ok : cell7583.linearCheck = true ∨ cell7583.check = true :=
  Or.inl (by decide +kernel)

def cell7584 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 10, 10], ![84, 108, 132, 252, 252], 13089970/10^8, 348484979/10^8⟩
theorem cell7584_ok : cell7584.linearCheck = true ∨ cell7584.check = true :=
  Or.inl (by decide +kernel)

def cell7585 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 10, 11], ![84, 108, 132, 252, 276], 13089970/10^8, 322850755/10^8⟩
theorem cell7585_ok : cell7585.linearCheck = true ∨ cell7585.check = true :=
  Or.inl (by decide +kernel)

def cell7586 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 12, 14], ![84, 108, 132, 300, 348], 13089970/10^8, 199804478/10^8⟩
theorem cell7586_ok : cell7586.linearCheck = true ∨ cell7586.check = true :=
  Or.inr (by decide +kernel)

def cell7587 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 12, 15], ![84, 108, 132, 300, 372], 13089970/10^8, 185950077/10^8⟩
theorem cell7587_ok : cell7587.linearCheck = true ∨ cell7587.check = true :=
  Or.inr (by decide +kernel)

def cell7588 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 13, 13], ![84, 108, 132, 324, 324], 13089970/10^8, 196256194/10^8⟩
theorem cell7588_ok : cell7588.linearCheck = true ∨ cell7588.check = true :=
  Or.inr (by decide +kernel)

def cell7589 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 13, 14], ![84, 108, 132, 324, 348], 13089970/10^8, 176428505/10^8⟩
theorem cell7589_ok : cell7589.linearCheck = true ∨ cell7589.check = true :=
  Or.inl (by decide +kernel)

def cell7590 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 13, 15], ![84, 108, 132, 324, 372], 13089970/10^8, 164204089/10^8⟩
theorem cell7590_ok : cell7590.linearCheck = true ∨ cell7590.check = true :=
  Or.inl (by decide +kernel)

def cell7591 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 14, 16], ![84, 108, 132, 348, 396], 13089970/10^8, 150925616/10^8⟩
theorem cell7591_ok : cell7591.linearCheck = true ∨ cell7591.check = true :=
  Or.inl (by decide +kernel)

def cell7592 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 14, 17], ![84, 108, 132, 348, 420], 13089970/10^8, 163221697/10^8⟩
theorem cell7592_ok : cell7592.linearCheck = true ∨ cell7592.check = true :=
  Or.inl (by decide +kernel)

def cell7593 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 15, 16], ![84, 108, 132, 372, 396], 13089970/10^8, 150367962/10^8⟩
theorem cell7593_ok : cell7593.linearCheck = true ∨ cell7593.check = true :=
  Or.inl (by decide +kernel)

def cell7594 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 15, 17], ![84, 108, 132, 372, 420], 13089970/10^8, 166293923/10^8⟩
theorem cell7594_ok : cell7594.linearCheck = true ∨ cell7594.check = true :=
  Or.inl (by decide +kernel)

def cell7595 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 16, 16], ![84, 108, 132, 396, 396], 13089970/10^8, 160672210/10^8⟩
theorem cell7595_ok : cell7595.linearCheck = true ∨ cell7595.check = true :=
  Or.inl (by decide +kernel)

def cell7596 : QuadraticCell :=
  ⟨24, ![3, 4, 5, 16, 17], ![84, 108, 132, 396, 420], 13089970/10^8, 179374549/10^8⟩
theorem cell7596_ok : cell7596.linearCheck = true ∨ cell7596.check = true :=
  Or.inl (by decide +kernel)

def cell7597 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 6, 12], ![84, 108, 156, 156, 300], 13089970/10^8, 364527942/10^8⟩
theorem cell7597_ok : cell7597.linearCheck = true ∨ cell7597.check = true :=
  Or.inl (by decide +kernel)

def cell7598 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 6, 13], ![84, 108, 156, 156, 324], 13089970/10^8, 341406880/10^8⟩
theorem cell7598_ok : cell7598.linearCheck = true ∨ cell7598.check = true :=
  Or.inl (by decide +kernel)

def cell7599 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 6, 18], ![84, 108, 156, 156, 444], 13089970/10^8, 328632825/10^8⟩
theorem cell7599_ok : cell7599.linearCheck = true ∨ cell7599.check = true :=
  Or.inl (by decide +kernel)

def cell7600 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 6, 19], ![84, 108, 156, 156, 468], 13089970/10^8, 348892754/10^8⟩
theorem cell7600_ok : cell7600.linearCheck = true ∨ cell7600.check = true :=
  Or.inl (by decide +kernel)

def cell7601 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 7, 12], ![84, 108, 156, 180, 300], 13089970/10^8, 353570170/10^8⟩
theorem cell7601_ok : cell7601.linearCheck = true ∨ cell7601.check = true :=
  Or.inl (by decide +kernel)

def cell7602 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 7, 13], ![84, 108, 156, 180, 324], 13089970/10^8, 329681516/10^8⟩
theorem cell7602_ok : cell7602.linearCheck = true ∨ cell7602.check = true :=
  Or.inl (by decide +kernel)

def cell7603 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 7, 18], ![84, 108, 156, 180, 444], 13089970/10^8, 309250515/10^8⟩
theorem cell7603_ok : cell7603.linearCheck = true ∨ cell7603.check = true :=
  Or.inr (by decide +kernel)

def cell7604 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 7, 19], ![84, 108, 156, 180, 468], 13089970/10^8, 328632825/10^8⟩
theorem cell7604_ok : cell7604.linearCheck = true ∨ cell7604.check = true :=
  Or.inl (by decide +kernel)

def cell7605 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 10], ![84, 108, 156, 204, 252], 13089970/10^8, 389856038/10^8⟩
theorem cell7605_ok : cell7605.linearCheck = true ∨ cell7605.check = true :=
  Or.inl (by decide +kernel)

def cell7606 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 11], ![84, 108, 156, 204, 276], 13089970/10^8, 364190105/10^8⟩
theorem cell7606_ok : cell7606.linearCheck = true ∨ cell7606.check = true :=
  Or.inl (by decide +kernel)

def cell7607 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 12], ![84, 108, 156, 204, 300], 13089970/10^8, 338157007/10^8⟩
theorem cell7607_ok : cell7607.linearCheck = true ∨ cell7607.check = true :=
  Or.inl (by decide +kernel)

def cell7608 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 13], ![84, 108, 156, 204, 324], 13089970/10^8, 313657392/10^8⟩
theorem cell7608_ok : cell7608.linearCheck = true ∨ cell7608.check = true :=
  Or.inl (by decide +kernel)

def cell7609 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 14], ![84, 108, 156, 204, 348], 13089970/10^8, 292942149/10^8⟩
theorem cell7609_ok : cell7609.linearCheck = true ∨ cell7609.check = true :=
  Or.inr (by decide +kernel)

def cell7610 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 19], ![84, 108, 156, 204, 468], 13089970/10^8, 305279698/10^8⟩
theorem cell7610_ok : cell7610.linearCheck = true ∨ cell7610.check = true :=
  Or.inr (by decide +kernel)

def cell7611 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 8, 20], ![84, 108, 156, 204, 492], 13089970/10^8, 328632825/10^8⟩
theorem cell7611_ok : cell7611.linearCheck = true ∨ cell7611.check = true :=
  Or.inl (by decide +kernel)

def cell7612 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 9, 10], ![84, 108, 156, 228, 252], 13089970/10^8, 370291140/10^8⟩
theorem cell7612_ok : cell7612.linearCheck = true ∨ cell7612.check = true :=
  Or.inl (by decide +kernel)

def cell7613 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 9, 11], ![84, 108, 156, 228, 276], 13089970/10^8, 344880551/10^8⟩
theorem cell7613_ok : cell7613.linearCheck = true ∨ cell7613.check = true :=
  Or.inl (by decide +kernel)

def cell7614 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 9, 12], ![84, 108, 156, 228, 300], 13089970/10^8, 318782193/10^8⟩
theorem cell7614_ok : cell7614.linearCheck = true ∨ cell7614.check = true :=
  Or.inl (by decide +kernel)

def cell7615 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 9, 20], ![84, 108, 156, 228, 492], 13089970/10^8, 303002981/10^8⟩
theorem cell7615_ok : cell7615.linearCheck = true ∨ cell7615.check = true :=
  Or.inr (by decide +kernel)

def cell7616 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 10, 10], ![84, 108, 156, 252, 252], 13089970/10^8, 347406952/10^8⟩
theorem cell7616_ok : cell7616.linearCheck = true ∨ cell7616.check = true :=
  Or.inl (by decide +kernel)

def cell7617 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 10, 11], ![84, 108, 156, 252, 276], 13089970/10^8, 322234668/10^8⟩
theorem cell7617_ok : cell7617.linearCheck = true ∨ cell7617.check = true :=
  Or.inl (by decide +kernel)

def cell7618 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 11, 16], ![84, 108, 156, 276, 396], 13089970/10^8, 197621669/10^8⟩
theorem cell7618_ok : cell7618.linearCheck = true ∨ cell7618.check = true :=
  Or.inr (by decide +kernel)

def cell7619 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 11, 17], ![84, 108, 156, 276, 420], 13089970/10^8, 199003948/10^8⟩
theorem cell7619_ok : cell7619.linearCheck = true ∨ cell7619.check = true :=
  Or.inr (by decide +kernel)

def cell7620 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 12, 14], ![84, 108, 156, 300, 348], 13089970/10^8, 197086066/10^8⟩
theorem cell7620_ok : cell7620.linearCheck = true ∨ cell7620.check = true :=
  Or.inr (by decide +kernel)

def cell7621 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 12, 15], ![84, 108, 156, 300, 372], 13089970/10^8, 180373933/10^8⟩
theorem cell7621_ok : cell7621.linearCheck = true ∨ cell7621.check = true :=
  Or.inr (by decide +kernel)

def cell7622 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 13, 13], ![84, 108, 156, 324, 324], 13089970/10^8, 194335543/10^8⟩
theorem cell7622_ok : cell7622.linearCheck = true ∨ cell7622.check = true :=
  Or.inr (by decide +kernel)

def cell7623 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 13, 14], ![84, 108, 156, 324, 348], 13089970/10^8, 172323369/10^8⟩
theorem cell7623_ok : cell7623.linearCheck = true ∨ cell7623.check = true :=
  Or.inl (by decide +kernel)

def cell7624 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 13, 15], ![84, 108, 156, 324, 372], 13089970/10^8, 156740377/10^8⟩
theorem cell7624_ok : cell7624.linearCheck = true ∨ cell7624.check = true :=
  Or.inl (by decide +kernel)

def cell7625 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 14, 18], ![84, 108, 156, 348, 444], 13089970/10^8, 163221697/10^8⟩
theorem cell7625_ok : cell7625.linearCheck = true ∨ cell7625.check = true :=
  Or.inl (by decide +kernel)

def cell7626 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 14, 19], ![84, 108, 156, 348, 468], 13089970/10^8, 186715933/10^8⟩
theorem cell7626_ok : cell7626.linearCheck = true ∨ cell7626.check = true :=
  Or.inr (by decide +kernel)

def cell7627 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 15, 18], ![84, 108, 156, 372, 444], 13089970/10^8, 166293923/10^8⟩
theorem cell7627_ok : cell7627.linearCheck = true ∨ cell7627.check = true :=
  Or.inl (by decide +kernel)

def cell7628 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 15, 19], ![84, 108, 156, 372, 468], 13089970/10^8, 191197985/10^8⟩
theorem cell7628_ok : cell7628.linearCheck = true ∨ cell7628.check = true :=
  Or.inr (by decide +kernel)

def cell7629 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 16, 16], ![84, 108, 156, 396, 396], 13089970/10^8, 139334660/10^8⟩
theorem cell7629_ok : cell7629.linearCheck = true ∨ cell7629.check = true :=
  Or.inl (by decide +kernel)

def cell7630 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 16, 17], ![84, 108, 156, 396, 420], 13089970/10^8, 156388274/10^8⟩
theorem cell7630_ok : cell7630.linearCheck = true ∨ cell7630.check = true :=
  Or.inl (by decide +kernel)

def cell7631 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 16, 18], ![84, 108, 156, 396, 444], 13089970/10^8, 179374549/10^8⟩
theorem cell7631_ok : cell7631.linearCheck = true ∨ cell7631.check = true :=
  Or.inl (by decide +kernel)

def cell7632 : QuadraticCell :=
  ⟨24, ![3, 4, 6, 17, 17], ![84, 108, 156, 420, 420], 13089970/10^8, 175679834/10^8⟩
theorem cell7632_ok : cell7632.linearCheck = true ∨ cell7632.check = true :=
  Or.inl (by decide +kernel)

def cell7633 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 7, 12], ![84, 108, 180, 180, 300], 13089970/10^8, 344247116/10^8⟩
theorem cell7633_ok : cell7633.linearCheck = true ∨ cell7633.check = true :=
  Or.inl (by decide +kernel)

def cell7634 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 7, 13], ![84, 108, 180, 180, 324], 13089970/10^8, 319662499/10^8⟩
theorem cell7634_ok : cell7634.linearCheck = true ∨ cell7634.check = true :=
  Or.inl (by decide +kernel)

def cell7635 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 7, 19], ![84, 108, 180, 180, 468], 13089970/10^8, 309250515/10^8⟩
theorem cell7635_ok : cell7635.linearCheck = true ∨ cell7635.check = true :=
  Or.inr (by decide +kernel)

def cell7636 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 8, 10], ![84, 108, 180, 204, 252], 13089970/10^8, 381790809/10^8⟩
theorem cell7636_ok : cell7636.linearCheck = true ∨ cell7636.check = true :=
  Or.inl (by decide +kernel)

def cell7637 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 8, 11], ![84, 108, 180, 204, 276], 13089970/10^8, 356500220/10^8⟩
theorem cell7637_ok : cell7637.linearCheck = true ∨ cell7637.check = true :=
  Or.inl (by decide +kernel)

def cell7638 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 8, 12], ![84, 108, 180, 204, 300], 13089970/10^8, 330395063/10^8⟩
theorem cell7638_ok : cell7638.linearCheck = true ∨ cell7638.check = true :=
  Or.inl (by decide +kernel)

def cell7639 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 8, 13], ![84, 108, 180, 204, 324], 13089970/10^8, 305273150/10^8⟩
theorem cell7639_ok : cell7639.linearCheck = true ∨ cell7639.check = true :=
  Or.inr (by decide +kernel)

def cell7640 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 8, 20], ![84, 108, 180, 204, 492], 13089970/10^8, 309250515/10^8⟩
theorem cell7640_ok : cell7640.linearCheck = true ∨ cell7640.check = true :=
  Or.inr (by decide +kernel)

def cell7641 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 9, 10], ![84, 108, 180, 228, 252], 13089970/10^8, 363417643/10^8⟩
theorem cell7641_ok : cell7641.linearCheck = true ∨ cell7641.check = true :=
  Or.inl (by decide +kernel)

def cell7642 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 9, 11], ![84, 108, 180, 228, 276], 13089970/10^8, 338498054/10^8⟩
theorem cell7642_ok : cell7642.linearCheck = true ∨ cell7642.check = true :=
  Or.inl (by decide +kernel)

def cell7643 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 9, 12], ![84, 108, 180, 228, 300], 13089970/10^8, 312431091/10^8⟩
theorem cell7643_ok : cell7643.linearCheck = true ∨ cell7643.check = true :=
  Or.inl (by decide +kernel)

def cell7644 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 10, 10], ![84, 108, 180, 252, 252], 13089970/10^8, 341485298/10^8⟩
theorem cell7644_ok : cell7644.linearCheck = true ∨ cell7644.check = true :=
  Or.inl (by decide +kernel)

def cell7645 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 10, 11], ![84, 108, 180, 252, 276], 13089970/10^8, 316918417/10^8⟩
theorem cell7645_ok : cell7645.linearCheck = true ∨ cell7645.check = true :=
  Or.inl (by decide +kernel)

def cell7646 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 11, 16], ![84, 108, 180, 276, 396], 13089970/10^8, 186259665/10^8⟩
theorem cell7646_ok : cell7646.linearCheck = true ∨ cell7646.check = true :=
  Or.inr (by decide +kernel)

def cell7647 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 11, 17], ![84, 108, 180, 276, 420], 13089970/10^8, 184554995/10^8⟩
theorem cell7647_ok : cell7647.linearCheck = true ∨ cell7647.check = true :=
  Or.inr (by decide +kernel)

def cell7648 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 11, 18], ![84, 108, 180, 276, 444], 13089970/10^8, 193089578/10^8⟩
theorem cell7648_ok : cell7648.linearCheck = true ∨ cell7648.check = true :=
  Or.inr (by decide +kernel)

def cell7649 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 12, 14], ![84, 108, 180, 300, 348], 13089970/10^8, 190995457/10^8⟩
theorem cell7649_ok : cell7649.linearCheck = true ∨ cell7649.check = true :=
  Or.inr (by decide +kernel)

def cell7650 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 12, 15], ![84, 108, 180, 300, 372], 13089970/10^8, 171725419/10^8⟩
theorem cell7650_ok : cell7650.linearCheck = true ∨ cell7650.check = true :=
  Or.inl (by decide +kernel)

def cell7651 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 13, 13], ![84, 108, 180, 324, 324], 13089970/10^8, 189091016/10^8⟩
theorem cell7651_ok : cell7651.linearCheck = true ∨ cell7651.check = true :=
  Or.inr (by decide +kernel)

def cell7652 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 13, 14], ![84, 108, 180, 324, 348], 13089970/10^8, 165322989/10^8⟩
theorem cell7652_ok : cell7652.linearCheck = true ∨ cell7652.check = true :=
  Or.inl (by decide +kernel)

def cell7653 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 13, 15], ![84, 108, 180, 324, 372], 13089970/10^8, 146705179/10^8⟩
theorem cell7653_ok : cell7653.linearCheck = true ∨ cell7653.check = true :=
  Or.inl (by decide +kernel)

def cell7654 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 13, 20], ![84, 108, 180, 324, 492], 13089970/10^8, 195447172/10^8⟩
theorem cell7654_ok : cell7654.linearCheck = true ∨ cell7654.check = true :=
  Or.inr (by decide +kernel)

def cell7655 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 14, 18], ![84, 108, 180, 348, 444], 13089970/10^8, 140651243/10^8⟩
theorem cell7655_ok : cell7655.linearCheck = true ∨ cell7655.check = true :=
  Or.inl (by decide +kernel)

def cell7656 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 14, 19], ![84, 108, 180, 348, 468], 13089970/10^8, 163221697/10^8⟩
theorem cell7656_ok : cell7656.linearCheck = true ∨ cell7656.check = true :=
  Or.inl (by decide +kernel)

def cell7657 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 14, 20], ![84, 108, 180, 348, 492], 13089970/10^8, 188769011/10^8⟩
theorem cell7657_ok : cell7657.linearCheck = true ∨ cell7657.check = true :=
  Or.inr (by decide +kernel)

def cell7658 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 15, 18], ![84, 108, 180, 372, 444], 13089970/10^8, 141822547/10^8⟩
theorem cell7658_ok : cell7658.linearCheck = true ∨ cell7658.check = true :=
  Or.inl (by decide +kernel)

def cell7659 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 15, 19], ![84, 108, 180, 372, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell7659_ok : cell7659.linearCheck = true ∨ cell7659.check = true :=
  Or.inl (by decide +kernel)

def cell7660 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 15, 20], ![84, 108, 180, 372, 492], 13089970/10^8, 192350846/10^8⟩
theorem cell7660_ok : cell7660.linearCheck = true ∨ cell7660.check = true :=
  Or.inr (by decide +kernel)

def cell7661 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 16, 16], ![84, 108, 180, 396, 396], 13089970/10^8, 115789634/10^8⟩
theorem cell7661_ok : cell7661.linearCheck = true ∨ cell7661.check = true :=
  Or.inl (by decide +kernel)

def cell7662 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 16, 17], ![84, 108, 180, 396, 420], 13089970/10^8, 131415449/10^8⟩
theorem cell7662_ok : cell7662.linearCheck = true ∨ cell7662.check = true :=
  Or.inl (by decide +kernel)

def cell7663 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 16, 18], ![84, 108, 180, 396, 444], 13089970/10^8, 153855230/10^8⟩
theorem cell7663_ok : cell7663.linearCheck = true ∨ cell7663.check = true :=
  Or.inl (by decide +kernel)

def cell7664 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 16, 19], ![84, 108, 180, 396, 468], 13089970/10^8, 179374549/10^8⟩
theorem cell7664_ok : cell7664.linearCheck = true ∨ cell7664.check = true :=
  Or.inl (by decide +kernel)

def cell7665 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 17, 17], ![84, 108, 180, 420, 420], 13089970/10^8, 149985893/10^8⟩
theorem cell7665_ok : cell7665.linearCheck = true ∨ cell7665.check = true :=
  Or.inl (by decide +kernel)

def cell7666 : QuadraticCell :=
  ⟨24, ![3, 4, 7, 17, 18], ![84, 108, 180, 420, 444], 13089970/10^8, 173820898/10^8⟩
theorem cell7666_ok : cell7666.linearCheck = true ∨ cell7666.check = true :=
  Or.inl (by decide +kernel)

def cell7667 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 8, 12], ![84, 108, 204, 204, 300], 13089970/10^8, 318085972/10^8⟩
theorem cell7667_ok : cell7667.linearCheck = true ∨ cell7667.check = true :=
  Or.inl (by decide +kernel)

def cell7668 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 10, 16], ![84, 108, 204, 252, 396], 13089970/10^8, 197086066/10^8⟩
theorem cell7668_ok : cell7668.linearCheck = true ∨ cell7668.check = true :=
  Or.inr (by decide +kernel)

def cell7669 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 10, 17], ![84, 108, 204, 252, 420], 13089970/10^8, 192994916/10^8⟩
theorem cell7669_ok : cell7669.linearCheck = true ∨ cell7669.check = true :=
  Or.inr (by decide +kernel)

def cell7670 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 10, 18], ![84, 108, 204, 252, 444], 13089970/10^8, 199104180/10^8⟩
theorem cell7670_ok : cell7670.linearCheck = true ∨ cell7670.check = true :=
  Or.inr (by decide +kernel)

def cell7671 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 11, 15], ![84, 108, 204, 276, 372], 13089970/10^8, 186051868/10^8⟩
theorem cell7671_ok : cell7671.linearCheck = true ∨ cell7671.check = true :=
  Or.inr (by decide +kernel)

def cell7672 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 11, 16], ![84, 108, 204, 276, 396], 13089970/10^8, 171725419/10^8⟩
theorem cell7672_ok : cell7672.linearCheck = true ∨ cell7672.check = true :=
  Or.inl (by decide +kernel)

def cell7673 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 11, 17], ![84, 108, 204, 276, 420], 13089970/10^8, 167014190/10^8⟩
theorem cell7673_ok : cell7673.linearCheck = true ∨ cell7673.check = true :=
  Or.inl (by decide +kernel)

def cell7674 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 11, 18], ![84, 108, 204, 276, 444], 13089970/10^8, 173021429/10^8⟩
theorem cell7674_ok : cell7674.linearCheck = true ∨ cell7674.check = true :=
  Or.inl (by decide +kernel)

def cell7675 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 11, 19], ![84, 108, 204, 276, 468], 13089970/10^8, 188357214/10^8⟩
theorem cell7675_ok : cell7675.linearCheck = true ∨ cell7675.check = true :=
  Or.inr (by decide +kernel)

def cell7676 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 12, 14], ![84, 108, 204, 300, 348], 13089970/10^8, 181636863/10^8⟩
theorem cell7676_ok : cell7676.linearCheck = true ∨ cell7676.check = true :=
  Or.inr (by decide +kernel)

def cell7677 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 12, 15], ![84, 108, 204, 300, 372], 13089970/10^8, 160154747/10^8⟩
theorem cell7677_ok : cell7677.linearCheck = true ∨ cell7677.check = true :=
  Or.inl (by decide +kernel)

def cell7678 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 12, 20], ![84, 108, 204, 300, 492], 13089970/10^8, 187553675/10^8⟩
theorem cell7678_ok : cell7678.linearCheck = true ∨ cell7678.check = true :=
  Or.inr (by decide +kernel)

def cell7679 : QuadraticCell :=
  ⟨24, ![3, 4, 8, 13, 13], ![84, 108, 204, 324, 324], 13089970/10^8, 180612456/10^8⟩
theorem cell7679_ok : cell7679.linearCheck = true ∨ cell7679.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell7296, cell7297, cell7298, cell7299, cell7300, cell7301, cell7302, cell7303, cell7304, cell7305, cell7306, cell7307]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7296_ok
  · exact cell7297_ok
  · exact cell7298_ok
  · exact cell7299_ok
  · exact cell7300_ok
  · exact cell7301_ok
  · exact cell7302_ok
  · exact cell7303_ok
  · exact cell7304_ok
  · exact cell7305_ok
  · exact cell7306_ok
  · exact cell7307_ok

def part1 : List QuadraticCell := [cell7308, cell7309, cell7310, cell7311, cell7312, cell7313, cell7314, cell7315, cell7316, cell7317, cell7318, cell7319]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7308_ok
  · exact cell7309_ok
  · exact cell7310_ok
  · exact cell7311_ok
  · exact cell7312_ok
  · exact cell7313_ok
  · exact cell7314_ok
  · exact cell7315_ok
  · exact cell7316_ok
  · exact cell7317_ok
  · exact cell7318_ok
  · exact cell7319_ok

def part2 : List QuadraticCell := [cell7320, cell7321, cell7322, cell7323, cell7324, cell7325, cell7326, cell7327, cell7328, cell7329, cell7330, cell7331]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7320_ok
  · exact cell7321_ok
  · exact cell7322_ok
  · exact cell7323_ok
  · exact cell7324_ok
  · exact cell7325_ok
  · exact cell7326_ok
  · exact cell7327_ok
  · exact cell7328_ok
  · exact cell7329_ok
  · exact cell7330_ok
  · exact cell7331_ok

def part3 : List QuadraticCell := [cell7332, cell7333, cell7334, cell7335, cell7336, cell7337, cell7338, cell7339, cell7340, cell7341, cell7342, cell7343]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7332_ok
  · exact cell7333_ok
  · exact cell7334_ok
  · exact cell7335_ok
  · exact cell7336_ok
  · exact cell7337_ok
  · exact cell7338_ok
  · exact cell7339_ok
  · exact cell7340_ok
  · exact cell7341_ok
  · exact cell7342_ok
  · exact cell7343_ok

def part4 : List QuadraticCell := [cell7344, cell7345, cell7346, cell7347, cell7348, cell7349, cell7350, cell7351, cell7352, cell7353, cell7354, cell7355]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7344_ok
  · exact cell7345_ok
  · exact cell7346_ok
  · exact cell7347_ok
  · exact cell7348_ok
  · exact cell7349_ok
  · exact cell7350_ok
  · exact cell7351_ok
  · exact cell7352_ok
  · exact cell7353_ok
  · exact cell7354_ok
  · exact cell7355_ok

def part5 : List QuadraticCell := [cell7356, cell7357, cell7358, cell7359, cell7360, cell7361, cell7362, cell7363, cell7364, cell7365, cell7366, cell7367]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7356_ok
  · exact cell7357_ok
  · exact cell7358_ok
  · exact cell7359_ok
  · exact cell7360_ok
  · exact cell7361_ok
  · exact cell7362_ok
  · exact cell7363_ok
  · exact cell7364_ok
  · exact cell7365_ok
  · exact cell7366_ok
  · exact cell7367_ok

def part6 : List QuadraticCell := [cell7368, cell7369, cell7370, cell7371, cell7372, cell7373, cell7374, cell7375, cell7376, cell7377, cell7378, cell7379]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7368_ok
  · exact cell7369_ok
  · exact cell7370_ok
  · exact cell7371_ok
  · exact cell7372_ok
  · exact cell7373_ok
  · exact cell7374_ok
  · exact cell7375_ok
  · exact cell7376_ok
  · exact cell7377_ok
  · exact cell7378_ok
  · exact cell7379_ok

def part7 : List QuadraticCell := [cell7380, cell7381, cell7382, cell7383, cell7384, cell7385, cell7386, cell7387, cell7388, cell7389, cell7390, cell7391]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7380_ok
  · exact cell7381_ok
  · exact cell7382_ok
  · exact cell7383_ok
  · exact cell7384_ok
  · exact cell7385_ok
  · exact cell7386_ok
  · exact cell7387_ok
  · exact cell7388_ok
  · exact cell7389_ok
  · exact cell7390_ok
  · exact cell7391_ok

def part8 : List QuadraticCell := [cell7392, cell7393, cell7394, cell7395, cell7396, cell7397, cell7398, cell7399, cell7400, cell7401, cell7402, cell7403]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7392_ok
  · exact cell7393_ok
  · exact cell7394_ok
  · exact cell7395_ok
  · exact cell7396_ok
  · exact cell7397_ok
  · exact cell7398_ok
  · exact cell7399_ok
  · exact cell7400_ok
  · exact cell7401_ok
  · exact cell7402_ok
  · exact cell7403_ok

def part9 : List QuadraticCell := [cell7404, cell7405, cell7406, cell7407, cell7408, cell7409, cell7410, cell7411, cell7412, cell7413, cell7414, cell7415]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7404_ok
  · exact cell7405_ok
  · exact cell7406_ok
  · exact cell7407_ok
  · exact cell7408_ok
  · exact cell7409_ok
  · exact cell7410_ok
  · exact cell7411_ok
  · exact cell7412_ok
  · exact cell7413_ok
  · exact cell7414_ok
  · exact cell7415_ok

def part10 : List QuadraticCell := [cell7416, cell7417, cell7418, cell7419, cell7420, cell7421, cell7422, cell7423, cell7424, cell7425, cell7426, cell7427]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7416_ok
  · exact cell7417_ok
  · exact cell7418_ok
  · exact cell7419_ok
  · exact cell7420_ok
  · exact cell7421_ok
  · exact cell7422_ok
  · exact cell7423_ok
  · exact cell7424_ok
  · exact cell7425_ok
  · exact cell7426_ok
  · exact cell7427_ok

def part11 : List QuadraticCell := [cell7428, cell7429, cell7430, cell7431, cell7432, cell7433, cell7434, cell7435, cell7436, cell7437, cell7438, cell7439]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7428_ok
  · exact cell7429_ok
  · exact cell7430_ok
  · exact cell7431_ok
  · exact cell7432_ok
  · exact cell7433_ok
  · exact cell7434_ok
  · exact cell7435_ok
  · exact cell7436_ok
  · exact cell7437_ok
  · exact cell7438_ok
  · exact cell7439_ok

def part12 : List QuadraticCell := [cell7440, cell7441, cell7442, cell7443, cell7444, cell7445, cell7446, cell7447, cell7448, cell7449, cell7450, cell7451]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7440_ok
  · exact cell7441_ok
  · exact cell7442_ok
  · exact cell7443_ok
  · exact cell7444_ok
  · exact cell7445_ok
  · exact cell7446_ok
  · exact cell7447_ok
  · exact cell7448_ok
  · exact cell7449_ok
  · exact cell7450_ok
  · exact cell7451_ok

def part13 : List QuadraticCell := [cell7452, cell7453, cell7454, cell7455, cell7456, cell7457, cell7458, cell7459, cell7460, cell7461, cell7462, cell7463]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7452_ok
  · exact cell7453_ok
  · exact cell7454_ok
  · exact cell7455_ok
  · exact cell7456_ok
  · exact cell7457_ok
  · exact cell7458_ok
  · exact cell7459_ok
  · exact cell7460_ok
  · exact cell7461_ok
  · exact cell7462_ok
  · exact cell7463_ok

def part14 : List QuadraticCell := [cell7464, cell7465, cell7466, cell7467, cell7468, cell7469, cell7470, cell7471, cell7472, cell7473, cell7474, cell7475]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7464_ok
  · exact cell7465_ok
  · exact cell7466_ok
  · exact cell7467_ok
  · exact cell7468_ok
  · exact cell7469_ok
  · exact cell7470_ok
  · exact cell7471_ok
  · exact cell7472_ok
  · exact cell7473_ok
  · exact cell7474_ok
  · exact cell7475_ok

def part15 : List QuadraticCell := [cell7476, cell7477, cell7478, cell7479, cell7480, cell7481, cell7482, cell7483, cell7484, cell7485, cell7486, cell7487]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7476_ok
  · exact cell7477_ok
  · exact cell7478_ok
  · exact cell7479_ok
  · exact cell7480_ok
  · exact cell7481_ok
  · exact cell7482_ok
  · exact cell7483_ok
  · exact cell7484_ok
  · exact cell7485_ok
  · exact cell7486_ok
  · exact cell7487_ok

def part16 : List QuadraticCell := [cell7488, cell7489, cell7490, cell7491, cell7492, cell7493, cell7494, cell7495, cell7496, cell7497, cell7498, cell7499]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7488_ok
  · exact cell7489_ok
  · exact cell7490_ok
  · exact cell7491_ok
  · exact cell7492_ok
  · exact cell7493_ok
  · exact cell7494_ok
  · exact cell7495_ok
  · exact cell7496_ok
  · exact cell7497_ok
  · exact cell7498_ok
  · exact cell7499_ok

def part17 : List QuadraticCell := [cell7500, cell7501, cell7502, cell7503, cell7504, cell7505, cell7506, cell7507, cell7508, cell7509, cell7510, cell7511]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7500_ok
  · exact cell7501_ok
  · exact cell7502_ok
  · exact cell7503_ok
  · exact cell7504_ok
  · exact cell7505_ok
  · exact cell7506_ok
  · exact cell7507_ok
  · exact cell7508_ok
  · exact cell7509_ok
  · exact cell7510_ok
  · exact cell7511_ok

def part18 : List QuadraticCell := [cell7512, cell7513, cell7514, cell7515, cell7516, cell7517, cell7518, cell7519, cell7520, cell7521, cell7522, cell7523]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7512_ok
  · exact cell7513_ok
  · exact cell7514_ok
  · exact cell7515_ok
  · exact cell7516_ok
  · exact cell7517_ok
  · exact cell7518_ok
  · exact cell7519_ok
  · exact cell7520_ok
  · exact cell7521_ok
  · exact cell7522_ok
  · exact cell7523_ok

def part19 : List QuadraticCell := [cell7524, cell7525, cell7526, cell7527, cell7528, cell7529, cell7530, cell7531, cell7532, cell7533, cell7534, cell7535]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7524_ok
  · exact cell7525_ok
  · exact cell7526_ok
  · exact cell7527_ok
  · exact cell7528_ok
  · exact cell7529_ok
  · exact cell7530_ok
  · exact cell7531_ok
  · exact cell7532_ok
  · exact cell7533_ok
  · exact cell7534_ok
  · exact cell7535_ok

def part20 : List QuadraticCell := [cell7536, cell7537, cell7538, cell7539, cell7540, cell7541, cell7542, cell7543, cell7544, cell7545, cell7546, cell7547]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7536_ok
  · exact cell7537_ok
  · exact cell7538_ok
  · exact cell7539_ok
  · exact cell7540_ok
  · exact cell7541_ok
  · exact cell7542_ok
  · exact cell7543_ok
  · exact cell7544_ok
  · exact cell7545_ok
  · exact cell7546_ok
  · exact cell7547_ok

def part21 : List QuadraticCell := [cell7548, cell7549, cell7550, cell7551, cell7552, cell7553, cell7554, cell7555, cell7556, cell7557, cell7558, cell7559]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7548_ok
  · exact cell7549_ok
  · exact cell7550_ok
  · exact cell7551_ok
  · exact cell7552_ok
  · exact cell7553_ok
  · exact cell7554_ok
  · exact cell7555_ok
  · exact cell7556_ok
  · exact cell7557_ok
  · exact cell7558_ok
  · exact cell7559_ok

def part22 : List QuadraticCell := [cell7560, cell7561, cell7562, cell7563, cell7564, cell7565, cell7566, cell7567, cell7568, cell7569, cell7570, cell7571]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7560_ok
  · exact cell7561_ok
  · exact cell7562_ok
  · exact cell7563_ok
  · exact cell7564_ok
  · exact cell7565_ok
  · exact cell7566_ok
  · exact cell7567_ok
  · exact cell7568_ok
  · exact cell7569_ok
  · exact cell7570_ok
  · exact cell7571_ok

def part23 : List QuadraticCell := [cell7572, cell7573, cell7574, cell7575, cell7576, cell7577, cell7578, cell7579, cell7580, cell7581, cell7582, cell7583]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7572_ok
  · exact cell7573_ok
  · exact cell7574_ok
  · exact cell7575_ok
  · exact cell7576_ok
  · exact cell7577_ok
  · exact cell7578_ok
  · exact cell7579_ok
  · exact cell7580_ok
  · exact cell7581_ok
  · exact cell7582_ok
  · exact cell7583_ok

def part24 : List QuadraticCell := [cell7584, cell7585, cell7586, cell7587, cell7588, cell7589, cell7590, cell7591, cell7592, cell7593, cell7594, cell7595]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7584_ok
  · exact cell7585_ok
  · exact cell7586_ok
  · exact cell7587_ok
  · exact cell7588_ok
  · exact cell7589_ok
  · exact cell7590_ok
  · exact cell7591_ok
  · exact cell7592_ok
  · exact cell7593_ok
  · exact cell7594_ok
  · exact cell7595_ok

def part25 : List QuadraticCell := [cell7596, cell7597, cell7598, cell7599, cell7600, cell7601, cell7602, cell7603, cell7604, cell7605, cell7606, cell7607]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7596_ok
  · exact cell7597_ok
  · exact cell7598_ok
  · exact cell7599_ok
  · exact cell7600_ok
  · exact cell7601_ok
  · exact cell7602_ok
  · exact cell7603_ok
  · exact cell7604_ok
  · exact cell7605_ok
  · exact cell7606_ok
  · exact cell7607_ok

def part26 : List QuadraticCell := [cell7608, cell7609, cell7610, cell7611, cell7612, cell7613, cell7614, cell7615, cell7616, cell7617, cell7618, cell7619]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7608_ok
  · exact cell7609_ok
  · exact cell7610_ok
  · exact cell7611_ok
  · exact cell7612_ok
  · exact cell7613_ok
  · exact cell7614_ok
  · exact cell7615_ok
  · exact cell7616_ok
  · exact cell7617_ok
  · exact cell7618_ok
  · exact cell7619_ok

def part27 : List QuadraticCell := [cell7620, cell7621, cell7622, cell7623, cell7624, cell7625, cell7626, cell7627, cell7628, cell7629, cell7630, cell7631]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7620_ok
  · exact cell7621_ok
  · exact cell7622_ok
  · exact cell7623_ok
  · exact cell7624_ok
  · exact cell7625_ok
  · exact cell7626_ok
  · exact cell7627_ok
  · exact cell7628_ok
  · exact cell7629_ok
  · exact cell7630_ok
  · exact cell7631_ok

def part28 : List QuadraticCell := [cell7632, cell7633, cell7634, cell7635, cell7636, cell7637, cell7638, cell7639, cell7640, cell7641, cell7642, cell7643]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7632_ok
  · exact cell7633_ok
  · exact cell7634_ok
  · exact cell7635_ok
  · exact cell7636_ok
  · exact cell7637_ok
  · exact cell7638_ok
  · exact cell7639_ok
  · exact cell7640_ok
  · exact cell7641_ok
  · exact cell7642_ok
  · exact cell7643_ok

def part29 : List QuadraticCell := [cell7644, cell7645, cell7646, cell7647, cell7648, cell7649, cell7650, cell7651, cell7652, cell7653, cell7654, cell7655]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7644_ok
  · exact cell7645_ok
  · exact cell7646_ok
  · exact cell7647_ok
  · exact cell7648_ok
  · exact cell7649_ok
  · exact cell7650_ok
  · exact cell7651_ok
  · exact cell7652_ok
  · exact cell7653_ok
  · exact cell7654_ok
  · exact cell7655_ok

def part30 : List QuadraticCell := [cell7656, cell7657, cell7658, cell7659, cell7660, cell7661, cell7662, cell7663, cell7664, cell7665, cell7666, cell7667]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7656_ok
  · exact cell7657_ok
  · exact cell7658_ok
  · exact cell7659_ok
  · exact cell7660_ok
  · exact cell7661_ok
  · exact cell7662_ok
  · exact cell7663_ok
  · exact cell7664_ok
  · exact cell7665_ok
  · exact cell7666_ok
  · exact cell7667_ok

def part31 : List QuadraticCell := [cell7668, cell7669, cell7670, cell7671, cell7672, cell7673, cell7674, cell7675, cell7676, cell7677, cell7678, cell7679]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell7668_ok
  · exact cell7669_ok
  · exact cell7670_ok
  · exact cell7671_ok
  · exact cell7672_ok
  · exact cell7673_ok
  · exact cell7674_ok
  · exact cell7675_ok
  · exact cell7676_ok
  · exact cell7677_ok
  · exact cell7678_ok
  · exact cell7679_ok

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
end Profiles24_7296_7680
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_7296_7680.all_physical
