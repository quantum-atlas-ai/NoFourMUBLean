module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_7296_7680

def cell7296 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 42, 44], ![30, 306, 318, 510, 534], 6544985/10^8, 211269418/10^8⟩
theorem cell7296_ok : cell7296.linearCheck = true ∨ cell7296.check = true :=
  Or.inl (by decide +kernel)

def cell7297 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 43, 43], ![30, 306, 318, 522, 522], 6544985/10^8, 212976073/10^8⟩
theorem cell7297_ok : cell7297.linearCheck = true ∨ cell7297.check = true :=
  Or.inr (by decide +kernel)

def cell7298 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 43, 44], ![30, 306, 318, 522, 534], 6544985/10^8, 211591201/10^8⟩
theorem cell7298_ok : cell7298.linearCheck = true ∨ cell7298.check = true :=
  Or.inl (by decide +kernel)

def cell7299 : QuadraticCell :=
  ⟨48, ![2, 25, 26, 44, 44], ![30, 306, 318, 534, 534], 6544985/10^8, 211009646/10^8⟩
theorem cell7299_ok : cell7299.linearCheck = true ∨ cell7299.check = true :=
  Or.inl (by decide +kernel)

def cell7300 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 30, 30], ![30, 306, 330, 366, 366], 6544985/10^8, 220727503/10^8⟩
theorem cell7300_ok : cell7300.linearCheck = true ∨ cell7300.check = true :=
  Or.inr (by decide +kernel)

def cell7301 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 30, 31], ![30, 306, 330, 366, 378], 6544985/10^8, 221802765/10^8⟩
theorem cell7301_ok : cell7301.linearCheck = true ∨ cell7301.check = true :=
  Or.inr (by decide +kernel)

def cell7302 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 31, 31], ![30, 306, 330, 378, 378], 6544985/10^8, 223639237/10^8⟩
theorem cell7302_ok : cell7302.linearCheck = true ∨ cell7302.check = true :=
  Or.inr (by decide +kernel)

def cell7303 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 42, 44], ![30, 306, 330, 510, 534], 6544985/10^8, 222732743/10^8⟩
theorem cell7303_ok : cell7303.linearCheck = true ∨ cell7303.check = true :=
  Or.inr (by decide +kernel)

def cell7304 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 43, 43], ![30, 306, 330, 522, 522], 6544985/10^8, 224435145/10^8⟩
theorem cell7304_ok : cell7304.linearCheck = true ∨ cell7304.check = true :=
  Or.inr (by decide +kernel)

def cell7305 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 43, 44], ![30, 306, 330, 522, 534], 6544985/10^8, 222654085/10^8⟩
theorem cell7305_ok : cell7305.linearCheck = true ∨ cell7305.check = true :=
  Or.inr (by decide +kernel)

def cell7306 : QuadraticCell :=
  ⟨48, ![2, 25, 27, 44, 44], ![30, 306, 330, 534, 534], 6544985/10^8, 221632025/10^8⟩
theorem cell7306_ok : cell7306.linearCheck = true ∨ cell7306.check = true :=
  Or.inr (by decide +kernel)

def cell7307 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 33, 38], ![30, 306, 390, 402, 462], 6544985/10^8, 271539437/10^8⟩
theorem cell7307_ok : cell7307.linearCheck = true ∨ cell7307.check = true :=
  Or.inr (by decide +kernel)

def cell7308 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 34, 36], ![30, 306, 390, 414, 438], 6544985/10^8, 277728154/10^8⟩
theorem cell7308_ok : cell7308.linearCheck = true ∨ cell7308.check = true :=
  Or.inl (by decide +kernel)

def cell7309 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 34, 37], ![30, 306, 390, 414, 450], 6544985/10^8, 278186336/10^8⟩
theorem cell7309_ok : cell7309.linearCheck = true ∨ cell7309.check = true :=
  Or.inl (by decide +kernel)

def cell7310 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 34, 38], ![30, 306, 390, 414, 462], 6544985/10^8, 277547486/10^8⟩
theorem cell7310_ok : cell7310.linearCheck = true ∨ cell7310.check = true :=
  Or.inr (by decide +kernel)

def cell7311 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 34, 39], ![30, 306, 390, 414, 474], 6544985/10^8, 275814992/10^8⟩
theorem cell7311_ok : cell7311.linearCheck = true ∨ cell7311.check = true :=
  Or.inr (by decide +kernel)

def cell7312 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 35, 36], ![30, 306, 390, 426, 438], 6544985/10^8, 281540707/10^8⟩
theorem cell7312_ok : cell7312.linearCheck = true ∨ cell7312.check = true :=
  Or.inl (by decide +kernel)

def cell7313 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 35, 37], ![30, 306, 390, 426, 450], 6544985/10^8, 282578175/10^8⟩
theorem cell7313_ok : cell7313.linearCheck = true ∨ cell7313.check = true :=
  Or.inl (by decide +kernel)

def cell7314 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 35, 38], ![30, 306, 390, 426, 462], 6544985/10^8, 282509382/10^8⟩
theorem cell7314_ok : cell7314.linearCheck = true ∨ cell7314.check = true :=
  Or.inl (by decide +kernel)

def cell7315 : QuadraticCell :=
  ⟨48, ![2, 25, 32, 35, 39], ![30, 306, 390, 426, 474], 6544985/10^8, 281334698/10^8⟩
theorem cell7315_ok : cell7315.linearCheck = true ∨ cell7315.check = true :=
  Or.inl (by decide +kernel)

def cell7316 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 33, 38], ![30, 306, 402, 402, 462], 6544985/10^8, 278995274/10^8⟩
theorem cell7316_ok : cell7316.linearCheck = true ∨ cell7316.check = true :=
  Or.inl (by decide +kernel)

def cell7317 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 33, 39], ![30, 306, 402, 402, 474], 6544985/10^8, 277218599/10^8⟩
theorem cell7317_ok : cell7317.linearCheck = true ∨ cell7317.check = true :=
  Or.inr (by decide +kernel)

def cell7318 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 34, 36], ![30, 306, 402, 414, 438], 6544985/10^8, 284620895/10^8⟩
theorem cell7318_ok : cell7318.linearCheck = true ∨ cell7318.check = true :=
  Or.inl (by decide +kernel)

def cell7319 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 34, 37], ![30, 306, 402, 414, 450], 6544985/10^8, 285587329/10^8⟩
theorem cell7319_ok : cell7319.linearCheck = true ∨ cell7319.check = true :=
  Or.inl (by decide +kernel)

def cell7320 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 34, 38], ![30, 306, 402, 414, 462], 6544985/10^8, 285441030/10^8⟩
theorem cell7320_ok : cell7320.linearCheck = true ∨ cell7320.check = true :=
  Or.inl (by decide +kernel)

def cell7321 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 34, 39], ![30, 306, 402, 414, 474], 6544985/10^8, 284182794/10^8⟩
theorem cell7321_ok : cell7321.linearCheck = true ∨ cell7321.check = true :=
  Or.inl (by decide +kernel)

def cell7322 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 35, 36], ![30, 306, 402, 426, 438], 6544985/10^8, 288914937/10^8⟩
theorem cell7322_ok : cell7322.linearCheck = true ∨ cell7322.check = true :=
  Or.inl (by decide +kernel)

def cell7323 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 35, 37], ![30, 306, 402, 426, 450], 6544985/10^8, 290436662/10^8⟩
theorem cell7323_ok : cell7323.linearCheck = true ∨ cell7323.check = true :=
  Or.inl (by decide +kernel)

def cell7324 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 35, 38], ![30, 306, 402, 426, 462], 6544985/10^8, 290836846/10^8⟩
theorem cell7324_ok : cell7324.linearCheck = true ∨ cell7324.check = true :=
  Or.inl (by decide +kernel)

def cell7325 : QuadraticCell :=
  ⟨48, ![2, 25, 33, 35, 39], ![30, 306, 402, 426, 474], 6544985/10^8, 290113268/10^8⟩
theorem cell7325_ok : cell7325.linearCheck = true ∨ cell7325.check = true :=
  Or.inl (by decide +kernel)

def cell7326 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 34, 38], ![30, 306, 414, 414, 462], 6544985/10^8, 292330303/10^8⟩
theorem cell7326_ok : cell7326.linearCheck = true ∨ cell7326.check = true :=
  Or.inl (by decide +kernel)

def cell7327 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 34, 39], ![30, 306, 414, 414, 474], 6544985/10^8, 291567787/10^8⟩
theorem cell7327_ok : cell7327.linearCheck = true ∨ cell7327.check = true :=
  Or.inl (by decide +kernel)

def cell7328 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 34, 40], ![30, 306, 414, 414, 486], 6544985/10^8, 289682778/10^8⟩
theorem cell7328_ok : cell7328.linearCheck = true ∨ cell7328.check = true :=
  Or.inl (by decide +kernel)

def cell7329 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 34, 41], ![30, 306, 414, 414, 498], 6544985/10^8, 286685832/10^8⟩
theorem cell7329_ok : cell7329.linearCheck = true ∨ cell7329.check = true :=
  Or.inl (by decide +kernel)

def cell7330 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 35, 38], ![30, 306, 414, 426, 462], 6544985/10^8, 298170711/10^8⟩
theorem cell7330_ok : cell7330.linearCheck = true ∨ cell7330.check = true :=
  Or.inl (by decide +kernel)

def cell7331 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 35, 39], ![30, 306, 414, 426, 474], 6544985/10^8, 297920963/10^8⟩
theorem cell7331_ok : cell7331.linearCheck = true ∨ cell7331.check = true :=
  Or.inl (by decide +kernel)

def cell7332 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 35, 40], ![30, 306, 414, 426, 486], 6544985/10^8, 296534531/10^8⟩
theorem cell7332_ok : cell7332.linearCheck = true ∨ cell7332.check = true :=
  Or.inl (by decide +kernel)

def cell7333 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 35, 41], ![30, 306, 414, 426, 498], 6544985/10^8, 294019316/10^8⟩
theorem cell7333_ok : cell7333.linearCheck = true ∨ cell7333.check = true :=
  Or.inl (by decide +kernel)

def cell7334 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 36, 38], ![30, 306, 414, 438, 462], 6544985/10^8, 302925526/10^8⟩
theorem cell7334_ok : cell7334.linearCheck = true ∨ cell7334.check = true :=
  Or.inl (by decide +kernel)

def cell7335 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 36, 39], ![30, 306, 414, 438, 474], 6544985/10^8, 303201514/10^8⟩
theorem cell7335_ok : cell7335.linearCheck = true ∨ cell7335.check = true :=
  Or.inl (by decide +kernel)

def cell7336 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 36, 40], ![30, 306, 414, 438, 486], 6544985/10^8, 302329860/10^8⟩
theorem cell7336_ok : cell7336.linearCheck = true ∨ cell7336.check = true :=
  Or.inl (by decide +kernel)

def cell7337 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 36, 41], ![30, 306, 414, 438, 498], 6544985/10^8, 300315608/10^8⟩
theorem cell7337_ok : cell7337.linearCheck = true ∨ cell7337.check = true :=
  Or.inl (by decide +kernel)

def cell7338 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 37, 38], ![30, 306, 414, 450, 462], 6544985/10^8, 306565500/10^8⟩
theorem cell7338_ok : cell7338.linearCheck = true ∨ cell7338.check = true :=
  Or.inl (by decide +kernel)

def cell7339 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 37, 39], ![30, 306, 414, 450, 474], 6544985/10^8, 307376374/10^8⟩
theorem cell7339_ok : cell7339.linearCheck = true ∨ cell7339.check = true :=
  Or.inl (by decide +kernel)

def cell7340 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 37, 40], ![30, 306, 414, 450, 486], 6544985/10^8, 307031885/10^8⟩
theorem cell7340_ok : cell7340.linearCheck = true ∨ cell7340.check = true :=
  Or.inl (by decide +kernel)

def cell7341 : QuadraticCell :=
  ⟨48, ![2, 25, 34, 37, 41], ![30, 306, 414, 450, 498], 6544985/10^8, 305534052/10^8⟩
theorem cell7341_ok : cell7341.linearCheck = true ∨ cell7341.check = true :=
  Or.inl (by decide +kernel)

def cell7342 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 35, 38], ![30, 306, 426, 426, 462], 6544985/10^8, 304461402/10^8⟩
theorem cell7342_ok : cell7342.linearCheck = true ∨ cell7342.check = true :=
  Or.inl (by decide +kernel)

def cell7343 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 35, 39], ![30, 306, 426, 426, 474], 6544985/10^8, 304703514/10^8⟩
theorem cell7343_ok : cell7343.linearCheck = true ∨ cell7343.check = true :=
  Or.inl (by decide +kernel)

def cell7344 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 35, 40], ![30, 306, 426, 426, 486], 6544985/10^8, 303795242/10^8⟩
theorem cell7344_ok : cell7344.linearCheck = true ∨ cell7344.check = true :=
  Or.inl (by decide +kernel)

def cell7345 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 35, 41], ![30, 306, 426, 426, 498], 6544985/10^8, 301741868/10^8⟩
theorem cell7345_ok : cell7345.linearCheck = true ∨ cell7345.check = true :=
  Or.inl (by decide +kernel)

def cell7346 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 36, 38], ![30, 306, 426, 438, 462], 6544985/10^8, 309667765/10^8⟩
theorem cell7346_ok : cell7346.linearCheck = true ∨ cell7346.check = true :=
  Or.inl (by decide +kernel)

def cell7347 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 36, 39], ![30, 306, 426, 438, 474], 6544985/10^8, 310415475/10^8⟩
theorem cell7347_ok : cell7347.linearCheck = true ∨ cell7347.check = true :=
  Or.inl (by decide +kernel)

def cell7348 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 36, 40], ![30, 306, 426, 438, 486], 6544985/10^8, 310002328/10^8⟩
theorem cell7348_ok : cell7348.linearCheck = true ∨ cell7348.check = true :=
  Or.inl (by decide +kernel)

def cell7349 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 36, 41], ![30, 306, 426, 438, 498], 6544985/10^8, 308430769/10^8⟩
theorem cell7349_ok : cell7349.linearCheck = true ∨ cell7349.check = true :=
  Or.inl (by decide +kernel)

def cell7350 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 37, 38], ![30, 306, 426, 450, 462], 6544985/10^8, 313756596/10^8⟩
theorem cell7350_ok : cell7350.linearCheck = true ∨ cell7350.check = true :=
  Or.inl (by decide +kernel)

def cell7351 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 37, 39], ![30, 306, 426, 450, 474], 6544985/10^8, 315019665/10^8⟩
theorem cell7351_ok : cell7351.linearCheck = true ∨ cell7351.check = true :=
  Or.inl (by decide +kernel)

def cell7352 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 37, 40], ![30, 306, 426, 450, 486], 6544985/10^8, 315114618/10^8⟩
theorem cell7352_ok : cell7352.linearCheck = true ∨ cell7352.check = true :=
  Or.inl (by decide +kernel)

def cell7353 : QuadraticCell :=
  ⟨48, ![2, 25, 35, 37, 41], ![30, 306, 426, 450, 498], 6544985/10^8, 314040885/10^8⟩
theorem cell7353_ok : cell7353.linearCheck = true ∨ cell7353.check = true :=
  Or.inl (by decide +kernel)

def cell7354 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 30, 30], ![30, 318, 318, 366, 366], 6544985/10^8, 222100387/10^8⟩
theorem cell7354_ok : cell7354.linearCheck = true ∨ cell7354.check = true :=
  Or.inr (by decide +kernel)

def cell7355 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 30, 31], ![30, 318, 318, 366, 378], 6544985/10^8, 223113310/10^8⟩
theorem cell7355_ok : cell7355.linearCheck = true ∨ cell7355.check = true :=
  Or.inr (by decide +kernel)

def cell7356 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 31, 31], ![30, 318, 318, 378, 378], 6544985/10^8, 224883796/10^8⟩
theorem cell7356_ok : cell7356.linearCheck = true ∨ cell7356.check = true :=
  Or.inr (by decide +kernel)

def cell7357 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 42, 44], ![30, 318, 318, 510, 534], 6544985/10^8, 221837846/10^8⟩
theorem cell7357_ok : cell7357.linearCheck = true ∨ cell7357.check = true :=
  Or.inr (by decide +kernel)

def cell7358 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 43, 43], ![30, 318, 318, 522, 522], 6544985/10^8, 223539090/10^8⟩
theorem cell7358_ok : cell7358.linearCheck = true ∨ cell7358.check = true :=
  Or.inr (by decide +kernel)

def cell7359 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 43, 44], ![30, 318, 318, 522, 534], 6544985/10^8, 221674937/10^8⟩
theorem cell7359_ok : cell7359.linearCheck = true ∨ cell7359.check = true :=
  Or.inr (by decide +kernel)

def cell7360 : QuadraticCell :=
  ⟨48, ![2, 26, 26, 44, 44], ![30, 318, 318, 534, 534], 6544985/10^8, 220572065/10^8⟩
theorem cell7360_ok : cell7360.linearCheck = true ∨ cell7360.check = true :=
  Or.inr (by decide +kernel)

def cell7361 : QuadraticCell :=
  ⟨48, ![2, 26, 30, 33, 34], ![30, 318, 366, 402, 414], 6544985/10^8, 268532092/10^8⟩
theorem cell7361_ok : cell7361.linearCheck = true ∨ cell7361.check = true :=
  Or.inr (by decide +kernel)

def cell7362 : QuadraticCell :=
  ⟨48, ![2, 26, 30, 33, 35], ![30, 318, 366, 402, 426], 6544985/10^8, 269702440/10^8⟩
theorem cell7362_ok : cell7362.linearCheck = true ∨ cell7362.check = true :=
  Or.inr (by decide +kernel)

def cell7363 : QuadraticCell :=
  ⟨48, ![2, 26, 30, 42, 44], ![30, 318, 366, 510, 534], 6544985/10^8, 271899744/10^8⟩
theorem cell7363_ok : cell7363.linearCheck = true ∨ cell7363.check = true :=
  Or.inr (by decide +kernel)

def cell7364 : QuadraticCell :=
  ⟨48, ![2, 26, 30, 43, 44], ![30, 318, 366, 522, 534], 6544985/10^8, 270964801/10^8⟩
theorem cell7364_ok : cell7364.linearCheck = true ∨ cell7364.check = true :=
  Or.inr (by decide +kernel)

def cell7365 : QuadraticCell :=
  ⟨48, ![2, 26, 31, 32, 34], ![30, 318, 378, 390, 414], 6544985/10^8, 271599005/10^8⟩
theorem cell7365_ok : cell7365.linearCheck = true ∨ cell7365.check = true :=
  Or.inr (by decide +kernel)

def cell7366 : QuadraticCell :=
  ⟨48, ![2, 26, 31, 32, 35], ![30, 318, 378, 390, 426], 6544985/10^8, 272693518/10^8⟩
theorem cell7366_ok : cell7366.linearCheck = true ∨ cell7366.check = true :=
  Or.inr (by decide +kernel)

def cell7367 : QuadraticCell :=
  ⟨48, ![2, 26, 31, 33, 34], ![30, 318, 378, 402, 414], 6544985/10^8, 276012688/10^8⟩
theorem cell7367_ok : cell7367.linearCheck = true ∨ cell7367.check = true :=
  Or.inr (by decide +kernel)

def cell7368 : QuadraticCell :=
  ⟨48, ![2, 26, 31, 33, 35], ![30, 318, 378, 402, 426], 6544985/10^8, 277685586/10^8⟩
theorem cell7368_ok : cell7368.linearCheck = true ∨ cell7368.check = true :=
  Or.inl (by decide +kernel)

def cell7369 : QuadraticCell :=
  ⟨48, ![2, 26, 31, 42, 44], ![30, 318, 378, 510, 534], 6544985/10^8, 284923434/10^8⟩
theorem cell7369_ok : cell7369.linearCheck = true ∨ cell7369.check = true :=
  Or.inl (by decide +kernel)

def cell7370 : QuadraticCell :=
  ⟨48, ![2, 26, 31, 43, 44], ![30, 318, 378, 522, 534], 6544985/10^8, 284031364/10^8⟩
theorem cell7370_ok : cell7370.linearCheck = true ∨ cell7370.check = true :=
  Or.inl (by decide +kernel)

def cell7371 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 32, 34], ![30, 330, 354, 390, 414], 6544985/10^8, 267940542/10^8⟩
theorem cell7371_ok : cell7371.linearCheck = true ∨ cell7371.check = true :=
  Or.inr (by decide +kernel)

def cell7372 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 32, 35], ![30, 330, 354, 390, 426], 6544985/10^8, 268311616/10^8⟩
theorem cell7372_ok : cell7372.linearCheck = true ∨ cell7372.check = true :=
  Or.inr (by decide +kernel)

def cell7373 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 33, 34], ![30, 330, 354, 402, 414], 6544985/10^8, 271669639/10^8⟩
theorem cell7373_ok : cell7373.linearCheck = true ∨ cell7373.check = true :=
  Or.inr (by decide +kernel)

def cell7374 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 33, 35], ![30, 330, 354, 402, 426], 6544985/10^8, 272642490/10^8⟩
theorem cell7374_ok : cell7374.linearCheck = true ∨ cell7374.check = true :=
  Or.inr (by decide +kernel)

def cell7375 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 34, 34], ![30, 330, 354, 414, 414], 6544985/10^8, 274330746/10^8⟩
theorem cell7375_ok : cell7375.linearCheck = true ∨ cell7375.check = true :=
  Or.inr (by decide +kernel)

def cell7376 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 34, 35], ![30, 330, 354, 414, 426], 6544985/10^8, 275909715/10^8⟩
theorem cell7376_ok : cell7376.linearCheck = true ∨ cell7376.check = true :=
  Or.inr (by decide +kernel)

def cell7377 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 35, 35], ![30, 330, 354, 426, 426], 6544985/10^8, 278095647/10^8⟩
theorem cell7377_ok : cell7377.linearCheck = true ∨ cell7377.check = true :=
  Or.inl (by decide +kernel)

def cell7378 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 40, 42], ![30, 330, 354, 486, 510], 6544985/10^8, 278128183/10^8⟩
theorem cell7378_ok : cell7378.linearCheck = true ∨ cell7378.check = true :=
  Or.inl (by decide +kernel)

def cell7379 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 40, 43], ![30, 330, 354, 486, 522], 6544985/10^8, 274535965/10^8⟩
theorem cell7379_ok : cell7379.linearCheck = true ∨ cell7379.check = true :=
  Or.inr (by decide +kernel)

def cell7380 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 41, 42], ![30, 330, 354, 498, 510], 6544985/10^8, 277924605/10^8⟩
theorem cell7380_ok : cell7380.linearCheck = true ∨ cell7380.check = true :=
  Or.inl (by decide +kernel)

def cell7381 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 41, 43], ![30, 330, 354, 498, 522], 6544985/10^8, 274931521/10^8⟩
theorem cell7381_ok : cell7381.linearCheck = true ∨ cell7381.check = true :=
  Or.inr (by decide +kernel)

def cell7382 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 42, 42], ![30, 330, 354, 510, 510], 6544985/10^8, 276625358/10^8⟩
theorem cell7382_ok : cell7382.linearCheck = true ∨ cell7382.check = true :=
  Or.inr (by decide +kernel)

def cell7383 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 42, 43], ![30, 330, 354, 510, 522], 6544985/10^8, 274237345/10^8⟩
theorem cell7383_ok : cell7383.linearCheck = true ∨ cell7383.check = true :=
  Or.inr (by decide +kernel)

def cell7384 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 42, 44], ![30, 330, 354, 510, 534], 6544985/10^8, 270773326/10^8⟩
theorem cell7384_ok : cell7384.linearCheck = true ∨ cell7384.check = true :=
  Or.inr (by decide +kernel)

def cell7385 : QuadraticCell :=
  ⟨48, ![2, 27, 29, 43, 43], ![30, 330, 354, 522, 522], 6544985/10^8, 272457079/10^8⟩
theorem cell7385_ok : cell7385.linearCheck = true ∨ cell7385.check = true :=
  Or.inr (by decide +kernel)

def cell7386 : QuadraticCell :=
  ⟨48, ![2, 27, 30, 32, 34], ![30, 330, 366, 390, 414], 6544985/10^8, 276138620/10^8⟩
theorem cell7386_ok : cell7386.linearCheck = true ∨ cell7386.check = true :=
  Or.inr (by decide +kernel)

def cell7387 : QuadraticCell :=
  ⟨48, ![2, 27, 30, 32, 35], ![30, 330, 366, 390, 426], 6544985/10^8, 276989200/10^8⟩
theorem cell7387_ok : cell7387.linearCheck = true ∨ cell7387.check = true :=
  Or.inr (by decide +kernel)

def cell7388 : QuadraticCell :=
  ⟨48, ![2, 27, 30, 33, 34], ![30, 330, 366, 402, 414], 6544985/10^8, 280322944/10^8⟩
theorem cell7388_ok : cell7388.linearCheck = true ∨ cell7388.check = true :=
  Or.inl (by decide +kernel)

def cell7389 : QuadraticCell :=
  ⟨48, ![2, 27, 30, 33, 35], ![30, 330, 366, 402, 426], 6544985/10^8, 281748074/10^8⟩
theorem cell7389_ok : cell7389.linearCheck = true ∨ cell7389.check = true :=
  Or.inl (by decide +kernel)

def cell7390 : QuadraticCell :=
  ⟨48, ![2, 27, 30, 42, 44], ![30, 330, 366, 510, 534], 6544985/10^8, 283852148/10^8⟩
theorem cell7390_ok : cell7390.linearCheck = true ∨ cell7390.check = true :=
  Or.inl (by decide +kernel)

def cell7391 : QuadraticCell :=
  ⟨48, ![2, 27, 30, 43, 44], ![30, 330, 366, 522, 534], 6544985/10^8, 282654191/10^8⟩
theorem cell7391_ok : cell7391.linearCheck = true ∨ cell7391.check = true :=
  Or.inl (by decide +kernel)

def cell7392 : QuadraticCell :=
  ⟨48, ![2, 27, 31, 32, 34], ![30, 330, 378, 390, 414], 6544985/10^8, 283358202/10^8⟩
theorem cell7392_ok : cell7392.linearCheck = true ∨ cell7392.check = true :=
  Or.inl (by decide +kernel)

def cell7393 : QuadraticCell :=
  ⟨48, ![2, 27, 31, 32, 35], ![30, 330, 378, 390, 426], 6544985/10^8, 284708112/10^8⟩
theorem cell7393_ok : cell7393.linearCheck = true ∨ cell7393.check = true :=
  Or.inl (by decide +kernel)

def cell7394 : QuadraticCell :=
  ⟨48, ![2, 27, 31, 33, 34], ![30, 330, 378, 402, 414], 6544985/10^8, 288011860/10^8⟩
theorem cell7394_ok : cell7394.linearCheck = true ∨ cell7394.check = true :=
  Or.inl (by decide +kernel)

def cell7395 : QuadraticCell :=
  ⟨48, ![2, 27, 31, 33, 35], ![30, 330, 378, 402, 426], 6544985/10^8, 289910701/10^8⟩
theorem cell7395_ok : cell7395.linearCheck = true ∨ cell7395.check = true :=
  Or.inl (by decide +kernel)

def cell7396 : QuadraticCell :=
  ⟨48, ![2, 27, 31, 42, 44], ![30, 330, 378, 510, 534], 6544985/10^8, 296850625/10^8⟩
theorem cell7396_ok : cell7396.linearCheck = true ∨ cell7396.check = true :=
  Or.inl (by decide +kernel)

def cell7397 : QuadraticCell :=
  ⟨48, ![2, 27, 31, 43, 44], ![30, 330, 378, 522, 534], 6544985/10^8, 295705332/10^8⟩
theorem cell7397_ok : cell7397.linearCheck = true ∨ cell7397.check = true :=
  Or.inl (by decide +kernel)

def cell7398 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 34, 34], ![30, 342, 342, 414, 414], 6544985/10^8, 275332007/10^8⟩
theorem cell7398_ok : cell7398.linearCheck = true ∨ cell7398.check = true :=
  Or.inr (by decide +kernel)

def cell7399 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 34, 35], ![30, 342, 342, 414, 426], 6544985/10^8, 276844492/10^8⟩
theorem cell7399_ok : cell7399.linearCheck = true ∨ cell7399.check = true :=
  Or.inr (by decide +kernel)

def cell7400 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 35, 35], ![30, 342, 342, 426, 426], 6544985/10^8, 278962786/10^8⟩
theorem cell7400_ok : cell7400.linearCheck = true ∨ cell7400.check = true :=
  Or.inl (by decide +kernel)

def cell7401 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 40, 42], ![30, 342, 342, 486, 510], 6544985/10^8, 278088334/10^8⟩
theorem cell7401_ok : cell7401.linearCheck = true ∨ cell7401.check = true :=
  Or.inl (by decide +kernel)

def cell7402 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 40, 43], ![30, 342, 342, 486, 522], 6544985/10^8, 274418375/10^8⟩
theorem cell7402_ok : cell7402.linearCheck = true ∨ cell7402.check = true :=
  Or.inr (by decide +kernel)

def cell7403 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 41, 42], ![30, 342, 342, 498, 510], 6544985/10^8, 277804346/10^8⟩
theorem cell7403_ok : cell7403.linearCheck = true ∨ cell7403.check = true :=
  Or.inl (by decide +kernel)

def cell7404 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 41, 43], ![30, 342, 342, 498, 522], 6544985/10^8, 274732820/10^8⟩
theorem cell7404_ok : cell7404.linearCheck = true ∨ cell7404.check = true :=
  Or.inr (by decide +kernel)

def cell7405 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 42, 42], ![30, 342, 342, 510, 510], 6544985/10^8, 276425133/10^8⟩
theorem cell7405_ok : cell7405.linearCheck = true ∨ cell7405.check = true :=
  Or.inr (by decide +kernel)

def cell7406 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 42, 43], ![30, 342, 342, 510, 522], 6544985/10^8, 273958026/10^8⟩
theorem cell7406_ok : cell7406.linearCheck = true ∨ cell7406.check = true :=
  Or.inr (by decide +kernel)

def cell7407 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 42, 44], ![30, 342, 342, 510, 534], 6544985/10^8, 270416210/10^8⟩
theorem cell7407_ok : cell7407.linearCheck = true ∨ cell7407.check = true :=
  Or.inr (by decide +kernel)

def cell7408 : QuadraticCell :=
  ⟨48, ![2, 28, 28, 43, 43], ![30, 342, 342, 522, 522], 6544985/10^8, 272098055/10^8⟩
theorem cell7408_ok : cell7408.linearCheck = true ∨ cell7408.check = true :=
  Or.inr (by decide +kernel)

def cell7409 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 34, 34], ![30, 342, 354, 414, 414], 6544985/10^8, 285517068/10^8⟩
theorem cell7409_ok : cell7409.linearCheck = true ∨ cell7409.check = true :=
  Or.inl (by decide +kernel)

def cell7410 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 34, 35], ![30, 342, 354, 414, 426], 6544985/10^8, 287397165/10^8⟩
theorem cell7410_ok : cell7410.linearCheck = true ∨ cell7410.check = true :=
  Or.inl (by decide +kernel)

def cell7411 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 35, 35], ![30, 342, 354, 426, 426], 6544985/10^8, 289855947/10^8⟩
theorem cell7411_ok : cell7411.linearCheck = true ∨ cell7411.check = true :=
  Or.inl (by decide +kernel)

def cell7412 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 40, 42], ![30, 342, 354, 486, 510], 6544985/10^8, 291156181/10^8⟩
theorem cell7412_ok : cell7412.linearCheck = true ∨ cell7412.check = true :=
  Or.inl (by decide +kernel)

def cell7413 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 40, 43], ![30, 342, 354, 486, 522], 6544985/10^8, 287499001/10^8⟩
theorem cell7413_ok : cell7413.linearCheck = true ∨ cell7413.check = true :=
  Or.inl (by decide +kernel)

def cell7414 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 41, 42], ![30, 342, 354, 498, 510], 6544985/10^8, 290884951/10^8⟩
theorem cell7414_ok : cell7414.linearCheck = true ∨ cell7414.check = true :=
  Or.inl (by decide +kernel)

def cell7415 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 41, 43], ![30, 342, 354, 498, 522], 6544985/10^8, 287799155/10^8⟩
theorem cell7415_ok : cell7415.linearCheck = true ∨ cell7415.check = true :=
  Or.inl (by decide +kernel)

def cell7416 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 42, 42], ![30, 342, 354, 510, 510], 6544985/10^8, 289490912/10^8⟩
theorem cell7416_ok : cell7416.linearCheck = true ∨ cell7416.check = true :=
  Or.inl (by decide +kernel)

def cell7417 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 42, 43], ![30, 342, 354, 510, 522], 6544985/10^8, 286981819/10^8⟩
theorem cell7417_ok : cell7417.linearCheck = true ∨ cell7417.check = true :=
  Or.inl (by decide +kernel)

def cell7418 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 42, 44], ![30, 342, 354, 510, 534], 6544985/10^8, 283371725/10^8⟩
theorem cell7418_ok : cell7418.linearCheck = true ∨ cell7418.check = true :=
  Or.inl (by decide +kernel)

def cell7419 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 43, 43], ![30, 342, 354, 522, 522], 6544985/10^8, 285051481/10^8⟩
theorem cell7419_ok : cell7419.linearCheck = true ∨ cell7419.check = true :=
  Or.inl (by decide +kernel)

def cell7420 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 43, 44], ![30, 342, 354, 522, 534], 6544985/10^8, 282018784/10^8⟩
theorem cell7420_ok : cell7420.linearCheck = true ∨ cell7420.check = true :=
  Or.inl (by decide +kernel)

def cell7421 : QuadraticCell :=
  ⟨48, ![2, 28, 29, 44, 44], ![30, 342, 354, 534, 534], 6544985/10^8, 279565820/10^8⟩
theorem cell7421_ok : cell7421.linearCheck = true ∨ cell7421.check = true :=
  Or.inl (by decide +kernel)

def cell7422 : QuadraticCell :=
  ⟨48, ![2, 28, 30, 42, 44], ![30, 342, 366, 510, 534], 6544985/10^8, 296452235/10^8⟩
theorem cell7422_ok : cell7422.linearCheck = true ∨ cell7422.check = true :=
  Or.inl (by decide +kernel)

def cell7423 : QuadraticCell :=
  ⟨48, ![2, 28, 30, 43, 44], ![30, 342, 366, 522, 534], 6544985/10^8, 295083583/10^8⟩
theorem cell7423_ok : cell7423.linearCheck = true ∨ cell7423.check = true :=
  Or.inl (by decide +kernel)

def cell7424 : QuadraticCell :=
  ⟨48, ![2, 28, 31, 42, 44], ![30, 342, 378, 510, 534], 6544985/10^8, 309432280/10^8⟩
theorem cell7424_ok : cell7424.linearCheck = true ∨ cell7424.check = true :=
  Or.inl (by decide +kernel)

def cell7425 : QuadraticCell :=
  ⟨48, ![2, 28, 31, 43, 44], ![30, 342, 378, 522, 534], 6544985/10^8, 308121289/10^8⟩
theorem cell7425_ok : cell7425.linearCheck = true ∨ cell7425.check = true :=
  Or.inl (by decide +kernel)

def cell7426 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 34, 34], ![30, 354, 354, 414, 414], 6544985/10^8, 295929863/10^8⟩
theorem cell7426_ok : cell7426.linearCheck = true ∨ cell7426.check = true :=
  Or.inl (by decide +kernel)

def cell7427 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 34, 35], ![30, 354, 354, 414, 426], 6544985/10^8, 298150287/10^8⟩
theorem cell7427_ok : cell7427.linearCheck = true ∨ cell7427.check = true :=
  Or.inl (by decide +kernel)

def cell7428 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 35, 35], ![30, 354, 354, 426, 426], 6544985/10^8, 300923427/10^8⟩
theorem cell7428_ok : cell7428.linearCheck = true ∨ cell7428.check = true :=
  Or.inl (by decide +kernel)

def cell7429 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 40, 42], ![30, 354, 354, 486, 510], 6544985/10^8, 304225127/10^8⟩
theorem cell7429_ok : cell7429.linearCheck = true ∨ cell7429.check = true :=
  Or.inl (by decide +kernel)

def cell7430 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 40, 43], ![30, 354, 354, 486, 522], 6544985/10^8, 300579626/10^8⟩
theorem cell7430_ok : cell7430.linearCheck = true ∨ cell7430.check = true :=
  Or.inl (by decide +kernel)

def cell7431 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 41, 42], ![30, 354, 354, 498, 510], 6544985/10^8, 303965558/10^8⟩
theorem cell7431_ok : cell7431.linearCheck = true ∨ cell7431.check = true :=
  Or.inl (by decide +kernel)

def cell7432 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 41, 43], ![30, 354, 354, 498, 522], 6544985/10^8, 300866731/10^8⟩
theorem cell7432_ok : cell7432.linearCheck = true ∨ cell7432.check = true :=
  Or.inl (by decide +kernel)

def cell7433 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 42, 42], ![30, 354, 354, 510, 510], 6544985/10^8, 302557973/10^8⟩
theorem cell7433_ok : cell7433.linearCheck = true ∨ cell7433.check = true :=
  Or.inl (by decide +kernel)

def cell7434 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 42, 43], ![30, 354, 354, 510, 522], 6544985/10^8, 300010557/10^8⟩
theorem cell7434_ok : cell7434.linearCheck = true ∨ cell7434.check = true :=
  Or.inl (by decide +kernel)

def cell7435 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 42, 44], ![30, 354, 354, 510, 534], 6544985/10^8, 296338232/10^8⟩
theorem cell7435_ok : cell7435.linearCheck = true ∨ cell7435.check = true :=
  Or.inl (by decide +kernel)

def cell7436 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 43, 43], ![30, 354, 354, 522, 522], 6544985/10^8, 298016018/10^8⟩
theorem cell7436_ok : cell7436.linearCheck = true ∨ cell7436.check = true :=
  Or.inl (by decide +kernel)

def cell7437 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 43, 44], ![30, 354, 354, 522, 534], 6544985/10^8, 294894623/10^8⟩
theorem cell7437_ok : cell7437.linearCheck = true ∨ cell7437.check = true :=
  Or.inl (by decide +kernel)

def cell7438 : QuadraticCell :=
  ⟨48, ![2, 29, 29, 44, 44], ![30, 354, 354, 534, 534], 6544985/10^8, 292325735/10^8⟩
theorem cell7438_ok : cell7438.linearCheck = true ∨ cell7438.check = true :=
  Or.inl (by decide +kernel)

def cell7439 : QuadraticCell :=
  ⟨48, ![2, 29, 30, 42, 44], ![30, 354, 366, 510, 534], 6544985/10^8, 309418840/10^8⟩
theorem cell7439_ok : cell7439.linearCheck = true ∨ cell7439.check = true :=
  Or.inl (by decide +kernel)

def cell7440 : QuadraticCell :=
  ⟨48, ![2, 29, 30, 43, 44], ![30, 354, 366, 522, 534], 6544985/10^8, 307964028/10^8⟩
theorem cell7440_ok : cell7440.linearCheck = true ∨ cell7440.check = true :=
  Or.inl (by decide +kernel)

def cell7441 : QuadraticCell :=
  ⟨48, ![2, 29, 31, 42, 44], ![30, 354, 378, 510, 534], 6544985/10^8, 322389473/10^8⟩
theorem cell7441_ok : cell7441.linearCheck = true ∨ cell7441.check = true :=
  Or.inl (by decide +kernel)

def cell7442 : QuadraticCell :=
  ⟨48, ![2, 29, 31, 43, 44], ![30, 354, 378, 522, 534], 6544985/10^8, 320993452/10^8⟩
theorem cell7442_ok : cell7442.linearCheck = true ∨ cell7442.check = true :=
  Or.inl (by decide +kernel)

def cell7443 : QuadraticCell :=
  ⟨48, ![3, 3, 8, 34, 34], ![42, 42, 102, 414, 414], 6544985/10^8, 285154795/10^8⟩
theorem cell7443_ok : cell7443.linearCheck = true ∨ cell7443.check = true :=
  Or.inl (by decide +kernel)

def cell7444 : QuadraticCell :=
  ⟨48, ![3, 3, 8, 34, 35], ![42, 42, 102, 414, 426], 6544985/10^8, 298206776/10^8⟩
theorem cell7444_ok : cell7444.linearCheck = true ∨ cell7444.check = true :=
  Or.inl (by decide +kernel)

def cell7445 : QuadraticCell :=
  ⟨48, ![3, 3, 8, 35, 35], ![42, 42, 102, 426, 426], 6544985/10^8, 311261161/10^8⟩
theorem cell7445_ok : cell7445.linearCheck = true ∨ cell7445.check = true :=
  Or.inl (by decide +kernel)

def cell7446 : QuadraticCell :=
  ⟨48, ![3, 3, 9, 34, 35], ![42, 42, 114, 414, 426], 6544985/10^8, 285848085/10^8⟩
theorem cell7446_ok : cell7446.linearCheck = true ∨ cell7446.check = true :=
  Or.inl (by decide +kernel)

def cell7447 : QuadraticCell :=
  ⟨48, ![3, 3, 9, 35, 35], ![42, 42, 114, 426, 426], 6544985/10^8, 298889298/10^8⟩
theorem cell7447_ok : cell7447.linearCheck = true ∨ cell7447.check = true :=
  Or.inl (by decide +kernel)

def cell7448 : QuadraticCell :=
  ⟨48, ![3, 3, 10, 32, 32], ![42, 42, 126, 390, 390], 6544985/10^8, 210547680/10^8⟩
theorem cell7448_ok : cell7448.linearCheck = true ∨ cell7448.check = true :=
  Or.inl (by decide +kernel)

def cell7449 : QuadraticCell :=
  ⟨48, ![3, 3, 10, 34, 36], ![42, 42, 126, 414, 438], 6544985/10^8, 286139188/10^8⟩
theorem cell7449_ok : cell7449.linearCheck = true ∨ cell7449.check = true :=
  Or.inl (by decide +kernel)

def cell7450 : QuadraticCell :=
  ⟨48, ![3, 3, 10, 34, 37], ![42, 42, 126, 414, 450], 6544985/10^8, 299038383/10^8⟩
theorem cell7450_ok : cell7450.linearCheck = true ∨ cell7450.check = true :=
  Or.inl (by decide +kernel)

def cell7451 : QuadraticCell :=
  ⟨48, ![3, 3, 10, 35, 35], ![42, 42, 126, 426, 426], 6544985/10^8, 286100076/10^8⟩
theorem cell7451_ok : cell7451.linearCheck = true ∨ cell7451.check = true :=
  Or.inl (by decide +kernel)

def cell7452 : QuadraticCell :=
  ⟨48, ![3, 3, 10, 35, 36], ![42, 42, 126, 426, 438], 6544985/10^8, 299167711/10^8⟩
theorem cell7452_ok : cell7452.linearCheck = true ∨ cell7452.check = true :=
  Or.inl (by decide +kernel)

def cell7453 : QuadraticCell :=
  ⟨48, ![3, 3, 10, 35, 37], ![42, 42, 126, 426, 450], 6544985/10^8, 312057981/10^8⟩
theorem cell7453_ok : cell7453.linearCheck = true ∨ cell7453.check = true :=
  Or.inl (by decide +kernel)

def cell7454 : QuadraticCell :=
  ⟨48, ![3, 3, 11, 32, 32], ![42, 42, 138, 390, 390], 6544985/10^8, 197656207/10^8⟩
theorem cell7454_ok : cell7454.linearCheck = true ∨ cell7454.check = true :=
  Or.inl (by decide +kernel)

def cell7455 : QuadraticCell :=
  ⟨48, ![3, 3, 11, 32, 33], ![42, 42, 138, 390, 402], 6544985/10^8, 209577657/10^8⟩
theorem cell7455_ok : cell7455.linearCheck = true ∨ cell7455.check = true :=
  Or.inl (by decide +kernel)

def cell7456 : QuadraticCell :=
  ⟨48, ![3, 3, 11, 34, 37], ![42, 42, 138, 414, 450], 6544985/10^8, 286024353/10^8⟩
theorem cell7456_ok : cell7456.linearCheck = true ∨ cell7456.check = true :=
  Or.inl (by decide +kernel)

def cell7457 : QuadraticCell :=
  ⟨48, ![3, 3, 11, 35, 36], ![42, 42, 138, 426, 438], 6544985/10^8, 286139188/10^8⟩
theorem cell7457_ok : cell7457.linearCheck = true ∨ cell7457.check = true :=
  Or.inl (by decide +kernel)

def cell7458 : QuadraticCell :=
  ⟨48, ![3, 3, 11, 35, 37], ![42, 42, 138, 426, 450], 6544985/10^8, 299038383/10^8⟩
theorem cell7458_ok : cell7458.linearCheck = true ∨ cell7458.check = true :=
  Or.inl (by decide +kernel)

def cell7459 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 32, 32], ![42, 42, 150, 390, 390], 6544985/10^8, 184589689/10^8⟩
theorem cell7459_ok : cell7459.linearCheck = true ∨ cell7459.check = true :=
  Or.inl (by decide +kernel)

def cell7460 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 32, 33], ![42, 42, 150, 390, 402], 6544985/10^8, 196499401/10^8⟩
theorem cell7460_ok : cell7460.linearCheck = true ∨ cell7460.check = true :=
  Or.inl (by decide +kernel)

def cell7461 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 33, 33], ![42, 42, 150, 402, 402], 6544985/10^8, 208549470/10^8⟩
theorem cell7461_ok : cell7461.linearCheck = true ∨ cell7461.check = true :=
  Or.inl (by decide +kernel)

def cell7462 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 35, 37], ![42, 42, 150, 426, 450], 6544985/10^8, 285964838/10^8⟩
theorem cell7462_ok : cell7462.linearCheck = true ∨ cell7462.check = true :=
  Or.inl (by decide +kernel)

def cell7463 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 36, 36], ![42, 42, 150, 438, 438], 6544985/10^8, 286139188/10^8⟩
theorem cell7463_ok : cell7463.linearCheck = true ∨ cell7463.check = true :=
  Or.inl (by decide +kernel)

def cell7464 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 36, 37], ![42, 42, 150, 438, 450], 6544985/10^8, 299038383/10^8⟩
theorem cell7464_ok : cell7464.linearCheck = true ∨ cell7464.check = true :=
  Or.inl (by decide +kernel)

def cell7465 : QuadraticCell :=
  ⟨48, ![3, 3, 12, 37, 37], ![42, 42, 150, 450, 450], 6544985/10^8, 311952687/10^8⟩
theorem cell7465_ok : cell7465.linearCheck = true ∨ cell7465.check = true :=
  Or.inl (by decide +kernel)

def cell7466 : QuadraticCell :=
  ⟨48, ![3, 3, 13, 32, 32], ![42, 42, 162, 390, 390], 6544985/10^8, 171557328/10^8⟩
theorem cell7466_ok : cell7466.linearCheck = true ∨ cell7466.check = true :=
  Or.inl (by decide +kernel)

def cell7467 : QuadraticCell :=
  ⟨48, ![3, 3, 13, 32, 33], ![42, 42, 162, 390, 402], 6544985/10^8, 183505366/10^8⟩
theorem cell7467_ok : cell7467.linearCheck = true ∨ cell7467.check = true :=
  Or.inl (by decide +kernel)

def cell7468 : QuadraticCell :=
  ⟨48, ![3, 3, 13, 33, 33], ![42, 42, 162, 402, 402], 6544985/10^8, 195598383/10^8⟩
theorem cell7468_ok : cell7468.linearCheck = true ∨ cell7468.check = true :=
  Or.inl (by decide +kernel)

def cell7469 : QuadraticCell :=
  ⟨48, ![3, 3, 13, 36, 37], ![42, 42, 162, 438, 450], 6544985/10^8, 286139188/10^8⟩
theorem cell7469_ok : cell7469.linearCheck = true ∨ cell7469.check = true :=
  Or.inl (by decide +kernel)

def cell7470 : QuadraticCell :=
  ⟨48, ![3, 3, 13, 37, 37], ![42, 42, 162, 450, 450], 6544985/10^8, 299038383/10^8⟩
theorem cell7470_ok : cell7470.linearCheck = true ∨ cell7470.check = true :=
  Or.inl (by decide +kernel)

def cell7471 : QuadraticCell :=
  ⟨48, ![3, 3, 14, 34, 34], ![42, 42, 174, 414, 414], 6544985/10^8, 208618371/10^8⟩
theorem cell7471_ok : cell7471.linearCheck = true ∨ cell7471.check = true :=
  Or.inl (by decide +kernel)

def cell7472 : QuadraticCell :=
  ⟨48, ![3, 3, 14, 37, 37], ![42, 42, 174, 450, 450], 6544985/10^8, 286543997/10^8⟩
theorem cell7472_ok : cell7472.linearCheck = true ∨ cell7472.check = true :=
  Or.inl (by decide +kernel)

def cell7473 : QuadraticCell :=
  ⟨48, ![3, 3, 15, 34, 34], ![42, 42, 186, 414, 414], 6544985/10^8, 196952977/10^8⟩
theorem cell7473_ok : cell7473.linearCheck = true ∨ cell7473.check = true :=
  Or.inl (by decide +kernel)

def cell7474 : QuadraticCell :=
  ⟨48, ![3, 3, 15, 34, 35], ![42, 42, 186, 414, 426], 6544985/10^8, 210024123/10^8⟩
theorem cell7474_ok : cell7474.linearCheck = true ∨ cell7474.check = true :=
  Or.inl (by decide +kernel)

def cell7475 : QuadraticCell :=
  ⟨48, ![3, 3, 15, 37, 37], ![42, 42, 186, 450, 450], 6544985/10^8, 274754785/10^8⟩
theorem cell7475_ok : cell7475.linearCheck = true ∨ cell7475.check = true :=
  Or.inr (by decide +kernel)

def cell7476 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 16, 40], ![42, 42, 198, 198, 486], 6544985/10^8, 282032724/10^8⟩
theorem cell7476_ok : cell7476.linearCheck = true ∨ cell7476.check = true :=
  Or.inl (by decide +kernel)

def cell7477 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 16, 41], ![42, 42, 198, 198, 498], 6544985/10^8, 295113349/10^8⟩
theorem cell7477_ok : cell7477.linearCheck = true ∨ cell7477.check = true :=
  Or.inl (by decide +kernel)

def cell7478 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 16, 42], ![42, 42, 198, 198, 510], 6544985/10^8, 308086198/10^8⟩
theorem cell7478_ok : cell7478.linearCheck = true ∨ cell7478.check = true :=
  Or.inl (by decide +kernel)

def cell7479 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 16, 43], ![42, 42, 198, 198, 522], 6544985/10^8, 320755695/10^8⟩
theorem cell7479_ok : cell7479.linearCheck = true ∨ cell7479.check = true :=
  Or.inl (by decide +kernel)

def cell7480 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 17, 41], ![42, 42, 198, 210, 498], 6544985/10^8, 282032724/10^8⟩
theorem cell7480_ok : cell7480.linearCheck = true ∨ cell7480.check = true :=
  Or.inl (by decide +kernel)

def cell7481 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 17, 42], ![42, 42, 198, 210, 510], 6544985/10^8, 295005756/10^8⟩
theorem cell7481_ok : cell7481.linearCheck = true ∨ cell7481.check = true :=
  Or.inl (by decide +kernel)

def cell7482 : QuadraticCell :=
  ⟨48, ![3, 3, 16, 17, 43], ![42, 42, 198, 210, 522], 6544985/10^8, 307676716/10^8⟩
theorem cell7482_ok : cell7482.linearCheck = true ∨ cell7482.check = true :=
  Or.inl (by decide +kernel)

def cell7483 : QuadraticCell :=
  ⟨48, ![3, 3, 17, 17, 42], ![42, 42, 210, 210, 510], 6544985/10^8, 281925331/10^8⟩
theorem cell7483_ok : cell7483.linearCheck = true ∨ cell7483.check = true :=
  Or.inl (by decide +kernel)

def cell7484 : QuadraticCell :=
  ⟨48, ![3, 3, 17, 17, 43], ![42, 42, 210, 210, 522], 6544985/10^8, 294597883/10^8⟩
theorem cell7484_ok : cell7484.linearCheck = true ∨ cell7484.check = true :=
  Or.inl (by decide +kernel)

def cell7485 : QuadraticCell :=
  ⟨48, ![3, 3, 18, 18, 44], ![42, 42, 222, 222, 534], 6544985/10^8, 280780202/10^8⟩
theorem cell7485_ok : cell7485.linearCheck = true ∨ cell7485.check = true :=
  Or.inl (by decide +kernel)

def cell7486 : QuadraticCell :=
  ⟨48, ![3, 3, 18, 19, 40], ![42, 42, 222, 234, 486], 6544985/10^8, 217408892/10^8⟩
theorem cell7486_ok : cell7486.linearCheck = true ∨ cell7486.check = true :=
  Or.inr (by decide +kernel)

def cell7487 : QuadraticCell :=
  ⟨48, ![3, 3, 18, 21, 42], ![42, 42, 222, 258, 510], 6544985/10^8, 220572065/10^8⟩
theorem cell7487_ok : cell7487.linearCheck = true ∨ cell7487.check = true :=
  Or.inr (by decide +kernel)

def cell7488 : QuadraticCell :=
  ⟨48, ![3, 3, 19, 19, 40], ![42, 42, 234, 234, 486], 6544985/10^8, 204922903/10^8⟩
theorem cell7488_ok : cell7488.linearCheck = true ∨ cell7488.check = true :=
  Or.inl (by decide +kernel)

def cell7489 : QuadraticCell :=
  ⟨48, ![3, 3, 19, 19, 41], ![42, 42, 234, 234, 498], 6544985/10^8, 217988005/10^8⟩
theorem cell7489_ok : cell7489.linearCheck = true ∨ cell7489.check = true :=
  Or.inr (by decide +kernel)

def cell7490 : QuadraticCell :=
  ⟨48, ![3, 3, 19, 20, 42], ![42, 42, 234, 246, 510], 6544985/10^8, 219050730/10^8⟩
theorem cell7490_ok : cell7490.linearCheck = true ∨ cell7490.check = true :=
  Or.inr (by decide +kernel)

def cell7491 : QuadraticCell :=
  ⟨48, ![3, 3, 19, 21, 42], ![42, 42, 234, 258, 510], 6544985/10^8, 208275793/10^8⟩
theorem cell7491_ok : cell7491.linearCheck = true ∨ cell7491.check = true :=
  Or.inl (by decide +kernel)

def cell7492 : QuadraticCell :=
  ⟨48, ![3, 3, 19, 21, 43], ![42, 42, 234, 258, 522], 6544985/10^8, 220572065/10^8⟩
theorem cell7492_ok : cell7492.linearCheck = true ∨ cell7492.check = true :=
  Or.inr (by decide +kernel)

def cell7493 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 20, 42], ![42, 42, 246, 246, 510], 6544985/10^8, 207379329/10^8⟩
theorem cell7493_ok : cell7493.linearCheck = true ∨ cell7493.check = true :=
  Or.inl (by decide +kernel)

def cell7494 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 20, 43], ![42, 42, 246, 246, 522], 6544985/10^8, 219705903/10^8⟩
theorem cell7494_ok : cell7494.linearCheck = true ∨ cell7494.check = true :=
  Or.inr (by decide +kernel)

def cell7495 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 21, 42], ![42, 42, 246, 258, 510], 6544985/10^8, 196827456/10^8⟩
theorem cell7495_ok : cell7495.linearCheck = true ∨ cell7495.check = true :=
  Or.inl (by decide +kernel)

def cell7496 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 21, 43], ![42, 42, 246, 258, 522], 6544985/10^8, 208985645/10^8⟩
theorem cell7496_ok : cell7496.linearCheck = true ∨ cell7496.check = true :=
  Or.inl (by decide +kernel)

def cell7497 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 21, 44], ![42, 42, 246, 258, 534], 6544985/10^8, 220572065/10^8⟩
theorem cell7497_ok : cell7497.linearCheck = true ∨ cell7497.check = true :=
  Or.inr (by decide +kernel)

def cell7498 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 22, 44], ![42, 42, 246, 270, 534], 6544985/10^8, 211009646/10^8⟩
theorem cell7498_ok : cell7498.linearCheck = true ∨ cell7498.check = true :=
  Or.inl (by decide +kernel)

def cell7499 : QuadraticCell :=
  ⟨48, ![3, 3, 20, 23, 44], ![42, 42, 246, 282, 534], 6544985/10^8, 203166718/10^8⟩
theorem cell7499_ok : cell7499.linearCheck = true ∨ cell7499.check = true :=
  Or.inl (by decide +kernel)

def cell7500 : QuadraticCell :=
  ⟨48, ![3, 3, 21, 21, 42], ![42, 42, 258, 258, 510], 6544985/10^8, 186596126/10^8⟩
theorem cell7500_ok : cell7500.linearCheck = true ∨ cell7500.check = true :=
  Or.inl (by decide +kernel)

def cell7501 : QuadraticCell :=
  ⟨48, ![3, 3, 21, 21, 43], ![42, 42, 258, 258, 522], 6544985/10^8, 198548537/10^8⟩
theorem cell7501_ok : cell7501.linearCheck = true ∨ cell7501.check = true :=
  Or.inl (by decide +kernel)

def cell7502 : QuadraticCell :=
  ⟨48, ![3, 3, 21, 21, 44], ![42, 42, 258, 258, 534], 6544985/10^8, 209903025/10^8⟩
theorem cell7502_ok : cell7502.linearCheck = true ∨ cell7502.check = true :=
  Or.inl (by decide +kernel)

def cell7503 : QuadraticCell :=
  ⟨48, ![3, 3, 21, 22, 44], ![42, 42, 258, 270, 534], 6544985/10^8, 200677832/10^8⟩
theorem cell7503_ok : cell7503.linearCheck = true ∨ cell7503.check = true :=
  Or.inl (by decide +kernel)

def cell7504 : QuadraticCell :=
  ⟨48, ![3, 3, 21, 23, 44], ![42, 42, 258, 282, 534], 6544985/10^8, 193271265/10^8⟩
theorem cell7504_ok : cell7504.linearCheck = true ∨ cell7504.check = true :=
  Or.inl (by decide +kernel)

def cell7505 : QuadraticCell :=
  ⟨48, ![3, 3, 28, 28, 44], ![42, 42, 342, 342, 534], 6544985/10^8, 213514516/10^8⟩
theorem cell7505_ok : cell7505.linearCheck = true ∨ cell7505.check = true :=
  Or.inr (by decide +kernel)

def cell7506 : QuadraticCell :=
  ⟨48, ![3, 4, 4, 20, 20], ![42, 54, 54, 246, 246], 6544985/10^8, 301045955/10^8⟩
theorem cell7506_ok : cell7506.linearCheck = true ∨ cell7506.check = true :=
  Or.inl (by decide +kernel)

def cell7507 : QuadraticCell :=
  ⟨48, ![3, 4, 4, 20, 21], ![42, 54, 54, 246, 258], 6544985/10^8, 288338434/10^8⟩
theorem cell7507_ok : cell7507.linearCheck = true ∨ cell7507.check = true :=
  Or.inl (by decide +kernel)

def cell7508 : QuadraticCell :=
  ⟨48, ![3, 4, 4, 20, 22], ![42, 54, 54, 246, 270], 6544985/10^8, 276211555/10^8⟩
theorem cell7508_ok : cell7508.linearCheck = true ∨ cell7508.check = true :=
  Or.inr (by decide +kernel)

def cell7509 : QuadraticCell :=
  ⟨48, ![3, 4, 4, 21, 21], ![42, 54, 54, 258, 258], 6544985/10^8, 275665818/10^8⟩
theorem cell7509_ok : cell7509.linearCheck = true ∨ cell7509.check = true :=
  Or.inr (by decide +kernel)

def cell7510 : QuadraticCell :=
  ⟨48, ![3, 4, 5, 20, 20], ![42, 54, 66, 246, 246], 6544985/10^8, 305036474/10^8⟩
theorem cell7510_ok : cell7510.linearCheck = true ∨ cell7510.check = true :=
  Or.inl (by decide +kernel)

def cell7511 : QuadraticCell :=
  ⟨48, ![3, 4, 5, 20, 21], ![42, 54, 66, 246, 258], 6544985/10^8, 292209742/10^8⟩
theorem cell7511_ok : cell7511.linearCheck = true ∨ cell7511.check = true :=
  Or.inl (by decide +kernel)

def cell7512 : QuadraticCell :=
  ⟨48, ![3, 4, 5, 20, 22], ![42, 54, 66, 246, 270], 6544985/10^8, 279878514/10^8⟩
theorem cell7512_ok : cell7512.linearCheck = true ∨ cell7512.check = true :=
  Or.inl (by decide +kernel)

def cell7513 : QuadraticCell :=
  ⟨48, ![3, 4, 5, 20, 23], ![42, 54, 66, 246, 282], 6544985/10^8, 268336178/10^8⟩
theorem cell7513_ok : cell7513.linearCheck = true ∨ cell7513.check = true :=
  Or.inr (by decide +kernel)

def cell7514 : QuadraticCell :=
  ⟨48, ![3, 4, 5, 21, 21], ![42, 54, 66, 258, 258], 6544985/10^8, 279406552/10^8⟩
theorem cell7514_ok : cell7514.linearCheck = true ∨ cell7514.check = true :=
  Or.inl (by decide +kernel)

def cell7515 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 20, 20], ![42, 54, 78, 246, 246], 6544985/10^8, 307897125/10^8⟩
theorem cell7515_ok : cell7515.linearCheck = true ∨ cell7515.check = true :=
  Or.inl (by decide +kernel)

def cell7516 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 20, 21], ![42, 54, 78, 246, 258], 6544985/10^8, 294972822/10^8⟩
theorem cell7516_ok : cell7516.linearCheck = true ∨ cell7516.check = true :=
  Or.inl (by decide +kernel)

def cell7517 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 20, 22], ![42, 54, 78, 246, 270], 6544985/10^8, 282459399/10^8⟩
theorem cell7517_ok : cell7517.linearCheck = true ∨ cell7517.check = true :=
  Or.inl (by decide +kernel)

def cell7518 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 20, 23], ![42, 54, 78, 246, 282], 6544985/10^8, 270642407/10^8⟩
theorem cell7518_ok : cell7518.linearCheck = true ∨ cell7518.check = true :=
  Or.inr (by decide +kernel)

def cell7519 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 21, 21], ![42, 54, 78, 258, 258], 6544985/10^8, 282062932/10^8⟩
theorem cell7519_ok : cell7519.linearCheck = true ∨ cell7519.check = true :=
  Or.inl (by decide +kernel)

def cell7520 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 21, 22], ![42, 54, 78, 258, 270], 6544985/10^8, 269579528/10^8⟩
theorem cell7520_ok : cell7520.linearCheck = true ∨ cell7520.check = true :=
  Or.inr (by decide +kernel)

def cell7521 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 22, 25], ![42, 54, 78, 270, 306], 6544985/10^8, 225726762/10^8⟩
theorem cell7521_ok : cell7521.linearCheck = true ∨ cell7521.check = true :=
  Or.inr (by decide +kernel)

def cell7522 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 23, 24], ![42, 54, 78, 282, 294], 6544985/10^8, 223585041/10^8⟩
theorem cell7522_ok : cell7522.linearCheck = true ∨ cell7522.check = true :=
  Or.inr (by decide +kernel)

def cell7523 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 23, 25], ![42, 54, 78, 282, 306], 6544985/10^8, 214705434/10^8⟩
theorem cell7523_ok : cell7523.linearCheck = true ∨ cell7523.check = true :=
  Or.inr (by decide +kernel)

def cell7524 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 30, 30], ![42, 54, 78, 366, 366], 6544985/10^8, 208357195/10^8⟩
theorem cell7524_ok : cell7524.linearCheck = true ∨ cell7524.check = true :=
  Or.inl (by decide +kernel)

def cell7525 : QuadraticCell :=
  ⟨48, ![3, 4, 6, 30, 31], ![42, 54, 78, 366, 378], 6544985/10^8, 217913380/10^8⟩
theorem cell7525_ok : cell7525.linearCheck = true ∨ cell7525.check = true :=
  Or.inr (by decide +kernel)

def cell7526 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 20, 20], ![42, 54, 90, 246, 246], 6544985/10^8, 309610777/10^8⟩
theorem cell7526_ok : cell7526.linearCheck = true ∨ cell7526.check = true :=
  Or.inl (by decide +kernel)

def cell7527 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 20, 21], ![42, 54, 90, 246, 258], 6544985/10^8, 296611851/10^8⟩
theorem cell7527_ok : cell7527.linearCheck = true ∨ cell7527.check = true :=
  Or.inl (by decide +kernel)

def cell7528 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 20, 22], ![42, 54, 90, 246, 270], 6544985/10^8, 283940099/10^8⟩
theorem cell7528_ok : cell7528.linearCheck = true ∨ cell7528.check = true :=
  Or.inl (by decide +kernel)

def cell7529 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 20, 23], ![42, 54, 90, 246, 282], 6544985/10^8, 271872907/10^8⟩
theorem cell7529_ok : cell7529.linearCheck = true ∨ cell7529.check = true :=
  Or.inr (by decide +kernel)

def cell7530 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 21, 21], ![42, 54, 90, 258, 258], 6544985/10^8, 283620437/10^8⟩
theorem cell7530_ok : cell7530.linearCheck = true ∨ cell7530.check = true :=
  Or.inl (by decide +kernel)

def cell7531 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 21, 22], ![42, 54, 90, 258, 270], 6544985/10^8, 270967194/10^8⟩
theorem cell7531_ok : cell7531.linearCheck = true ∨ cell7531.check = true :=
  Or.inr (by decide +kernel)

def cell7532 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 22, 25], ![42, 54, 90, 270, 306], 6544985/10^8, 225721760/10^8⟩
theorem cell7532_ok : cell7532.linearCheck = true ∨ cell7532.check = true :=
  Or.inr (by decide +kernel)

def cell7533 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 23, 24], ![42, 54, 90, 282, 294], 6544985/10^8, 223738432/10^8⟩
theorem cell7533_ok : cell7533.linearCheck = true ∨ cell7533.check = true :=
  Or.inr (by decide +kernel)

def cell7534 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 23, 25], ![42, 54, 90, 282, 306], 6544985/10^8, 214301336/10^8⟩
theorem cell7534_ok : cell7534.linearCheck = true ∨ cell7534.check = true :=
  Or.inr (by decide +kernel)

def cell7535 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 30, 30], ![42, 54, 90, 366, 366], 6544985/10^8, 199201922/10^8⟩
theorem cell7535_ok : cell7535.linearCheck = true ∨ cell7535.check = true :=
  Or.inl (by decide +kernel)

def cell7536 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 30, 31], ![42, 54, 90, 366, 378], 6544985/10^8, 208357195/10^8⟩
theorem cell7536_ok : cell7536.linearCheck = true ∨ cell7536.check = true :=
  Or.inl (by decide +kernel)

def cell7537 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 30, 32], ![42, 54, 90, 366, 390], 6544985/10^8, 218973965/10^8⟩
theorem cell7537_ok : cell7537.linearCheck = true ∨ cell7537.check = true :=
  Or.inr (by decide +kernel)

def cell7538 : QuadraticCell :=
  ⟨48, ![3, 4, 7, 31, 31], ![42, 54, 90, 378, 378], 6544985/10^8, 217913380/10^8⟩
theorem cell7538_ok : cell7538.linearCheck = true ∨ cell7538.check = true :=
  Or.inr (by decide +kernel)

def cell7539 : QuadraticCell :=
  ⟨48, ![3, 4, 10, 34, 36], ![42, 54, 126, 414, 438], 6544985/10^8, 279374549/10^8⟩
theorem cell7539_ok : cell7539.linearCheck = true ∨ cell7539.check = true :=
  Or.inl (by decide +kernel)

def cell7540 : QuadraticCell :=
  ⟨48, ![3, 4, 10, 34, 37], ![42, 54, 126, 414, 450], 6544985/10^8, 292348253/10^8⟩
theorem cell7540_ok : cell7540.linearCheck = true ∨ cell7540.check = true :=
  Or.inl (by decide +kernel)

def cell7541 : QuadraticCell :=
  ⟨48, ![3, 4, 10, 35, 35], ![42, 54, 126, 426, 426], 6544985/10^8, 279267861/10^8⟩
theorem cell7541_ok : cell7541.linearCheck = true ∨ cell7541.check = true :=
  Or.inl (by decide +kernel)

def cell7542 : QuadraticCell :=
  ⟨48, ![3, 4, 10, 35, 36], ![42, 54, 126, 426, 438], 6544985/10^8, 292348253/10^8⟩
theorem cell7542_ok : cell7542.linearCheck = true ∨ cell7542.check = true :=
  Or.inl (by decide +kernel)

def cell7543 : QuadraticCell :=
  ⟨48, ![3, 4, 10, 35, 37], ![42, 54, 126, 426, 450], 6544985/10^8, 305311987/10^8⟩
theorem cell7543_ok : cell7543.linearCheck = true ∨ cell7543.check = true :=
  Or.inl (by decide +kernel)

def cell7544 : QuadraticCell :=
  ⟨48, ![3, 4, 11, 32, 34], ![42, 54, 138, 390, 414], 6544985/10^8, 215959591/10^8⟩
theorem cell7544_ok : cell7544.linearCheck = true ∨ cell7544.check = true :=
  Or.inr (by decide +kernel)

def cell7545 : QuadraticCell :=
  ⟨48, ![3, 4, 11, 34, 37], ![42, 54, 138, 414, 450], 6544985/10^8, 279395416/10^8⟩
theorem cell7545_ok : cell7545.linearCheck = true ∨ cell7545.check = true :=
  Or.inl (by decide +kernel)

def cell7546 : QuadraticCell :=
  ⟨48, ![3, 4, 11, 35, 36], ![42, 54, 138, 426, 438], 6544985/10^8, 279374549/10^8⟩
theorem cell7546_ok : cell7546.linearCheck = true ∨ cell7546.check = true :=
  Or.inl (by decide +kernel)

def cell7547 : QuadraticCell :=
  ⟨48, ![3, 4, 11, 35, 37], ![42, 54, 138, 426, 450], 6544985/10^8, 292348253/10^8⟩
theorem cell7547_ok : cell7547.linearCheck = true ∨ cell7547.check = true :=
  Or.inl (by decide +kernel)

def cell7548 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 32, 34], ![42, 54, 150, 390, 414], 6544985/10^8, 202899786/10^8⟩
theorem cell7548_ok : cell7548.linearCheck = true ∨ cell7548.check = true :=
  Or.inl (by decide +kernel)

def cell7549 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 32, 35], ![42, 54, 150, 390, 426], 6544985/10^8, 215761201/10^8⟩
theorem cell7549_ok : cell7549.linearCheck = true ∨ cell7549.check = true :=
  Or.inr (by decide +kernel)

def cell7550 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 33, 34], ![42, 54, 150, 402, 414], 6544985/10^8, 214748639/10^8⟩
theorem cell7550_ok : cell7550.linearCheck = true ∨ cell7550.check = true :=
  Or.inr (by decide +kernel)

def cell7551 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 34, 38], ![42, 54, 150, 414, 462], 6544985/10^8, 279011720/10^8⟩
theorem cell7551_ok : cell7551.linearCheck = true ∨ cell7551.check = true :=
  Or.inl (by decide +kernel)

def cell7552 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 34, 39], ![42, 54, 150, 414, 474], 6544985/10^8, 291253136/10^8⟩
theorem cell7552_ok : cell7552.linearCheck = true ∨ cell7552.check = true :=
  Or.inl (by decide +kernel)

def cell7553 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 35, 37], ![42, 54, 150, 426, 450], 6544985/10^8, 279267861/10^8⟩
theorem cell7553_ok : cell7553.linearCheck = true ∨ cell7553.check = true :=
  Or.inl (by decide +kernel)

def cell7554 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 35, 38], ![42, 54, 150, 426, 462], 6544985/10^8, 291941982/10^8⟩
theorem cell7554_ok : cell7554.linearCheck = true ∨ cell7554.check = true :=
  Or.inl (by decide +kernel)

def cell7555 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 35, 39], ![42, 54, 150, 426, 474], 6544985/10^8, 304150176/10^8⟩
theorem cell7555_ok : cell7555.linearCheck = true ∨ cell7555.check = true :=
  Or.inl (by decide +kernel)

def cell7556 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 36, 36], ![42, 54, 150, 438, 438], 6544985/10^8, 279374549/10^8⟩
theorem cell7556_ok : cell7556.linearCheck = true ∨ cell7556.check = true :=
  Or.inl (by decide +kernel)

def cell7557 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 36, 37], ![42, 54, 150, 438, 450], 6544985/10^8, 292348253/10^8⟩
theorem cell7557_ok : cell7557.linearCheck = true ∨ cell7557.check = true :=
  Or.inl (by decide +kernel)

def cell7558 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 36, 38], ![42, 54, 150, 438, 462], 6544985/10^8, 305020703/10^8⟩
theorem cell7558_ok : cell7558.linearCheck = true ∨ cell7558.check = true :=
  Or.inl (by decide +kernel)

def cell7559 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 36, 39], ![42, 54, 150, 438, 474], 6544985/10^8, 317223887/10^8⟩
theorem cell7559_ok : cell7559.linearCheck = true ∨ cell7559.check = true :=
  Or.inl (by decide +kernel)

def cell7560 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 37, 37], ![42, 54, 150, 450, 450], 6544985/10^8, 305331082/10^8⟩
theorem cell7560_ok : cell7560.linearCheck = true ∨ cell7560.check = true :=
  Or.inl (by decide +kernel)

def cell7561 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 37, 38], ![42, 54, 150, 450, 462], 6544985/10^8, 318019615/10^8⟩
theorem cell7561_ok : cell7561.linearCheck = true ∨ cell7561.check = true :=
  Or.inl (by decide +kernel)

def cell7562 : QuadraticCell :=
  ⟨48, ![3, 4, 12, 37, 39], ![42, 54, 150, 450, 474], 6544985/10^8, 330242919/10^8⟩
theorem cell7562_ok : cell7562.linearCheck = true ∨ cell7562.check = true :=
  Or.inl (by decide +kernel)

def cell7563 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 32, 34], ![42, 54, 162, 390, 414], 6544985/10^8, 189856070/10^8⟩
theorem cell7563_ok : cell7563.linearCheck = true ∨ cell7563.check = true :=
  Or.inl (by decide +kernel)

def cell7564 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 32, 35], ![42, 54, 162, 390, 426], 6544985/10^8, 202729759/10^8⟩
theorem cell7564_ok : cell7564.linearCheck = true ∨ cell7564.check = true :=
  Or.inl (by decide +kernel)

def cell7565 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 33, 34], ![42, 54, 162, 402, 414], 6544985/10^8, 201736520/10^8⟩
theorem cell7565_ok : cell7565.linearCheck = true ∨ cell7565.check = true :=
  Or.inl (by decide +kernel)

def cell7566 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 33, 35], ![42, 54, 162, 402, 426], 6544985/10^8, 214667642/10^8⟩
theorem cell7566_ok : cell7566.linearCheck = true ∨ cell7566.check = true :=
  Or.inr (by decide +kernel)

def cell7567 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 34, 34], ![42, 54, 162, 414, 414], 6544985/10^8, 214313941/10^8⟩
theorem cell7567_ok : cell7567.linearCheck = true ∨ cell7567.check = true :=
  Or.inr (by decide +kernel)

def cell7568 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 34, 39], ![42, 54, 162, 414, 474], 6544985/10^8, 278228371/10^8⟩
theorem cell7568_ok : cell7568.linearCheck = true ∨ cell7568.check = true :=
  Or.inl (by decide +kernel)

def cell7569 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 35, 38], ![42, 54, 162, 426, 462], 6544985/10^8, 278949383/10^8⟩
theorem cell7569_ok : cell7569.linearCheck = true ∨ cell7569.check = true :=
  Or.inl (by decide +kernel)

def cell7570 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 35, 39], ![42, 54, 162, 426, 474], 6544985/10^8, 291134713/10^8⟩
theorem cell7570_ok : cell7570.linearCheck = true ∨ cell7570.check = true :=
  Or.inl (by decide +kernel)

def cell7571 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 36, 37], ![42, 54, 162, 438, 450], 6544985/10^8, 279374549/10^8⟩
theorem cell7571_ok : cell7571.linearCheck = true ∨ cell7571.check = true :=
  Or.inl (by decide +kernel)

def cell7572 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 36, 38], ![42, 54, 162, 438, 462], 6544985/10^8, 292029088/10^8⟩
theorem cell7572_ok : cell7572.linearCheck = true ∨ cell7572.check = true :=
  Or.inl (by decide +kernel)

def cell7573 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 36, 39], ![42, 54, 162, 438, 474], 6544985/10^8, 304210139/10^8⟩
theorem cell7573_ok : cell7573.linearCheck = true ∨ cell7573.check = true :=
  Or.inl (by decide +kernel)

def cell7574 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 37, 37], ![42, 54, 162, 450, 450], 6544985/10^8, 292348253/10^8⟩
theorem cell7574_ok : cell7574.linearCheck = true ∨ cell7574.check = true :=
  Or.inl (by decide +kernel)

def cell7575 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 37, 38], ![42, 54, 162, 450, 462], 6544985/10^8, 305020703/10^8⟩
theorem cell7575_ok : cell7575.linearCheck = true ∨ cell7575.check = true :=
  Or.inl (by decide +kernel)

def cell7576 : QuadraticCell :=
  ⟨48, ![3, 4, 13, 37, 39], ![42, 54, 162, 450, 474], 6544985/10^8, 317223887/10^8⟩
theorem cell7576_ok : cell7576.linearCheck = true ∨ cell7576.check = true :=
  Or.inl (by decide +kernel)

def cell7577 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 14, 38], ![42, 54, 174, 174, 462], 6544985/10^8, 309441205/10^8⟩
theorem cell7577_ok : cell7577.linearCheck = true ∨ cell7577.check = true :=
  Or.inl (by decide +kernel)

def cell7578 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 14, 39], ![42, 54, 174, 174, 474], 6544985/10^8, 322008432/10^8⟩
theorem cell7578_ok : cell7578.linearCheck = true ∨ cell7578.check = true :=
  Or.inl (by decide +kernel)

def cell7579 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 15, 38], ![42, 54, 174, 186, 462], 6544985/10^8, 296918329/10^8⟩
theorem cell7579_ok : cell7579.linearCheck = true ∨ cell7579.check = true :=
  Or.inl (by decide +kernel)

def cell7580 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 15, 39], ![42, 54, 174, 186, 474], 6544985/10^8, 309441205/10^8⟩
theorem cell7580_ok : cell7580.linearCheck = true ∨ cell7580.check = true :=
  Or.inl (by decide +kernel)

def cell7581 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 16, 38], ![42, 54, 174, 198, 462], 6544985/10^8, 284031364/10^8⟩
theorem cell7581_ok : cell7581.linearCheck = true ∨ cell7581.check = true :=
  Or.inl (by decide +kernel)

def cell7582 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 16, 39], ![42, 54, 174, 198, 474], 6544985/10^8, 296526395/10^8⟩
theorem cell7582_ok : cell7582.linearCheck = true ∨ cell7582.check = true :=
  Or.inl (by decide +kernel)

def cell7583 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 17, 38], ![42, 54, 174, 210, 462], 6544985/10^8, 270964801/10^8⟩
theorem cell7583_ok : cell7583.linearCheck = true ∨ cell7583.check = true :=
  Or.inr (by decide +kernel)

def cell7584 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 17, 39], ![42, 54, 174, 210, 474], 6544985/10^8, 283452757/10^8⟩
theorem cell7584_ok : cell7584.linearCheck = true ∨ cell7584.check = true :=
  Or.inl (by decide +kernel)

def cell7585 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 34, 34], ![42, 54, 174, 414, 414], 6544985/10^8, 201679206/10^8⟩
theorem cell7585_ok : cell7585.linearCheck = true ∨ cell7585.check = true :=
  Or.inl (by decide +kernel)

def cell7586 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 34, 35], ![42, 54, 174, 414, 426], 6544985/10^8, 214667642/10^8⟩
theorem cell7586_ok : cell7586.linearCheck = true ∨ cell7586.check = true :=
  Or.inr (by decide +kernel)

def cell7587 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 36, 38], ![42, 54, 174, 438, 462], 6544985/10^8, 279374549/10^8⟩
theorem cell7587_ok : cell7587.linearCheck = true ∨ cell7587.check = true :=
  Or.inl (by decide +kernel)

def cell7588 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 36, 39], ![42, 54, 174, 438, 474], 6544985/10^8, 291502453/10^8⟩
theorem cell7588_ok : cell7588.linearCheck = true ∨ cell7588.check = true :=
  Or.inl (by decide +kernel)

def cell7589 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 36, 40], ![42, 54, 174, 438, 486], 6544985/10^8, 303007685/10^8⟩
theorem cell7589_ok : cell7589.linearCheck = true ∨ cell7589.check = true :=
  Or.inl (by decide +kernel)

def cell7590 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 36, 41], ![42, 54, 174, 438, 498], 6544985/10^8, 313772265/10^8⟩
theorem cell7590_ok : cell7590.linearCheck = true ∨ cell7590.check = true :=
  Or.inl (by decide +kernel)

def cell7591 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 37, 37], ![42, 54, 174, 450, 450], 6544985/10^8, 279713387/10^8⟩
theorem cell7591_ok : cell7591.linearCheck = true ∨ cell7591.check = true :=
  Or.inl (by decide +kernel)

def cell7592 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 37, 38], ![42, 54, 174, 450, 462], 6544985/10^8, 292348253/10^8⟩
theorem cell7592_ok : cell7592.linearCheck = true ∨ cell7592.check = true :=
  Or.inl (by decide +kernel)

def cell7593 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 37, 39], ![42, 54, 174, 450, 474], 6544985/10^8, 304502198/10^8⟩
theorem cell7593_ok : cell7593.linearCheck = true ∨ cell7593.check = true :=
  Or.inl (by decide +kernel)

def cell7594 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 37, 40], ![42, 54, 174, 450, 486], 6544985/10^8, 316034368/10^8⟩
theorem cell7594_ok : cell7594.linearCheck = true ∨ cell7594.check = true :=
  Or.inl (by decide +kernel)

def cell7595 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 37, 41], ![42, 54, 174, 450, 498], 6544985/10^8, 326823282/10^8⟩
theorem cell7595_ok : cell7595.linearCheck = true ∨ cell7595.check = true :=
  Or.inl (by decide +kernel)

def cell7596 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 38, 38], ![42, 54, 174, 462, 462], 6544985/10^8, 305020703/10^8⟩
theorem cell7596_ok : cell7596.linearCheck = true ∨ cell7596.check = true :=
  Or.inl (by decide +kernel)

def cell7597 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 38, 39], ![42, 54, 174, 462, 474], 6544985/10^8, 317223887/10^8⟩
theorem cell7597_ok : cell7597.linearCheck = true ∨ cell7597.check = true :=
  Or.inl (by decide +kernel)

def cell7598 : QuadraticCell :=
  ⟨48, ![3, 4, 14, 39, 39], ![42, 54, 174, 474, 474], 6544985/10^8, 329494408/10^8⟩
theorem cell7598_ok : cell7598.linearCheck = true ∨ cell7598.check = true :=
  Or.inl (by decide +kernel)

def cell7599 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 15, 38], ![42, 54, 186, 186, 462], 6544985/10^8, 284445662/10^8⟩
theorem cell7599_ok : cell7599.linearCheck = true ∨ cell7599.check = true :=
  Or.inl (by decide +kernel)

def cell7600 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 15, 39], ![42, 54, 186, 186, 474], 6544985/10^8, 296918329/10^8⟩
theorem cell7600_ok : cell7600.linearCheck = true ∨ cell7600.check = true :=
  Or.inl (by decide +kernel)

def cell7601 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 16, 38], ![42, 54, 186, 198, 462], 6544985/10^8, 271591484/10^8⟩
theorem cell7601_ok : cell7601.linearCheck = true ∨ cell7601.check = true :=
  Or.inr (by decide +kernel)

def cell7602 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 16, 39], ![42, 54, 186, 198, 474], 6544985/10^8, 284031364/10^8⟩
theorem cell7602_ok : cell7602.linearCheck = true ∨ cell7602.check = true :=
  Or.inl (by decide +kernel)

def cell7603 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 17, 39], ![42, 54, 186, 210, 474], 6544985/10^8, 270964801/10^8⟩
theorem cell7603_ok : cell7603.linearCheck = true ∨ cell7603.check = true :=
  Or.inr (by decide +kernel)

def cell7604 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 34, 34], ![42, 54, 186, 414, 414], 6544985/10^8, 189705086/10^8⟩
theorem cell7604_ok : cell7604.linearCheck = true ∨ cell7604.check = true :=
  Or.inl (by decide +kernel)

def cell7605 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 34, 35], ![42, 54, 186, 414, 426], 6544985/10^8, 202729759/10^8⟩
theorem cell7605_ok : cell7605.linearCheck = true ∨ cell7605.check = true :=
  Or.inl (by decide +kernel)

def cell7606 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 35, 35], ![42, 54, 186, 426, 426], 6544985/10^8, 215761201/10^8⟩
theorem cell7606_ok : cell7606.linearCheck = true ∨ cell7606.check = true :=
  Or.inr (by decide +kernel)

def cell7607 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 36, 39], ![42, 54, 186, 438, 474], 6544985/10^8, 279374549/10^8⟩
theorem cell7607_ok : cell7607.linearCheck = true ∨ cell7607.check = true :=
  Or.inl (by decide +kernel)

def cell7608 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 36, 40], ![42, 54, 186, 438, 486], 6544985/10^8, 290776266/10^8⟩
theorem cell7608_ok : cell7608.linearCheck = true ∨ cell7608.check = true :=
  Or.inl (by decide +kernel)

def cell7609 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 36, 41], ![42, 54, 186, 438, 498], 6544985/10^8, 301429377/10^8⟩
theorem cell7609_ok : cell7609.linearCheck = true ∨ cell7609.check = true :=
  Or.inl (by decide +kernel)

def cell7610 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 37, 38], ![42, 54, 186, 450, 462], 6544985/10^8, 280277754/10^8⟩
theorem cell7610_ok : cell7610.linearCheck = true ∨ cell7610.check = true :=
  Or.inl (by decide +kernel)

def cell7611 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 37, 39], ![42, 54, 186, 450, 474], 6544985/10^8, 292348253/10^8⟩
theorem cell7611_ok : cell7611.linearCheck = true ∨ cell7611.check = true :=
  Or.inl (by decide +kernel)

def cell7612 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 37, 40], ![42, 54, 186, 450, 486], 6544985/10^8, 303783404/10^8⟩
theorem cell7612_ok : cell7612.linearCheck = true ∨ cell7612.check = true :=
  Or.inl (by decide +kernel)

def cell7613 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 37, 41], ![42, 54, 186, 450, 498], 6544985/10^8, 314467085/10^8⟩
theorem cell7613_ok : cell7613.linearCheck = true ∨ cell7613.check = true :=
  Or.inl (by decide +kernel)

def cell7614 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 38, 38], ![42, 54, 186, 462, 462], 6544985/10^8, 292893273/10^8⟩
theorem cell7614_ok : cell7614.linearCheck = true ∨ cell7614.check = true :=
  Or.inl (by decide +kernel)

def cell7615 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 38, 39], ![42, 54, 186, 462, 474], 6544985/10^8, 305020703/10^8⟩
theorem cell7615_ok : cell7615.linearCheck = true ∨ cell7615.check = true :=
  Or.inl (by decide +kernel)

def cell7616 : QuadraticCell :=
  ⟨48, ![3, 4, 15, 39, 39], ![42, 54, 186, 474, 474], 6544985/10^8, 317223887/10^8⟩
theorem cell7616_ok : cell7616.linearCheck = true ∨ cell7616.check = true :=
  Or.inl (by decide +kernel)

def cell7617 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 18, 42], ![42, 54, 198, 222, 510], 6544985/10^8, 284031364/10^8⟩
theorem cell7617_ok : cell7617.linearCheck = true ∨ cell7617.check = true :=
  Or.inl (by decide +kernel)

def cell7618 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 18, 43], ![42, 54, 198, 222, 522], 6544985/10^8, 296819911/10^8⟩
theorem cell7618_ok : cell7618.linearCheck = true ∨ cell7618.check = true :=
  Or.inl (by decide +kernel)

def cell7619 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 18, 44], ![42, 54, 198, 222, 534], 6544985/10^8, 309191115/10^8⟩
theorem cell7619_ok : cell7619.linearCheck = true ∨ cell7619.check = true :=
  Or.inl (by decide +kernel)

def cell7620 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 19, 42], ![42, 54, 198, 234, 510], 6544985/10^8, 271270672/10^8⟩
theorem cell7620_ok : cell7620.linearCheck = true ∨ cell7620.check = true :=
  Or.inr (by decide +kernel)

def cell7621 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 19, 43], ![42, 54, 198, 234, 522], 6544985/10^8, 284031364/10^8⟩
theorem cell7621_ok : cell7621.linearCheck = true ∨ cell7621.check = true :=
  Or.inl (by decide +kernel)

def cell7622 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 19, 44], ![42, 54, 198, 234, 534], 6544985/10^8, 296364005/10^8⟩
theorem cell7622_ok : cell7622.linearCheck = true ∨ cell7622.check = true :=
  Or.inl (by decide +kernel)

def cell7623 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 20, 44], ![42, 54, 198, 246, 534], 6544985/10^8, 284031364/10^8⟩
theorem cell7623_ok : cell7623.linearCheck = true ∨ cell7623.check = true :=
  Or.inl (by decide +kernel)

def cell7624 : QuadraticCell :=
  ⟨48, ![3, 4, 16, 21, 44], ![42, 54, 198, 258, 534], 6544985/10^8, 272485218/10^8⟩
theorem cell7624_ok : cell7624.linearCheck = true ∨ cell7624.check = true :=
  Or.inr (by decide +kernel)

def cell7625 : QuadraticCell :=
  ⟨48, ![3, 4, 17, 18, 43], ![42, 54, 210, 222, 522], 6544985/10^8, 283759796/10^8⟩
theorem cell7625_ok : cell7625.linearCheck = true ∨ cell7625.check = true :=
  Or.inl (by decide +kernel)

def cell7626 : QuadraticCell :=
  ⟨48, ![3, 4, 17, 18, 44], ![42, 54, 210, 222, 534], 6544985/10^8, 296142788/10^8⟩
theorem cell7626_ok : cell7626.linearCheck = true ∨ cell7626.check = true :=
  Or.inl (by decide +kernel)

def cell7627 : QuadraticCell :=
  ⟨48, ![3, 4, 17, 19, 43], ![42, 54, 210, 234, 522], 6544985/10^8, 270964801/10^8⟩
theorem cell7627_ok : cell7627.linearCheck = true ∨ cell7627.check = true :=
  Or.inr (by decide +kernel)

def cell7628 : QuadraticCell :=
  ⟨48, ![3, 4, 17, 19, 44], ![42, 54, 210, 234, 534], 6544985/10^8, 283308267/10^8⟩
theorem cell7628_ok : cell7628.linearCheck = true ∨ cell7628.check = true :=
  Or.inl (by decide +kernel)

def cell7629 : QuadraticCell :=
  ⟨48, ![3, 4, 17, 20, 44], ![42, 54, 210, 246, 534], 6544985/10^8, 270964801/10^8⟩
theorem cell7629_ok : cell7629.linearCheck = true ∨ cell7629.check = true :=
  Or.inr (by decide +kernel)

def cell7630 : QuadraticCell :=
  ⟨48, ![3, 4, 18, 18, 44], ![42, 54, 222, 222, 534], 6544985/10^8, 283086035/10^8⟩
theorem cell7630_ok : cell7630.linearCheck = true ∨ cell7630.check = true :=
  Or.inl (by decide +kernel)

def cell7631 : QuadraticCell :=
  ⟨48, ![3, 4, 20, 21, 44], ![42, 54, 246, 258, 534], 6544985/10^8, 221674937/10^8⟩
theorem cell7631_ok : cell7631.linearCheck = true ∨ cell7631.check = true :=
  Or.inr (by decide +kernel)

def cell7632 : QuadraticCell :=
  ⟨48, ![3, 4, 20, 22, 44], ![42, 54, 246, 270, 534], 6544985/10^8, 211591201/10^8⟩
theorem cell7632_ok : cell7632.linearCheck = true ∨ cell7632.check = true :=
  Or.inl (by decide +kernel)

def cell7633 : QuadraticCell :=
  ⟨48, ![3, 4, 20, 23, 44], ![42, 54, 246, 282, 534], 6544985/10^8, 203103400/10^8⟩
theorem cell7633_ok : cell7633.linearCheck = true ∨ cell7633.check = true :=
  Or.inl (by decide +kernel)

def cell7634 : QuadraticCell :=
  ⟨48, ![3, 4, 21, 21, 44], ![42, 54, 258, 258, 534], 6544985/10^8, 210567566/10^8⟩
theorem cell7634_ok : cell7634.linearCheck = true ∨ cell7634.check = true :=
  Or.inl (by decide +kernel)

def cell7635 : QuadraticCell :=
  ⟨48, ![3, 4, 21, 22, 44], ![42, 54, 258, 270, 534], 6544985/10^8, 200771104/10^8⟩
theorem cell7635_ok : cell7635.linearCheck = true ∨ cell7635.check = true :=
  Or.inl (by decide +kernel)

def cell7636 : QuadraticCell :=
  ⟨48, ![3, 4, 21, 23, 44], ![42, 54, 258, 282, 534], 6544985/10^8, 192664829/10^8⟩
theorem cell7636_ok : cell7636.linearCheck = true ∨ cell7636.check = true :=
  Or.inl (by decide +kernel)

def cell7637 : QuadraticCell :=
  ⟨48, ![3, 4, 28, 28, 44], ![42, 54, 342, 342, 534], 6544985/10^8, 203940798/10^8⟩
theorem cell7637_ok : cell7637.linearCheck = true ∨ cell7637.check = true :=
  Or.inl (by decide +kernel)

def cell7638 : QuadraticCell :=
  ⟨48, ![3, 4, 28, 29, 44], ![42, 54, 342, 354, 534], 6544985/10^8, 214572032/10^8⟩
theorem cell7638_ok : cell7638.linearCheck = true ∨ cell7638.check = true :=
  Or.inr (by decide +kernel)

def cell7639 : QuadraticCell :=
  ⟨48, ![3, 5, 5, 20, 20], ![42, 66, 66, 246, 246], 6544985/10^8, 309528738/10^8⟩
theorem cell7639_ok : cell7639.linearCheck = true ∨ cell7639.check = true :=
  Or.inl (by decide +kernel)

def cell7640 : QuadraticCell :=
  ⟨48, ![3, 5, 5, 20, 21], ![42, 66, 66, 246, 258], 6544985/10^8, 296607855/10^8⟩
theorem cell7640_ok : cell7640.linearCheck = true ∨ cell7640.check = true :=
  Or.inl (by decide +kernel)

def cell7641 : QuadraticCell :=
  ⟨48, ![3, 5, 5, 20, 22], ![42, 66, 66, 246, 270], 6544985/10^8, 284100945/10^8⟩
theorem cell7641_ok : cell7641.linearCheck = true ∨ cell7641.check = true :=
  Or.inl (by decide +kernel)

def cell7642 : QuadraticCell :=
  ⟨48, ![3, 5, 5, 20, 23], ![42, 66, 66, 246, 282], 6544985/10^8, 272293396/10^8⟩
theorem cell7642_ok : cell7642.linearCheck = true ∨ cell7642.check = true :=
  Or.inr (by decide +kernel)

def cell7643 : QuadraticCell :=
  ⟨48, ![3, 5, 5, 21, 21], ![42, 66, 66, 258, 258], 6544985/10^8, 283701613/10^8⟩
theorem cell7643_ok : cell7643.linearCheck = true ∨ cell7643.check = true :=
  Or.inl (by decide +kernel)

def cell7644 : QuadraticCell :=
  ⟨48, ![3, 5, 5, 21, 22], ![42, 66, 66, 258, 270], 6544985/10^8, 271225018/10^8⟩
theorem cell7644_ok : cell7644.linearCheck = true ∨ cell7644.check = true :=
  Or.inr (by decide +kernel)

def cell7645 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 20, 20], ![42, 66, 78, 246, 246], 6544985/10^8, 312890886/10^8⟩
theorem cell7645_ok : cell7645.linearCheck = true ∨ cell7645.check = true :=
  Or.inl (by decide +kernel)

def cell7646 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 20, 21], ![42, 66, 78, 246, 258], 6544985/10^8, 299896533/10^8⟩
theorem cell7646_ok : cell7646.linearCheck = true ∨ cell7646.check = true :=
  Or.inl (by decide +kernel)

def cell7647 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 20, 22], ![42, 66, 78, 246, 270], 6544985/10^8, 287235017/10^8⟩
theorem cell7647_ok : cell7647.linearCheck = true ∨ cell7647.check = true :=
  Or.inl (by decide +kernel)

def cell7648 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 20, 23], ![42, 66, 78, 246, 282], 6544985/10^8, 275183538/10^8⟩
theorem cell7648_ok : cell7648.linearCheck = true ∨ cell7648.check = true :=
  Or.inr (by decide +kernel)

def cell7649 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 21, 21], ![42, 66, 78, 258, 258], 6544985/10^8, 286910019/10^8⟩
theorem cell7649_ok : cell7649.linearCheck = true ∨ cell7649.check = true :=
  Or.inl (by decide +kernel)

def cell7650 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 21, 22], ![42, 66, 78, 258, 270], 6544985/10^8, 274267501/10^8⟩
theorem cell7650_ok : cell7650.linearCheck = true ∨ cell7650.check = true :=
  Or.inr (by decide +kernel)

def cell7651 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 23, 25], ![42, 66, 78, 282, 306], 6544985/10^8, 217687485/10^8⟩
theorem cell7651_ok : cell7651.linearCheck = true ∨ cell7651.check = true :=
  Or.inr (by decide +kernel)

def cell7652 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 30, 30], ![42, 66, 78, 366, 366], 6544985/10^8, 201988523/10^8⟩
theorem cell7652_ok : cell7652.linearCheck = true ∨ cell7652.check = true :=
  Or.inl (by decide +kernel)

def cell7653 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 30, 31], ![42, 66, 78, 366, 378], 6544985/10^8, 211050559/10^8⟩
theorem cell7653_ok : cell7653.linearCheck = true ∨ cell7653.check = true :=
  Or.inl (by decide +kernel)

def cell7654 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 30, 32], ![42, 66, 78, 366, 390], 6544985/10^8, 221590470/10^8⟩
theorem cell7654_ok : cell7654.linearCheck = true ∨ cell7654.check = true :=
  Or.inr (by decide +kernel)

def cell7655 : QuadraticCell :=
  ⟨48, ![3, 5, 6, 31, 31], ![42, 66, 78, 378, 378], 6544985/10^8, 220516484/10^8⟩
theorem cell7655_ok : cell7655.linearCheck = true ∨ cell7655.check = true :=
  Or.inr (by decide +kernel)

def cell7656 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 20, 20], ![42, 66, 90, 246, 246], 6544985/10^8, 315102278/10^8⟩
theorem cell7656_ok : cell7656.linearCheck = true ∨ cell7656.check = true :=
  Or.inl (by decide +kernel)

def cell7657 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 20, 21], ![42, 66, 90, 246, 258], 6544985/10^8, 302056451/10^8⟩
theorem cell7657_ok : cell7657.linearCheck = true ∨ cell7657.check = true :=
  Or.inl (by decide +kernel)

def cell7658 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 20, 22], ![42, 66, 90, 246, 270], 6544985/10^8, 289263147/10^8⟩
theorem cell7658_ok : cell7658.linearCheck = true ∨ cell7658.check = true :=
  Or.inl (by decide +kernel)

def cell7659 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 20, 23], ![42, 66, 90, 246, 282], 6544985/10^8, 276991137/10^8⟩
theorem cell7659_ok : cell7659.linearCheck = true ∨ cell7659.check = true :=
  Or.inr (by decide +kernel)

def cell7660 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 21, 21], ![42, 66, 90, 258, 258], 6544985/10^8, 289013770/10^8⟩
theorem cell7660_ok : cell7660.linearCheck = true ∨ cell7660.check = true :=
  Or.inl (by decide +kernel)

def cell7661 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 21, 22], ![42, 66, 90, 258, 270], 6544985/10^8, 276230530/10^8⟩
theorem cell7661_ok : cell7661.linearCheck = true ∨ cell7661.check = true :=
  Or.inr (by decide +kernel)

def cell7662 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 23, 25], ![42, 66, 90, 282, 306], 6544985/10^8, 218048219/10^8⟩
theorem cell7662_ok : cell7662.linearCheck = true ∨ cell7662.check = true :=
  Or.inr (by decide +kernel)

def cell7663 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 30, 30], ![42, 66, 90, 366, 366], 6544985/10^8, 193387160/10^8⟩
theorem cell7663_ok : cell7663.linearCheck = true ∨ cell7663.check = true :=
  Or.inl (by decide +kernel)

def cell7664 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 30, 31], ![42, 66, 90, 366, 378], 6544985/10^8, 201988523/10^8⟩
theorem cell7664_ok : cell7664.linearCheck = true ∨ cell7664.check = true :=
  Or.inl (by decide +kernel)

def cell7665 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 30, 32], ![42, 66, 90, 366, 390], 6544985/10^8, 212179366/10^8⟩
theorem cell7665_ok : cell7665.linearCheck = true ∨ cell7665.check = true :=
  Or.inl (by decide +kernel)

def cell7666 : QuadraticCell :=
  ⟨48, ![3, 5, 7, 31, 31], ![42, 66, 90, 378, 378], 6544985/10^8, 211050559/10^8⟩
theorem cell7666_ok : cell7666.linearCheck = true ∨ cell7666.check = true :=
  Or.inl (by decide +kernel)

def cell7667 : QuadraticCell :=
  ⟨48, ![3, 5, 10, 34, 37], ![42, 66, 126, 414, 450], 6544985/10^8, 284636950/10^8⟩
theorem cell7667_ok : cell7667.linearCheck = true ∨ cell7667.check = true :=
  Or.inl (by decide +kernel)

def cell7668 : QuadraticCell :=
  ⟨48, ![3, 5, 10, 35, 36], ![42, 66, 126, 426, 438], 6544985/10^8, 284512425/10^8⟩
theorem cell7668_ok : cell7668.linearCheck = true ∨ cell7668.check = true :=
  Or.inl (by decide +kernel)

def cell7669 : QuadraticCell :=
  ⟨48, ![3, 5, 10, 35, 37], ![42, 66, 126, 426, 450], 6544985/10^8, 297530041/10^8⟩
theorem cell7669_ok : cell7669.linearCheck = true ∨ cell7669.check = true :=
  Or.inl (by decide +kernel)

def cell7670 : QuadraticCell :=
  ⟨48, ![3, 5, 11, 32, 34], ![42, 66, 138, 390, 414], 6544985/10^8, 208855121/10^8⟩
theorem cell7670_ok : cell7670.linearCheck = true ∨ cell7670.check = true :=
  Or.inl (by decide +kernel)

def cell7671 : QuadraticCell :=
  ⟨48, ![3, 5, 11, 35, 37], ![42, 66, 138, 426, 450], 6544985/10^8, 284636950/10^8⟩
theorem cell7671_ok : cell7671.linearCheck = true ∨ cell7671.check = true :=
  Or.inl (by decide +kernel)

def cell7672 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 32, 34], ![42, 66, 150, 390, 414], 6544985/10^8, 195853418/10^8⟩
theorem cell7672_ok : cell7672.linearCheck = true ∨ cell7672.check = true :=
  Or.inl (by decide +kernel)

def cell7673 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 32, 35], ![42, 66, 150, 390, 426], 6544985/10^8, 208569313/10^8⟩
theorem cell7673_ok : cell7673.linearCheck = true ∨ cell7673.check = true :=
  Or.inl (by decide +kernel)

def cell7674 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 33, 34], ![42, 66, 150, 402, 414], 6544985/10^8, 207390592/10^8⟩
theorem cell7674_ok : cell7674.linearCheck = true ∨ cell7674.check = true :=
  Or.inl (by decide +kernel)

def cell7675 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 34, 39], ![42, 66, 150, 414, 474], 6544985/10^8, 283918744/10^8⟩
theorem cell7675_ok : cell7675.linearCheck = true ∨ cell7675.check = true :=
  Or.inl (by decide +kernel)

def cell7676 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 35, 38], ![42, 66, 150, 426, 462], 6544985/10^8, 284355725/10^8⟩
theorem cell7676_ok : cell7676.linearCheck = true ∨ cell7676.check = true :=
  Or.inl (by decide +kernel)

def cell7677 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 35, 39], ![42, 66, 150, 426, 474], 6544985/10^8, 296726840/10^8⟩
theorem cell7677_ok : cell7677.linearCheck = true ∨ cell7677.check = true :=
  Or.inl (by decide +kernel)

def cell7678 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 36, 37], ![42, 66, 150, 438, 450], 6544985/10^8, 284636950/10^8⟩
theorem cell7678_ok : cell7678.linearCheck = true ∨ cell7678.check = true :=
  Or.inl (by decide +kernel)

def cell7679 : QuadraticCell :=
  ⟨48, ![3, 5, 12, 36, 38], ![42, 66, 150, 438, 462], 6544985/10^8, 297417829/10^8⟩
theorem cell7679_ok : cell7679.linearCheck = true ∨ cell7679.check = true :=
  Or.inl (by decide +kernel)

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
end Profiles48_7296_7680
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_7296_7680.all_physical
