module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_8448_8832

def cell8448 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 32, 39], ![42, 258, 390, 390, 474], 6544985/10^8, 199264092/10^8⟩
theorem cell8448_ok : cell8448.linearCheck = true ∨ cell8448.check = true :=
  Or.inl (by decide +kernel)

def cell8449 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 32, 40], ![42, 258, 390, 390, 486], 6544985/10^8, 196231864/10^8⟩
theorem cell8449_ok : cell8449.linearCheck = true ∨ cell8449.check = true :=
  Or.inl (by decide +kernel)

def cell8450 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 32, 41], ![42, 258, 390, 390, 498], 6544985/10^8, 192359584/10^8⟩
theorem cell8450_ok : cell8450.linearCheck = true ∨ cell8450.check = true :=
  Or.inl (by decide +kernel)

def cell8451 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 33, 38], ![42, 258, 390, 402, 462], 6544985/10^8, 208960789/10^8⟩
theorem cell8451_ok : cell8451.linearCheck = true ∨ cell8451.check = true :=
  Or.inl (by decide +kernel)

def cell8452 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 33, 39], ![42, 258, 390, 402, 474], 6544985/10^8, 207444871/10^8⟩
theorem cell8452_ok : cell8452.linearCheck = true ∨ cell8452.check = true :=
  Or.inl (by decide +kernel)

def cell8453 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 33, 40], ![42, 258, 390, 402, 486], 6544985/10^8, 205042586/10^8⟩
theorem cell8453_ok : cell8453.linearCheck = true ∨ cell8453.check = true :=
  Or.inl (by decide +kernel)

def cell8454 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 33, 41], ![42, 258, 390, 402, 498], 6544985/10^8, 201764293/10^8⟩
theorem cell8454_ok : cell8454.linearCheck = true ∨ cell8454.check = true :=
  Or.inl (by decide +kernel)

def cell8455 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 34, 40], ![42, 258, 390, 414, 486], 6544985/10^8, 213031347/10^8⟩
theorem cell8455_ok : cell8455.linearCheck = true ∨ cell8455.check = true :=
  Or.inr (by decide +kernel)

def cell8456 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 34, 41], ![42, 258, 390, 414, 498], 6544985/10^8, 210373582/10^8⟩
theorem cell8456_ok : cell8456.linearCheck = true ∨ cell8456.check = true :=
  Or.inl (by decide +kernel)

def cell8457 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 35, 40], ![42, 258, 390, 426, 486], 6544985/10^8, 220157842/10^8⟩
theorem cell8457_ok : cell8457.linearCheck = true ∨ cell8457.check = true :=
  Or.inr (by decide +kernel)

def cell8458 : QuadraticCell :=
  ⟨48, ![3, 21, 32, 35, 41], ![42, 258, 390, 426, 498], 6544985/10^8, 218142477/10^8⟩
theorem cell8458_ok : cell8458.linearCheck = true ∨ cell8458.check = true :=
  Or.inr (by decide +kernel)

def cell8459 : QuadraticCell :=
  ⟨48, ![3, 21, 33, 33, 38], ![42, 258, 402, 402, 462], 6544985/10^8, 217006998/10^8⟩
theorem cell8459_ok : cell8459.linearCheck = true ∨ cell8459.check = true :=
  Or.inr (by decide +kernel)

def cell8460 : QuadraticCell :=
  ⟨48, ![3, 21, 33, 33, 39], ![42, 258, 402, 402, 474], 6544985/10^8, 216108251/10^8⟩
theorem cell8460_ok : cell8460.linearCheck = true ∨ cell8460.check = true :=
  Or.inr (by decide +kernel)

def cell8461 : QuadraticCell :=
  ⟨48, ![3, 21, 33, 33, 40], ![42, 258, 402, 402, 486], 6544985/10^8, 214289956/10^8⟩
theorem cell8461_ok : cell8461.linearCheck = true ∨ cell8461.check = true :=
  Or.inr (by decide +kernel)

def cell8462 : QuadraticCell :=
  ⟨48, ![3, 21, 33, 33, 41], ![42, 258, 402, 402, 498], 6544985/10^8, 211560053/10^8⟩
theorem cell8462_ok : cell8462.linearCheck = true ∨ cell8462.check = true :=
  Or.inl (by decide +kernel)

def cell8463 : QuadraticCell :=
  ⟨48, ![3, 21, 33, 34, 41], ![42, 258, 402, 414, 498], 6544985/10^8, 220556451/10^8⟩
theorem cell8463_ok : cell8463.linearCheck = true ∨ cell8463.check = true :=
  Or.inr (by decide +kernel)

def cell8464 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 30, 36], ![42, 270, 366, 366, 438], 6544985/10^8, 189441160/10^8⟩
theorem cell8464_ok : cell8464.linearCheck = true ∨ cell8464.check = true :=
  Or.inl (by decide +kernel)

def cell8465 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 30, 37], ![42, 270, 366, 366, 450], 6544985/10^8, 185870608/10^8⟩
theorem cell8465_ok : cell8465.linearCheck = true ∨ cell8465.check = true :=
  Or.inl (by decide +kernel)

def cell8466 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 30, 38], ![42, 270, 366, 366, 462], 6544985/10^8, 181504640/10^8⟩
theorem cell8466_ok : cell8466.linearCheck = true ∨ cell8466.check = true :=
  Or.inl (by decide +kernel)

def cell8467 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 30, 39], ![42, 270, 366, 366, 474], 6544985/10^8, 176361990/10^8⟩
theorem cell8467_ok : cell8467.linearCheck = true ∨ cell8467.check = true :=
  Or.inl (by decide +kernel)

def cell8468 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 31, 36], ![42, 270, 366, 378, 438], 6544985/10^8, 195775494/10^8⟩
theorem cell8468_ok : cell8468.linearCheck = true ∨ cell8468.check = true :=
  Or.inl (by decide +kernel)

def cell8469 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 31, 37], ![42, 270, 366, 378, 450], 6544985/10^8, 192950641/10^8⟩
theorem cell8469_ok : cell8469.linearCheck = true ∨ cell8469.check = true :=
  Or.inl (by decide +kernel)

def cell8470 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 31, 38], ![42, 270, 366, 378, 462], 6544985/10^8, 189299559/10^8⟩
theorem cell8470_ok : cell8470.linearCheck = true ∨ cell8470.check = true :=
  Or.inl (by decide +kernel)

def cell8471 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 31, 39], ![42, 270, 366, 378, 474], 6544985/10^8, 184837882/10^8⟩
theorem cell8471_ok : cell8471.linearCheck = true ∨ cell8471.check = true :=
  Or.inl (by decide +kernel)

def cell8472 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 32, 36], ![42, 270, 366, 390, 438], 6544985/10^8, 201278139/10^8⟩
theorem cell8472_ok : cell8472.linearCheck = true ∨ cell8472.check = true :=
  Or.inl (by decide +kernel)

def cell8473 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 32, 37], ![42, 270, 366, 390, 450], 6544985/10^8, 199214168/10^8⟩
theorem cell8473_ok : cell8473.linearCheck = true ∨ cell8473.check = true :=
  Or.inl (by decide +kernel)

def cell8474 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 32, 38], ![42, 270, 366, 390, 462], 6544985/10^8, 196297309/10^8⟩
theorem cell8474_ok : cell8474.linearCheck = true ∨ cell8474.check = true :=
  Or.inl (by decide +kernel)

def cell8475 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 32, 39], ![42, 270, 366, 390, 474], 6544985/10^8, 192540061/10^8⟩
theorem cell8475_ok : cell8475.linearCheck = true ∨ cell8475.check = true :=
  Or.inl (by decide +kernel)

def cell8476 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 33, 36], ![42, 270, 366, 402, 438], 6544985/10^8, 205924998/10^8⟩
theorem cell8476_ok : cell8476.linearCheck = true ∨ cell8476.check = true :=
  Or.inl (by decide +kernel)

def cell8477 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 33, 37], ![42, 270, 366, 402, 450], 6544985/10^8, 204633475/10^8⟩
theorem cell8477_ok : cell8477.linearCheck = true ∨ cell8477.check = true :=
  Or.inl (by decide +kernel)

def cell8478 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 33, 38], ![42, 270, 366, 402, 462], 6544985/10^8, 202466535/10^8⟩
theorem cell8478_ok : cell8478.linearCheck = true ∨ cell8478.check = true :=
  Or.inl (by decide +kernel)

def cell8479 : QuadraticCell :=
  ⟨48, ![3, 22, 30, 33, 39], ![42, 270, 366, 402, 474], 6544985/10^8, 199433485/10^8⟩
theorem cell8479_ok : cell8479.linearCheck = true ∨ cell8479.check = true :=
  Or.inl (by decide +kernel)

def cell8480 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 31, 36], ![42, 270, 378, 378, 438], 6544985/10^8, 202756852/10^8⟩
theorem cell8480_ok : cell8480.linearCheck = true ∨ cell8480.check = true :=
  Or.inl (by decide +kernel)

def cell8481 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 31, 37], ![42, 270, 378, 378, 450], 6544985/10^8, 200634550/10^8⟩
theorem cell8481_ok : cell8481.linearCheck = true ∨ cell8481.check = true :=
  Or.inl (by decide +kernel)

def cell8482 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 31, 38], ![42, 270, 378, 378, 462], 6544985/10^8, 197653528/10^8⟩
theorem cell8482_ok : cell8482.linearCheck = true ∨ cell8482.check = true :=
  Or.inl (by decide +kernel)

def cell8483 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 31, 39], ![42, 270, 378, 378, 474], 6544985/10^8, 193826571/10^8⟩
theorem cell8483_ok : cell8483.linearCheck = true ∨ cell8483.check = true :=
  Or.inl (by decide +kernel)

def cell8484 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 32, 36], ![42, 270, 378, 390, 438], 6544985/10^8, 208888640/10^8⟩
theorem cell8484_ok : cell8484.linearCheck = true ∨ cell8484.check = true :=
  Or.inl (by decide +kernel)

def cell8485 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 32, 37], ![42, 270, 378, 390, 450], 6544985/10^8, 207484542/10^8⟩
theorem cell8485_ok : cell8485.linearCheck = true ∨ cell8485.check = true :=
  Or.inl (by decide +kernel)

def cell8486 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 32, 38], ![42, 270, 378, 390, 462], 6544985/10^8, 205193825/10^8⟩
theorem cell8486_ok : cell8486.linearCheck = true ∨ cell8486.check = true :=
  Or.inl (by decide +kernel)

def cell8487 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 32, 39], ![42, 270, 378, 390, 474], 6544985/10^8, 202026359/10^8⟩
theorem cell8487_ok : cell8487.linearCheck = true ∨ cell8487.check = true :=
  Or.inl (by decide +kernel)

def cell8488 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 33, 36], ![42, 270, 378, 402, 438], 6544985/10^8, 214143000/10^8⟩
theorem cell8488_ok : cell8488.linearCheck = true ∨ cell8488.check = true :=
  Or.inr (by decide +kernel)

def cell8489 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 33, 37], ![42, 270, 378, 402, 450], 6544985/10^8, 213468861/10^8⟩
theorem cell8489_ok : cell8489.linearCheck = true ∨ cell8489.check = true :=
  Or.inr (by decide +kernel)

def cell8490 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 33, 38], ![42, 270, 378, 402, 462], 6544985/10^8, 211884674/10^8⟩
theorem cell8490_ok : cell8490.linearCheck = true ∨ cell8490.check = true :=
  Or.inl (by decide +kernel)

def cell8491 : QuadraticCell :=
  ⟨48, ![3, 22, 31, 33, 39], ![42, 270, 378, 402, 474], 6544985/10^8, 209397313/10^8⟩
theorem cell8491_ok : cell8491.linearCheck = true ∨ cell8491.check = true :=
  Or.inl (by decide +kernel)

def cell8492 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 32, 38], ![42, 270, 390, 390, 462], 6544985/10^8, 213270485/10^8⟩
theorem cell8492_ok : cell8492.linearCheck = true ∨ cell8492.check = true :=
  Or.inr (by decide +kernel)

def cell8493 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 32, 39], ![42, 270, 390, 390, 474], 6544985/10^8, 210719637/10^8⟩
theorem cell8493_ok : cell8493.linearCheck = true ∨ cell8493.check = true :=
  Or.inl (by decide +kernel)

def cell8494 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 32, 40], ![42, 270, 390, 390, 486], 6544985/10^8, 207271696/10^8⟩
theorem cell8494_ok : cell8494.linearCheck = true ∨ cell8494.check = true :=
  Or.inl (by decide +kernel)

def cell8495 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 32, 41], ![42, 270, 390, 390, 498], 6544985/10^8, 202941694/10^8⟩
theorem cell8495_ok : cell8495.linearCheck = true ∨ cell8495.check = true :=
  Or.inl (by decide +kernel)

def cell8496 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 33, 38], ![42, 270, 390, 402, 462], 6544985/10^8, 220486251/10^8⟩
theorem cell8496_ok : cell8496.linearCheck = true ∨ cell8496.check = true :=
  Or.inr (by decide +kernel)

def cell8497 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 33, 39], ![42, 270, 390, 402, 474], 6544985/10^8, 218574080/10^8⟩
theorem cell8497_ok : cell8497.linearCheck = true ∨ cell8497.check = true :=
  Or.inr (by decide +kernel)

def cell8498 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 33, 40], ![42, 270, 390, 402, 486], 6544985/10^8, 215735348/10^8⟩
theorem cell8498_ok : cell8498.linearCheck = true ∨ cell8498.check = true :=
  Or.inr (by decide +kernel)

def cell8499 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 33, 41], ![42, 270, 390, 402, 498], 6544985/10^8, 211982589/10^8⟩
theorem cell8499_ok : cell8499.linearCheck = true ∨ cell8499.check = true :=
  Or.inl (by decide +kernel)

def cell8500 : QuadraticCell :=
  ⟨48, ![3, 22, 32, 34, 41], ![42, 270, 390, 414, 498], 6544985/10^8, 220192716/10^8⟩
theorem cell8500_ok : cell8500.linearCheck = true ∨ cell8500.check = true :=
  Or.inr (by decide +kernel)

def cell8501 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 30, 36], ![42, 282, 366, 366, 438], 6544985/10^8, 202507662/10^8⟩
theorem cell8501_ok : cell8501.linearCheck = true ∨ cell8501.check = true :=
  Or.inl (by decide +kernel)

def cell8502 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 30, 37], ![42, 282, 366, 366, 450], 6544985/10^8, 198949023/10^8⟩
theorem cell8502_ok : cell8502.linearCheck = true ∨ cell8502.check = true :=
  Or.inl (by decide +kernel)

def cell8503 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 30, 38], ![42, 282, 366, 366, 462], 6544985/10^8, 194539993/10^8⟩
theorem cell8503_ok : cell8503.linearCheck = true ∨ cell8503.check = true :=
  Or.inl (by decide +kernel)

def cell8504 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 30, 39], ![42, 282, 366, 366, 474], 6544985/10^8, 189299559/10^8⟩
theorem cell8504_ok : cell8504.linearCheck = true ∨ cell8504.check = true :=
  Or.inl (by decide +kernel)

def cell8505 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 31, 36], ![42, 282, 366, 378, 438], 6544985/10^8, 208855326/10^8⟩
theorem cell8505_ok : cell8505.linearCheck = true ∨ cell8505.check = true :=
  Or.inl (by decide +kernel)

def cell8506 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 31, 37], ![42, 282, 366, 378, 450], 6544985/10^8, 205994863/10^8⟩
theorem cell8506_ok : cell8506.linearCheck = true ∨ cell8506.check = true :=
  Or.inl (by decide +kernel)

def cell8507 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 31, 38], ![42, 282, 366, 378, 462], 6544985/10^8, 202255531/10^8⟩
theorem cell8507_ok : cell8507.linearCheck = true ∨ cell8507.check = true :=
  Or.inl (by decide +kernel)

def cell8508 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 31, 39], ![42, 282, 366, 378, 474], 6544985/10^8, 197653528/10^8⟩
theorem cell8508_ok : cell8508.linearCheck = true ∨ cell8508.check = true :=
  Or.inl (by decide +kernel)

def cell8509 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 32, 36], ![42, 282, 366, 390, 438], 6544985/10^8, 214327666/10^8⟩
theorem cell8509_ok : cell8509.linearCheck = true ∨ cell8509.check = true :=
  Or.inr (by decide +kernel)

def cell8510 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 32, 37], ![42, 282, 366, 390, 450], 6544985/10^8, 212181938/10^8⟩
theorem cell8510_ok : cell8510.linearCheck = true ∨ cell8510.check = true :=
  Or.inl (by decide +kernel)

def cell8511 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 32, 38], ![42, 282, 366, 390, 462], 6544985/10^8, 209132894/10^8⟩
theorem cell8511_ok : cell8511.linearCheck = true ∨ cell8511.check = true :=
  Or.inl (by decide +kernel)

def cell8512 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 32, 39], ![42, 282, 366, 390, 474], 6544985/10^8, 205193825/10^8⟩
theorem cell8512_ok : cell8512.linearCheck = true ∨ cell8512.check = true :=
  Or.inl (by decide +kernel)

def cell8513 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 33, 36], ![42, 282, 366, 402, 438], 6544985/10^8, 218899824/10^8⟩
theorem cell8513_ok : cell8513.linearCheck = true ∨ cell8513.check = true :=
  Or.inr (by decide +kernel)

def cell8514 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 33, 37], ![42, 282, 366, 402, 450], 6544985/10^8, 217481765/10^8⟩
theorem cell8514_ok : cell8514.linearCheck = true ∨ cell8514.check = true :=
  Or.inr (by decide +kernel)

def cell8515 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 33, 38], ![42, 282, 366, 402, 462], 6544985/10^8, 215139956/10^8⟩
theorem cell8515_ok : cell8515.linearCheck = true ∨ cell8515.check = true :=
  Or.inr (by decide +kernel)

def cell8516 : QuadraticCell :=
  ⟨48, ![3, 23, 30, 33, 39], ![42, 282, 366, 402, 474], 6544985/10^8, 211884673/10^8⟩
theorem cell8516_ok : cell8516.linearCheck = true ∨ cell8516.check = true :=
  Or.inl (by decide +kernel)

def cell8517 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 31, 36], ![42, 282, 378, 378, 438], 6544985/10^8, 215809977/10^8⟩
theorem cell8517_ok : cell8517.linearCheck = true ∨ cell8517.check = true :=
  Or.inr (by decide +kernel)

def cell8518 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 31, 37], ![42, 282, 378, 378, 450], 6544985/10^8, 213610062/10^8⟩
theorem cell8518_ok : cell8518.linearCheck = true ∨ cell8518.check = true :=
  Or.inr (by decide +kernel)

def cell8519 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 31, 38], ![42, 282, 378, 378, 462], 6544985/10^8, 210501774/10^8⟩
theorem cell8519_ok : cell8519.linearCheck = true ∨ cell8519.check = true :=
  Or.inl (by decide +kernel)

def cell8520 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 31, 39], ![42, 282, 378, 378, 474], 6544985/10^8, 206498708/10^8⟩
theorem cell8520_ok : cell8520.linearCheck = true ∨ cell8520.check = true :=
  Or.inl (by decide +kernel)

def cell8521 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 32, 36], ![42, 282, 378, 390, 438], 6544985/10^8, 221876149/10^8⟩
theorem cell8521_ok : cell8521.linearCheck = true ∨ cell8521.check = true :=
  Or.inr (by decide +kernel)

def cell8522 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 32, 37], ![42, 282, 378, 390, 450], 6544985/10^8, 220353870/10^8⟩
theorem cell8522_ok : cell8522.linearCheck = true ∨ cell8522.check = true :=
  Or.inr (by decide +kernel)

def cell8523 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 32, 38], ![42, 282, 378, 390, 462], 6544985/10^8, 217898008/10^8⟩
theorem cell8523_ok : cell8523.linearCheck = true ∨ cell8523.check = true :=
  Or.inr (by decide +kernel)

def cell8524 : QuadraticCell :=
  ⟨48, ![3, 23, 31, 32, 39], ![42, 282, 378, 390, 474], 6544985/10^8, 214519424/10^8⟩
theorem cell8524_ok : cell8524.linearCheck = true ∨ cell8524.check = true :=
  Or.inr (by decide +kernel)

def cell8525 : QuadraticCell :=
  ⟨48, ![3, 23, 32, 32, 40], ![42, 282, 390, 390, 486], 6544985/10^8, 219290046/10^8⟩
theorem cell8525_ok : cell8525.linearCheck = true ∨ cell8525.check = true :=
  Or.inr (by decide +kernel)

def cell8526 : QuadraticCell :=
  ⟨48, ![3, 23, 32, 32, 41], ![42, 282, 390, 390, 498], 6544985/10^8, 214639054/10^8⟩
theorem cell8526_ok : cell8526.linearCheck = true ∨ cell8526.check = true :=
  Or.inr (by decide +kernel)

def cell8527 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 30, 30], ![42, 294, 318, 366, 366], 6544985/10^8, 199123019/10^8⟩
theorem cell8527_ok : cell8527.linearCheck = true ∨ cell8527.check = true :=
  Or.inl (by decide +kernel)

def cell8528 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 30, 31], ![42, 294, 318, 366, 378], 6544985/10^8, 198219877/10^8⟩
theorem cell8528_ok : cell8528.linearCheck = true ∨ cell8528.check = true :=
  Or.inl (by decide +kernel)

def cell8529 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 31, 31], ![42, 294, 318, 378, 378], 6544985/10^8, 198177869/10^8⟩
theorem cell8529_ok : cell8529.linearCheck = true ∨ cell8529.check = true :=
  Or.inl (by decide +kernel)

def cell8530 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 32, 32], ![42, 294, 318, 390, 390], 6544985/10^8, 197261990/10^8⟩
theorem cell8530_ok : cell8530.linearCheck = true ∨ cell8530.check = true :=
  Or.inl (by decide +kernel)

def cell8531 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 32, 33], ![42, 294, 318, 390, 402], 6544985/10^8, 196392127/10^8⟩
theorem cell8531_ok : cell8531.linearCheck = true ∨ cell8531.check = true :=
  Or.inl (by decide +kernel)

def cell8532 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 32, 34], ![42, 294, 318, 390, 414], 6544985/10^8, 194681432/10^8⟩
theorem cell8532_ok : cell8532.linearCheck = true ∨ cell8532.check = true :=
  Or.inl (by decide +kernel)

def cell8533 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 32, 35], ![42, 294, 318, 390, 426], 6544985/10^8, 192137238/10^8⟩
theorem cell8533_ok : cell8533.linearCheck = true ∨ cell8533.check = true :=
  Or.inl (by decide +kernel)

def cell8534 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 33, 33], ![42, 294, 318, 402, 402], 6544985/10^8, 196391567/10^8⟩
theorem cell8534_ok : cell8534.linearCheck = true ∨ cell8534.check = true :=
  Or.inl (by decide +kernel)

def cell8535 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 33, 34], ![42, 294, 318, 402, 414], 6544985/10^8, 195550296/10^8⟩
theorem cell8535_ok : cell8535.linearCheck = true ∨ cell8535.check = true :=
  Or.inl (by decide +kernel)

def cell8536 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 33, 35], ![42, 294, 318, 402, 426], 6544985/10^8, 193871920/10^8⟩
theorem cell8536_ok : cell8536.linearCheck = true ∨ cell8536.check = true :=
  Or.inl (by decide +kernel)

def cell8537 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 40, 42], ![42, 294, 318, 486, 510], 6544985/10^8, 190960981/10^8⟩
theorem cell8537_ok : cell8537.linearCheck = true ∨ cell8537.check = true :=
  Or.inl (by decide +kernel)

def cell8538 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 40, 43], ![42, 294, 318, 486, 522], 6544985/10^8, 188848981/10^8⟩
theorem cell8538_ok : cell8538.linearCheck = true ∨ cell8538.check = true :=
  Or.inl (by decide +kernel)

def cell8539 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 41, 42], ![42, 294, 318, 498, 510], 6544985/10^8, 192263698/10^8⟩
theorem cell8539_ok : cell8539.linearCheck = true ∨ cell8539.check = true :=
  Or.inl (by decide +kernel)

def cell8540 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 41, 43], ![42, 294, 318, 498, 522], 6544985/10^8, 191033286/10^8⟩
theorem cell8540_ok : cell8540.linearCheck = true ∨ cell8540.check = true :=
  Or.inl (by decide +kernel)

def cell8541 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 42, 42], ![42, 294, 318, 510, 510], 6544985/10^8, 192744291/10^8⟩
theorem cell8541_ok : cell8541.linearCheck = true ∨ cell8541.check = true :=
  Or.inl (by decide +kernel)

def cell8542 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 42, 43], ![42, 294, 318, 510, 522], 6544985/10^8, 192400692/10^8⟩
theorem cell8542_ok : cell8542.linearCheck = true ∨ cell8542.check = true :=
  Or.inl (by decide +kernel)

def cell8543 : QuadraticCell :=
  ⟨48, ![3, 24, 26, 43, 43], ![42, 294, 318, 522, 522], 6544985/10^8, 192945319/10^8⟩
theorem cell8543_ok : cell8543.linearCheck = true ∨ cell8543.check = true :=
  Or.inl (by decide +kernel)

def cell8544 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 30, 30], ![42, 294, 330, 366, 366], 6544985/10^8, 204824951/10^8⟩
theorem cell8544_ok : cell8544.linearCheck = true ∨ cell8544.check = true :=
  Or.inl (by decide +kernel)

def cell8545 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 30, 31], ![42, 294, 330, 366, 378], 6544985/10^8, 204672329/10^8⟩
theorem cell8545_ok : cell8545.linearCheck = true ∨ cell8545.check = true :=
  Or.inl (by decide +kernel)

def cell8546 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 31, 31], ![42, 294, 330, 378, 378], 6544985/10^8, 205354497/10^8⟩
theorem cell8546_ok : cell8546.linearCheck = true ∨ cell8546.check = true :=
  Or.inl (by decide +kernel)

def cell8547 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 32, 32], ![42, 294, 330, 390, 390], 6544985/10^8, 205794252/10^8⟩
theorem cell8547_ok : cell8547.linearCheck = true ∨ cell8547.check = true :=
  Or.inl (by decide +kernel)

def cell8548 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 32, 33], ![42, 294, 330, 390, 402], 6544985/10^8, 205550054/10^8⟩
theorem cell8548_ok : cell8548.linearCheck = true ∨ cell8548.check = true :=
  Or.inl (by decide +kernel)

def cell8549 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 32, 34], ![42, 294, 330, 390, 414], 6544985/10^8, 204426365/10^8⟩
theorem cell8549_ok : cell8549.linearCheck = true ∨ cell8549.check = true :=
  Or.inl (by decide +kernel)

def cell8550 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 32, 35], ![42, 294, 330, 390, 426], 6544985/10^8, 202428011/10^8⟩
theorem cell8550_ok : cell8550.linearCheck = true ∨ cell8550.check = true :=
  Or.inl (by decide +kernel)

def cell8551 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 33, 33], ![42, 294, 330, 402, 402], 6544985/10^8, 206137286/10^8⟩
theorem cell8551_ok : cell8551.linearCheck = true ∨ cell8551.check = true :=
  Or.inl (by decide +kernel)

def cell8552 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 33, 34], ![42, 294, 330, 402, 414], 6544985/10^8, 205842592/10^8⟩
theorem cell8552_ok : cell8552.linearCheck = true ∨ cell8552.check = true :=
  Or.inl (by decide +kernel)

def cell8553 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 33, 35], ![42, 294, 330, 402, 426], 6544985/10^8, 204667239/10^8⟩
theorem cell8553_ok : cell8553.linearCheck = true ∨ cell8553.check = true :=
  Or.inl (by decide +kernel)

def cell8554 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 40, 42], ![42, 294, 330, 486, 510], 6544985/10^8, 203389783/10^8⟩
theorem cell8554_ok : cell8554.linearCheck = true ∨ cell8554.check = true :=
  Or.inl (by decide +kernel)

def cell8555 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 40, 43], ![42, 294, 330, 486, 522], 6544985/10^8, 200982940/10^8⟩
theorem cell8555_ok : cell8555.linearCheck = true ∨ cell8555.check = true :=
  Or.inl (by decide +kernel)

def cell8556 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 41, 42], ![42, 294, 330, 498, 510], 6544985/10^8, 204396839/10^8⟩
theorem cell8556_ok : cell8556.linearCheck = true ∨ cell8556.check = true :=
  Or.inl (by decide +kernel)

def cell8557 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 41, 43], ![42, 294, 330, 498, 522], 6544985/10^8, 202818519/10^8⟩
theorem cell8557_ok : cell8557.linearCheck = true ∨ cell8557.check = true :=
  Or.inl (by decide +kernel)

def cell8558 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 42, 42], ![42, 294, 330, 510, 510], 6544985/10^8, 204529077/10^8⟩
theorem cell8558_ok : cell8558.linearCheck = true ∨ cell8558.check = true :=
  Or.inl (by decide +kernel)

def cell8559 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 42, 43], ![42, 294, 330, 510, 522], 6544985/10^8, 203785930/10^8⟩
theorem cell8559_ok : cell8559.linearCheck = true ∨ cell8559.check = true :=
  Or.inl (by decide +kernel)

def cell8560 : QuadraticCell :=
  ⟨48, ![3, 24, 27, 43, 43], ![42, 294, 330, 522, 522], 6544985/10^8, 203881025/10^8⟩
theorem cell8560_ok : cell8560.linearCheck = true ∨ cell8560.check = true :=
  Or.inl (by decide +kernel)

def cell8561 : QuadraticCell :=
  ⟨48, ![3, 24, 30, 32, 39], ![42, 294, 366, 390, 474], 6544985/10^8, 218190268/10^8⟩
theorem cell8561_ok : cell8561.linearCheck = true ∨ cell8561.check = true :=
  Or.inr (by decide +kernel)

def cell8562 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 35, 38], ![42, 294, 414, 426, 462], 6544985/10^8, 272347891/10^8⟩
theorem cell8562_ok : cell8562.linearCheck = true ∨ cell8562.check = true :=
  Or.inr (by decide +kernel)

def cell8563 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 35, 39], ![42, 294, 414, 426, 474], 6544985/10^8, 272237158/10^8⟩
theorem cell8563_ok : cell8563.linearCheck = true ∨ cell8563.check = true :=
  Or.inr (by decide +kernel)

def cell8564 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 35, 40], ![42, 294, 414, 426, 486], 6544985/10^8, 271043393/10^8⟩
theorem cell8564_ok : cell8564.linearCheck = true ∨ cell8564.check = true :=
  Or.inr (by decide +kernel)

def cell8565 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 36, 38], ![42, 294, 414, 438, 462], 6544985/10^8, 277228879/10^8⟩
theorem cell8565_ok : cell8565.linearCheck = true ∨ cell8565.check = true :=
  Or.inr (by decide +kernel)

def cell8566 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 36, 39], ![42, 294, 414, 438, 474], 6544985/10^8, 277689944/10^8⟩
theorem cell8566_ok : cell8566.linearCheck = true ∨ cell8566.check = true :=
  Or.inl (by decide +kernel)

def cell8567 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 36, 40], ![42, 294, 414, 438, 486], 6544985/10^8, 277055075/10^8⟩
theorem cell8567_ok : cell8567.linearCheck = true ∨ cell8567.check = true :=
  Or.inr (by decide +kernel)

def cell8568 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 36, 41], ![42, 294, 414, 438, 498], 6544985/10^8, 275327635/10^8⟩
theorem cell8568_ok : cell8568.linearCheck = true ∨ cell8568.check = true :=
  Or.inr (by decide +kernel)

def cell8569 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 37, 38], ![42, 294, 414, 450, 462], 6544985/10^8, 281044150/10^8⟩
theorem cell8569_ok : cell8569.linearCheck = true ∨ cell8569.check = true :=
  Or.inl (by decide +kernel)

def cell8570 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 37, 39], ![42, 294, 414, 450, 474], 6544985/10^8, 282085471/10^8⟩
theorem cell8570_ok : cell8570.linearCheck = true ∨ cell8570.check = true :=
  Or.inl (by decide +kernel)

def cell8571 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 37, 40], ![42, 294, 414, 450, 486], 6544985/10^8, 282021593/10^8⟩
theorem cell8571_ok : cell8571.linearCheck = true ∨ cell8571.check = true :=
  Or.inl (by decide +kernel)

def cell8572 : QuadraticCell :=
  ⟨48, ![3, 24, 34, 37, 41], ![42, 294, 414, 450, 498], 6544985/10^8, 280852862/10^8⟩
theorem cell8572_ok : cell8572.linearCheck = true ∨ cell8572.check = true :=
  Or.inl (by decide +kernel)

def cell8573 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 35, 38], ![42, 294, 426, 426, 462], 6544985/10^8, 278755582/10^8⟩
theorem cell8573_ok : cell8573.linearCheck = true ∨ cell8573.check = true :=
  Or.inl (by decide +kernel)

def cell8574 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 35, 39], ![42, 294, 426, 426, 474], 6544985/10^8, 279178669/10^8⟩
theorem cell8574_ok : cell8574.linearCheck = true ∨ cell8574.check = true :=
  Or.inl (by decide +kernel)

def cell8575 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 35, 40], ![42, 294, 426, 426, 486], 6544985/10^8, 278502550/10^8⟩
theorem cell8575_ok : cell8575.linearCheck = true ∨ cell8575.check = true :=
  Or.inl (by decide +kernel)

def cell8576 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 35, 41], ![42, 294, 426, 426, 498], 6544985/10^8, 276730823/10^8⟩
theorem cell8576_ok : cell8576.linearCheck = true ∨ cell8576.check = true :=
  Or.inr (by decide +kernel)

def cell8577 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 36, 38], ![42, 294, 426, 438, 462], 6544985/10^8, 284123970/10^8⟩
theorem cell8577_ok : cell8577.linearCheck = true ∨ cell8577.check = true :=
  Or.inl (by decide +kernel)

def cell8578 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 36, 39], ![42, 294, 426, 438, 474], 6544985/10^8, 285094093/10^8⟩
theorem cell8578_ok : cell8578.linearCheck = true ∨ cell8578.check = true :=
  Or.inl (by decide +kernel)

def cell8579 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 36, 40], ![42, 294, 426, 438, 486], 6544985/10^8, 284952525/10^8⟩
theorem cell8579_ok : cell8579.linearCheck = true ∨ cell8579.check = true :=
  Or.inl (by decide +kernel)

def cell8580 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 36, 41], ![42, 294, 426, 438, 498], 6544985/10^8, 283700034/10^8⟩
theorem cell8580_ok : cell8580.linearCheck = true ∨ cell8580.check = true :=
  Or.inl (by decide +kernel)

def cell8581 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 37, 38], ![42, 294, 426, 450, 462], 6544985/10^8, 288421459/10^8⟩
theorem cell8581_ok : cell8581.linearCheck = true ∨ cell8581.check = true :=
  Or.inl (by decide +kernel)

def cell8582 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 37, 39], ![42, 294, 426, 450, 474], 6544985/10^8, 289947745/10^8⟩
theorem cell8582_ok : cell8582.linearCheck = true ∨ cell8582.check = true :=
  Or.inl (by decide +kernel)

def cell8583 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 37, 40], ![42, 294, 426, 450, 486], 6544985/10^8, 290353493/10^8⟩
theorem cell8583_ok : cell8583.linearCheck = true ∨ cell8583.check = true :=
  Or.inl (by decide +kernel)

def cell8584 : QuadraticCell :=
  ⟨48, ![3, 24, 35, 37, 41], ![42, 294, 426, 450, 498], 6544985/10^8, 289636458/10^8⟩
theorem cell8584_ok : cell8584.linearCheck = true ∨ cell8584.check = true :=
  Or.inl (by decide +kernel)

def cell8585 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 30, 30], ![42, 306, 318, 366, 366], 6544985/10^8, 207631324/10^8⟩
theorem cell8585_ok : cell8585.linearCheck = true ∨ cell8585.check = true :=
  Or.inl (by decide +kernel)

def cell8586 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 30, 31], ![42, 306, 318, 366, 378], 6544985/10^8, 207349669/10^8⟩
theorem cell8586_ok : cell8586.linearCheck = true ∨ cell8586.check = true :=
  Or.inl (by decide +kernel)

def cell8587 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 31, 31], ![42, 306, 318, 378, 378], 6544985/10^8, 207892303/10^8⟩
theorem cell8587_ok : cell8587.linearCheck = true ∨ cell8587.check = true :=
  Or.inl (by decide +kernel)

def cell8588 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 32, 32], ![42, 306, 318, 390, 390], 6544985/10^8, 208023262/10^8⟩
theorem cell8588_ok : cell8588.linearCheck = true ∨ cell8588.check = true :=
  Or.inl (by decide +kernel)

def cell8589 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 32, 33], ![42, 306, 318, 390, 402], 6544985/10^8, 207611067/10^8⟩
theorem cell8589_ok : cell8589.linearCheck = true ∨ cell8589.check = true :=
  Or.inl (by decide +kernel)

def cell8590 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 32, 34], ![42, 306, 318, 390, 414], 6544985/10^8, 206311183/10^8⟩
theorem cell8590_ok : cell8590.linearCheck = true ∨ cell8590.check = true :=
  Or.inl (by decide +kernel)

def cell8591 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 32, 35], ![42, 306, 318, 390, 426], 6544985/10^8, 204129203/10^8⟩
theorem cell8591_ok : cell8591.linearCheck = true ∨ cell8591.check = true :=
  Or.inl (by decide +kernel)

def cell8592 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 33, 33], ![42, 306, 318, 402, 402], 6544985/10^8, 208022205/10^8⟩
theorem cell8592_ok : cell8592.linearCheck = true ∨ cell8592.check = true :=
  Or.inl (by decide +kernel)

def cell8593 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 33, 34], ![42, 306, 318, 402, 414], 6544985/10^8, 207543887/10^8⟩
theorem cell8593_ok : cell8593.linearCheck = true ∨ cell8593.check = true :=
  Or.inl (by decide +kernel)

def cell8594 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 33, 35], ![42, 306, 318, 402, 426], 6544985/10^8, 206178169/10^8⟩
theorem cell8594_ok : cell8594.linearCheck = true ∨ cell8594.check = true :=
  Or.inl (by decide +kernel)

def cell8595 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 40, 42], ![42, 306, 318, 486, 510], 6544985/10^8, 201965992/10^8⟩
theorem cell8595_ok : cell8595.linearCheck = true ∨ cell8595.check = true :=
  Or.inl (by decide +kernel)

def cell8596 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 40, 43], ![42, 306, 318, 486, 522], 6544985/10^8, 199364309/10^8⟩
theorem cell8596_ok : cell8596.linearCheck = true ∨ cell8596.check = true :=
  Or.inl (by decide +kernel)

def cell8597 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 41, 42], ![42, 306, 318, 498, 510], 6544985/10^8, 202776707/10^8⟩
theorem cell8597_ok : cell8597.linearCheck = true ∨ cell8597.check = true :=
  Or.inl (by decide +kernel)

def cell8598 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 41, 43], ![42, 306, 318, 498, 522], 6544985/10^8, 201009461/10^8⟩
theorem cell8598_ok : cell8598.linearCheck = true ∨ cell8598.check = true :=
  Or.inl (by decide +kernel)

def cell8599 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 42, 42], ![42, 306, 318, 510, 510], 6544985/10^8, 202719272/10^8⟩
theorem cell8599_ok : cell8599.linearCheck = true ∨ cell8599.check = true :=
  Or.inl (by decide +kernel)

def cell8600 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 42, 43], ![42, 306, 318, 510, 522], 6544985/10^8, 201793934/10^8⟩
theorem cell8600_ok : cell8600.linearCheck = true ∨ cell8600.check = true :=
  Or.inl (by decide +kernel)

def cell8601 : QuadraticCell :=
  ⟨48, ![3, 25, 26, 43, 43], ![42, 306, 318, 522, 522], 6544985/10^8, 201714368/10^8⟩
theorem cell8601_ok : cell8601.linearCheck = true ∨ cell8601.check = true :=
  Or.inl (by decide +kernel)

def cell8602 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 30, 30], ![42, 306, 330, 366, 366], 6544985/10^8, 213879863/10^8⟩
theorem cell8602_ok : cell8602.linearCheck = true ∨ cell8602.check = true :=
  Or.inr (by decide +kernel)

def cell8603 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 30, 31], ![42, 306, 330, 366, 378], 6544985/10^8, 214299028/10^8⟩
theorem cell8603_ok : cell8603.linearCheck = true ∨ cell8603.check = true :=
  Or.inr (by decide +kernel)

def cell8604 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 31, 31], ![42, 306, 330, 378, 378], 6544985/10^8, 215512775/10^8⟩
theorem cell8604_ok : cell8604.linearCheck = true ∨ cell8604.check = true :=
  Or.inr (by decide +kernel)

def cell8605 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 32, 32], ![42, 306, 330, 390, 390], 6544985/10^8, 216894453/10^8⟩
theorem cell8605_ok : cell8605.linearCheck = true ∨ cell8605.check = true :=
  Or.inr (by decide +kernel)

def cell8606 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 32, 33], ![42, 306, 330, 390, 402], 6544985/10^8, 217057267/10^8⟩
theorem cell8606_ok : cell8606.linearCheck = true ∨ cell8606.check = true :=
  Or.inr (by decide +kernel)

def cell8607 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 32, 34], ![42, 306, 330, 390, 414], 6544985/10^8, 216296389/10^8⟩
theorem cell8607_ok : cell8607.linearCheck = true ∨ cell8607.check = true :=
  Or.inr (by decide +kernel)

def cell8608 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 32, 35], ![42, 306, 330, 390, 426], 6544985/10^8, 214615139/10^8⟩
theorem cell8608_ok : cell8608.linearCheck = true ∨ cell8608.check = true :=
  Or.inr (by decide +kernel)

def cell8609 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 33, 33], ![42, 306, 330, 402, 402], 6544985/10^8, 218006229/10^8⟩
theorem cell8609_ok : cell8609.linearCheck = true ∨ cell8609.check = true :=
  Or.inr (by decide +kernel)

def cell8610 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 33, 34], ![42, 306, 330, 402, 414], 6544985/10^8, 218028128/10^8⟩
theorem cell8610_ok : cell8610.linearCheck = true ∨ cell8610.check = true :=
  Or.inr (by decide +kernel)

def cell8611 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 33, 35], ![42, 306, 330, 402, 426], 6544985/10^8, 217122868/10^8⟩
theorem cell8611_ok : cell8611.linearCheck = true ∨ cell8611.check = true :=
  Or.inr (by decide +kernel)

def cell8612 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 40, 42], ![42, 306, 330, 486, 510], 6544985/10^8, 214527655/10^8⟩
theorem cell8612_ok : cell8612.linearCheck = true ∨ cell8612.check = true :=
  Or.inr (by decide +kernel)

def cell8613 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 40, 43], ![42, 306, 330, 486, 522], 6544985/10^8, 211676351/10^8⟩
theorem cell8613_ok : cell8613.linearCheck = true ∨ cell8613.check = true :=
  Or.inl (by decide +kernel)

def cell8614 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 41, 42], ![42, 306, 330, 498, 510], 6544985/10^8, 215085276/10^8⟩
theorem cell8614_ok : cell8614.linearCheck = true ∨ cell8614.check = true :=
  Or.inr (by decide +kernel)

def cell8615 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 41, 43], ![42, 306, 330, 498, 522], 6544985/10^8, 213018741/10^8⟩
theorem cell8615_ok : cell8615.linearCheck = true ∨ cell8615.check = true :=
  Or.inr (by decide +kernel)

def cell8616 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 42, 42], ![42, 306, 330, 510, 510], 6544985/10^8, 214726408/10^8⟩
theorem cell8616_ok : cell8616.linearCheck = true ∨ cell8616.check = true :=
  Or.inr (by decide +kernel)

def cell8617 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 42, 43], ![42, 306, 330, 510, 522], 6544985/10^8, 213452608/10^8⟩
theorem cell8617_ok : cell8617.linearCheck = true ∨ cell8617.check = true :=
  Or.inr (by decide +kernel)

def cell8618 : QuadraticCell :=
  ⟨48, ![3, 25, 27, 43, 43], ![42, 306, 330, 522, 522], 6544985/10^8, 212976073/10^8⟩
theorem cell8618_ok : cell8618.linearCheck = true ∨ cell8618.check = true :=
  Or.inr (by decide +kernel)

def cell8619 : QuadraticCell :=
  ⟨48, ![3, 25, 32, 35, 36], ![42, 306, 390, 426, 438], 6544985/10^8, 268748679/10^8⟩
theorem cell8619_ok : cell8619.linearCheck = true ∨ cell8619.check = true :=
  Or.inr (by decide +kernel)

def cell8620 : QuadraticCell :=
  ⟨48, ![3, 25, 32, 35, 37], ![42, 306, 390, 426, 450], 6544985/10^8, 269671167/10^8⟩
theorem cell8620_ok : cell8620.linearCheck = true ∨ cell8620.check = true :=
  Or.inr (by decide +kernel)

def cell8621 : QuadraticCell :=
  ⟨48, ![3, 25, 32, 35, 38], ![42, 306, 390, 426, 462], 6544985/10^8, 269516229/10^8⟩
theorem cell8621_ok : cell8621.linearCheck = true ∨ cell8621.check = true :=
  Or.inr (by decide +kernel)

def cell8622 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 34, 36], ![42, 306, 402, 414, 438], 6544985/10^8, 271843454/10^8⟩
theorem cell8622_ok : cell8622.linearCheck = true ∨ cell8622.check = true :=
  Or.inr (by decide +kernel)

def cell8623 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 34, 37], ![42, 306, 402, 414, 450], 6544985/10^8, 272692800/10^8⟩
theorem cell8623_ok : cell8623.linearCheck = true ∨ cell8623.check = true :=
  Or.inr (by decide +kernel)

def cell8624 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 34, 38], ![42, 306, 402, 414, 462], 6544985/10^8, 272457621/10^8⟩
theorem cell8624_ok : cell8624.linearCheck = true ∨ cell8624.check = true :=
  Or.inr (by decide +kernel)

def cell8625 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 34, 39], ![42, 306, 402, 414, 474], 6544985/10^8, 271139141/10^8⟩
theorem cell8625_ok : cell8625.linearCheck = true ∨ cell8625.check = true :=
  Or.inr (by decide +kernel)

def cell8626 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 35, 36], ![42, 306, 402, 426, 438], 6544985/10^8, 276026354/10^8⟩
theorem cell8626_ok : cell8626.linearCheck = true ∨ cell8626.check = true :=
  Or.inr (by decide +kernel)

def cell8627 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 35, 37], ![42, 306, 402, 426, 450], 6544985/10^8, 277459173/10^8⟩
theorem cell8627_ok : cell8627.linearCheck = true ∨ cell8627.check = true :=
  Or.inr (by decide +kernel)

def cell8628 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 35, 38], ![42, 306, 402, 426, 462], 6544985/10^8, 277797663/10^8⟩
theorem cell8628_ok : cell8628.linearCheck = true ∨ cell8628.check = true :=
  Or.inl (by decide +kernel)

def cell8629 : QuadraticCell :=
  ⟨48, ![3, 25, 33, 35, 39], ![42, 306, 402, 426, 474], 6544985/10^8, 277040031/10^8⟩
theorem cell8629_ok : cell8629.linearCheck = true ∨ cell8629.check = true :=
  Or.inr (by decide +kernel)

def cell8630 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 34, 38], ![42, 306, 414, 414, 462], 6544985/10^8, 279294214/10^8⟩
theorem cell8630_ok : cell8630.linearCheck = true ∨ cell8630.check = true :=
  Or.inl (by decide +kernel)

def cell8631 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 34, 39], ![42, 306, 414, 414, 474], 6544985/10^8, 278496008/10^8⟩
theorem cell8631_ok : cell8631.linearCheck = true ∨ cell8631.check = true :=
  Or.inl (by decide +kernel)

def cell8632 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 34, 40], ![42, 306, 414, 414, 486], 6544985/10^8, 276602659/10^8⟩
theorem cell8632_ok : cell8632.linearCheck = true ∨ cell8632.check = true :=
  Or.inr (by decide +kernel)

def cell8633 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 34, 41], ![42, 306, 414, 414, 498], 6544985/10^8, 273624295/10^8⟩
theorem cell8633_ok : cell8633.linearCheck = true ∨ cell8633.check = true :=
  Or.inr (by decide +kernel)

def cell8634 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 35, 38], ![42, 306, 414, 426, 462], 6544985/10^8, 285101600/10^8⟩
theorem cell8634_ok : cell8634.linearCheck = true ∨ cell8634.check = true :=
  Or.inl (by decide +kernel)

def cell8635 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 35, 39], ![42, 306, 414, 426, 474], 6544985/10^8, 284840393/10^8⟩
theorem cell8635_ok : cell8635.linearCheck = true ∨ cell8635.check = true :=
  Or.inl (by decide +kernel)

def cell8636 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 35, 40], ![42, 306, 414, 426, 486], 6544985/10^8, 283468771/10^8⟩
theorem cell8636_ok : cell8636.linearCheck = true ∨ cell8636.check = true :=
  Or.inl (by decide +kernel)

def cell8637 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 35, 41], ![42, 306, 414, 426, 498], 6544985/10^8, 280994206/10^8⟩
theorem cell8637_ok : cell8637.linearCheck = true ∨ cell8637.check = true :=
  Or.inl (by decide +kernel)

def cell8638 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 36, 38], ![42, 306, 414, 438, 462], 6544985/10^8, 289844902/10^8⟩
theorem cell8638_ok : cell8638.linearCheck = true ∨ cell8638.check = true :=
  Or.inl (by decide +kernel)

def cell8639 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 36, 39], ![42, 306, 414, 438, 474], 6544985/10^8, 290133333/10^8⟩
theorem cell8639_ok : cell8639.linearCheck = true ∨ cell8639.check = true :=
  Or.inl (by decide +kernel)

def cell8640 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 36, 40], ![42, 306, 414, 438, 486], 6544985/10^8, 289299506/10^8⟩
theorem cell8640_ok : cell8640.linearCheck = true ∨ cell8640.check = true :=
  Or.inl (by decide +kernel)

def cell8641 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 36, 41], ![42, 306, 414, 438, 498], 6544985/10^8, 287348036/10^8⟩
theorem cell8641_ok : cell8641.linearCheck = true ∨ cell8641.check = true :=
  Or.inl (by decide +kernel)

def cell8642 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 37, 38], ![42, 306, 414, 450, 462], 6544985/10^8, 293496218/10^8⟩
theorem cell8642_ok : cell8642.linearCheck = true ∨ cell8642.check = true :=
  Or.inl (by decide +kernel)

def cell8643 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 37, 39], ![42, 306, 414, 450, 474], 6544985/10^8, 294343097/10^8⟩
theorem cell8643_ok : cell8643.linearCheck = true ∨ cell8643.check = true :=
  Or.inl (by decide +kernel)

def cell8644 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 37, 40], ![42, 306, 414, 450, 486], 6544985/10^8, 294059294/10^8⟩
theorem cell8644_ok : cell8644.linearCheck = true ∨ cell8644.check = true :=
  Or.inl (by decide +kernel)

def cell8645 : QuadraticCell :=
  ⟨48, ![3, 25, 34, 37, 41], ![42, 306, 414, 450, 498], 6544985/10^8, 292646402/10^8⟩
theorem cell8645_ok : cell8645.linearCheck = true ∨ cell8645.check = true :=
  Or.inl (by decide +kernel)

def cell8646 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 35, 38], ![42, 306, 426, 426, 462], 6544985/10^8, 291380837/10^8⟩
theorem cell8646_ok : cell8646.linearCheck = true ∨ cell8646.check = true :=
  Or.inl (by decide +kernel)

def cell8647 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 35, 39], ![42, 306, 426, 426, 474], 6544985/10^8, 291633808/10^8⟩
theorem cell8647_ok : cell8647.linearCheck = true ∨ cell8647.check = true :=
  Or.inl (by decide +kernel)

def cell8648 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 35, 40], ![42, 306, 426, 426, 486], 6544985/10^8, 290761522/10^8⟩
theorem cell8648_ok : cell8648.linearCheck = true ∨ cell8648.check = true :=
  Or.inl (by decide +kernel)

def cell8649 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 35, 41], ![42, 306, 426, 426, 498], 6544985/10^8, 288768831/10^8⟩
theorem cell8649_ok : cell8649.linearCheck = true ∨ cell8649.check = true :=
  Or.inl (by decide +kernel)

def cell8650 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 36, 38], ![42, 306, 426, 438, 462], 6544985/10^8, 296596046/10^8⟩
theorem cell8650_ok : cell8650.linearCheck = true ∨ cell8650.check = true :=
  Or.inl (by decide +kernel)

def cell8651 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 36, 39], ![42, 306, 426, 438, 474], 6544985/10^8, 297376625/10^8⟩
theorem cell8651_ok : cell8651.linearCheck = true ∨ cell8651.check = true :=
  Or.inl (by decide +kernel)

def cell8652 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 36, 40], ![42, 306, 426, 438, 486], 6544985/10^8, 297020539/10^8⟩
theorem cell8652_ok : cell8652.linearCheck = true ∨ cell8652.check = true :=
  Or.inl (by decide +kernel)

def cell8653 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 36, 41], ![42, 306, 426, 438, 498], 6544985/10^8, 295529805/10^8⟩
theorem cell8653_ok : cell8653.linearCheck = true ∨ cell8653.check = true :=
  Or.inl (by decide +kernel)

def cell8654 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 37, 38], ![42, 306, 426, 450, 462], 6544985/10^8, 300715352/10^8⟩
theorem cell8654_ok : cell8654.linearCheck = true ∨ cell8654.check = true :=
  Or.inl (by decide +kernel)

def cell8655 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 37, 39], ![42, 306, 426, 450, 474], 6544985/10^8, 302032962/10^8⟩
theorem cell8655_ok : cell8655.linearCheck = true ∨ cell8655.check = true :=
  Or.inl (by decide +kernel)

def cell8656 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 37, 40], ![42, 306, 426, 450, 486], 6544985/10^8, 302205907/10^8⟩
theorem cell8656_ok : cell8656.linearCheck = true ∨ cell8656.check = true :=
  Or.inl (by decide +kernel)

def cell8657 : QuadraticCell :=
  ⟨48, ![3, 25, 35, 37, 41], ![42, 306, 426, 450, 498], 6544985/10^8, 301233189/10^8⟩
theorem cell8657_ok : cell8657.linearCheck = true ∨ cell8657.check = true :=
  Or.inl (by decide +kernel)

def cell8658 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 30, 30], ![42, 318, 318, 366, 366], 6544985/10^8, 215303216/10^8⟩
theorem cell8658_ok : cell8658.linearCheck = true ∨ cell8658.check = true :=
  Or.inr (by decide +kernel)

def cell8659 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 30, 31], ![42, 318, 318, 366, 378], 6544985/10^8, 215661965/10^8⟩
theorem cell8659_ok : cell8659.linearCheck = true ∨ cell8659.check = true :=
  Or.inr (by decide +kernel)

def cell8660 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 31, 31], ![42, 318, 318, 378, 378], 6544985/10^8, 216810741/10^8⟩
theorem cell8660_ok : cell8660.linearCheck = true ∨ cell8660.check = true :=
  Or.inr (by decide +kernel)

def cell8661 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 32, 32], ![42, 318, 318, 390, 390], 6544985/10^8, 218048887/10^8⟩
theorem cell8661_ok : cell8661.linearCheck = true ∨ cell8661.check = true :=
  Or.inr (by decide +kernel)

def cell8662 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 32, 33], ![42, 318, 318, 390, 402], 6544985/10^8, 218133711/10^8⟩
theorem cell8662_ok : cell8662.linearCheck = true ∨ cell8662.check = true :=
  Or.inr (by decide +kernel)

def cell8663 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 32, 34], ![42, 318, 318, 390, 414], 6544985/10^8, 217290975/10^8⟩
theorem cell8663_ok : cell8663.linearCheck = true ∨ cell8663.check = true :=
  Or.inr (by decide +kernel)

def cell8664 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 32, 35], ![42, 318, 318, 390, 426], 6544985/10^8, 215524364/10^8⟩
theorem cell8664_ok : cell8664.linearCheck = true ∨ cell8664.check = true :=
  Or.inr (by decide +kernel)

def cell8665 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 33, 33], ![42, 318, 318, 402, 402], 6544985/10^8, 219001188/10^8⟩
theorem cell8665_ok : cell8665.linearCheck = true ∨ cell8665.check = true :=
  Or.inr (by decide +kernel)

def cell8666 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 33, 34], ![42, 318, 318, 402, 414], 6544985/10^8, 218938006/10^8⟩
theorem cell8666_ok : cell8666.linearCheck = true ∨ cell8666.check = true :=
  Or.inr (by decide +kernel)

def cell8667 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 33, 35], ![42, 318, 318, 402, 426], 6544985/10^8, 217944441/10^8⟩
theorem cell8667_ok : cell8667.linearCheck = true ∨ cell8667.check = true :=
  Or.inr (by decide +kernel)

def cell8668 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 34, 34], ![42, 318, 318, 414, 414], 6544985/10^8, 219655152/10^8⟩
theorem cell8668_ok : cell8668.linearCheck = true ∨ cell8668.check = true :=
  Or.inr (by decide +kernel)

def cell8669 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 34, 35], ![42, 318, 318, 414, 426], 6544985/10^8, 219439269/10^8⟩
theorem cell8669_ok : cell8669.linearCheck = true ∨ cell8669.check = true :=
  Or.inr (by decide +kernel)

def cell8670 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 35, 35], ![42, 318, 318, 426, 426], 6544985/10^8, 220002284/10^8⟩
theorem cell8670_ok : cell8670.linearCheck = true ∨ cell8670.check = true :=
  Or.inr (by decide +kernel)

def cell8671 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 40, 42], ![42, 318, 318, 486, 510], 6544985/10^8, 213964024/10^8⟩
theorem cell8671_ok : cell8671.linearCheck = true ∨ cell8671.check = true :=
  Or.inr (by decide +kernel)

def cell8672 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 40, 43], ![42, 318, 318, 486, 522], 6544985/10^8, 211016937/10^8⟩
theorem cell8672_ok : cell8672.linearCheck = true ∨ cell8672.check = true :=
  Or.inl (by decide +kernel)

def cell8673 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 41, 42], ![42, 318, 318, 498, 510], 6544985/10^8, 214424294/10^8⟩
theorem cell8673_ok : cell8673.linearCheck = true ∨ cell8673.check = true :=
  Or.inr (by decide +kernel)

def cell8674 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 41, 43], ![42, 318, 318, 498, 522], 6544985/10^8, 212263674/10^8⟩
theorem cell8674_ok : cell8674.linearCheck = true ∨ cell8674.check = true :=
  Or.inr (by decide +kernel)

def cell8675 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 42, 42], ![42, 318, 318, 510, 510], 6544985/10^8, 213970525/10^8⟩
theorem cell8675_ok : cell8675.linearCheck = true ∨ cell8675.check = true :=
  Or.inr (by decide +kernel)

def cell8676 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 42, 43], ![42, 318, 318, 510, 522], 6544985/10^8, 212604687/10^8⟩
theorem cell8676_ok : cell8676.linearCheck = true ∨ cell8676.check = true :=
  Or.inr (by decide +kernel)

def cell8677 : QuadraticCell :=
  ⟨48, ![3, 26, 26, 43, 43], ![42, 318, 318, 522, 522], 6544985/10^8, 212038500/10^8⟩
theorem cell8677_ok : cell8677.linearCheck = true ∨ cell8677.check = true :=
  Or.inl (by decide +kernel)

def cell8678 : QuadraticCell :=
  ⟨48, ![3, 26, 27, 30, 30], ![42, 318, 330, 366, 366], 6544985/10^8, 222100387/10^8⟩
theorem cell8678_ok : cell8678.linearCheck = true ∨ cell8678.check = true :=
  Or.inr (by decide +kernel)

def cell8679 : QuadraticCell :=
  ⟨48, ![3, 26, 27, 30, 31], ![42, 318, 330, 366, 378], 6544985/10^8, 223113310/10^8⟩
theorem cell8679_ok : cell8679.linearCheck = true ∨ cell8679.check = true :=
  Or.inr (by decide +kernel)

def cell8680 : QuadraticCell :=
  ⟨48, ![3, 26, 27, 31, 31], ![42, 318, 330, 378, 378], 6544985/10^8, 224883796/10^8⟩
theorem cell8680_ok : cell8680.linearCheck = true ∨ cell8680.check = true :=
  Or.inr (by decide +kernel)

def cell8681 : QuadraticCell :=
  ⟨48, ![3, 26, 27, 32, 32], ![42, 318, 330, 390, 390], 6544985/10^8, 227275431/10^8⟩
theorem cell8681_ok : cell8681.linearCheck = true ∨ cell8681.check = true :=
  Or.inr (by decide +kernel)

def cell8682 : QuadraticCell :=
  ⟨48, ![3, 26, 27, 43, 43], ![42, 318, 330, 522, 522], 6544985/10^8, 223539090/10^8⟩
theorem cell8682_ok : cell8682.linearCheck = true ∨ cell8682.check = true :=
  Or.inr (by decide +kernel)

def cell8683 : QuadraticCell :=
  ⟨48, ![3, 27, 27, 30, 30], ![42, 330, 330, 366, 366], 6544985/10^8, 229442573/10^8⟩
theorem cell8683_ok : cell8683.linearCheck = true ∨ cell8683.check = true :=
  Or.inr (by decide +kernel)

def cell8684 : QuadraticCell :=
  ⟨48, ![3, 27, 30, 33, 34], ![42, 330, 366, 402, 414], 6544985/10^8, 268532092/10^8⟩
theorem cell8684_ok : cell8684.linearCheck = true ∨ cell8684.check = true :=
  Or.inr (by decide +kernel)

def cell8685 : QuadraticCell :=
  ⟨48, ![3, 27, 30, 33, 35], ![42, 330, 366, 402, 426], 6544985/10^8, 269702440/10^8⟩
theorem cell8685_ok : cell8685.linearCheck = true ∨ cell8685.check = true :=
  Or.inr (by decide +kernel)

def cell8686 : QuadraticCell :=
  ⟨48, ![3, 27, 31, 32, 34], ![42, 330, 378, 390, 414], 6544985/10^8, 271599005/10^8⟩
theorem cell8686_ok : cell8686.linearCheck = true ∨ cell8686.check = true :=
  Or.inr (by decide +kernel)

def cell8687 : QuadraticCell :=
  ⟨48, ![3, 27, 31, 32, 35], ![42, 330, 378, 390, 426], 6544985/10^8, 272693518/10^8⟩
theorem cell8687_ok : cell8687.linearCheck = true ∨ cell8687.check = true :=
  Or.inr (by decide +kernel)

def cell8688 : QuadraticCell :=
  ⟨48, ![3, 27, 31, 33, 34], ![42, 330, 378, 402, 414], 6544985/10^8, 276012688/10^8⟩
theorem cell8688_ok : cell8688.linearCheck = true ∨ cell8688.check = true :=
  Or.inr (by decide +kernel)

def cell8689 : QuadraticCell :=
  ⟨48, ![3, 27, 31, 33, 35], ![42, 330, 378, 402, 426], 6544985/10^8, 277685586/10^8⟩
theorem cell8689_ok : cell8689.linearCheck = true ∨ cell8689.check = true :=
  Or.inl (by decide +kernel)

def cell8690 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 34, 34], ![42, 342, 354, 414, 414], 6544985/10^8, 273527119/10^8⟩
theorem cell8690_ok : cell8690.linearCheck = true ∨ cell8690.check = true :=
  Or.inr (by decide +kernel)

def cell8691 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 34, 35], ![42, 342, 354, 414, 426], 6544985/10^8, 275178336/10^8⟩
theorem cell8691_ok : cell8691.linearCheck = true ∨ cell8691.check = true :=
  Or.inr (by decide +kernel)

def cell8692 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 35, 35], ![42, 342, 354, 426, 426], 6544985/10^8, 277437116/10^8⟩
theorem cell8692_ok : cell8692.linearCheck = true ∨ cell8692.check = true :=
  Or.inr (by decide +kernel)

def cell8693 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 40, 42], ![42, 342, 354, 486, 510], 6544985/10^8, 278401292/10^8⟩
theorem cell8693_ok : cell8693.linearCheck = true ∨ cell8693.check = true :=
  Or.inl (by decide +kernel)

def cell8694 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 40, 43], ![42, 342, 354, 486, 522], 6544985/10^8, 274885677/10^8⟩
theorem cell8694_ok : cell8694.linearCheck = true ∨ cell8694.check = true :=
  Or.inr (by decide +kernel)

def cell8695 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 41, 42], ![42, 342, 354, 498, 510], 6544985/10^8, 278276807/10^8⟩
theorem cell8695_ok : cell8695.linearCheck = true ∨ cell8695.check = true :=
  Or.inl (by decide +kernel)

def cell8696 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 41, 43], ![42, 342, 354, 498, 522], 6544985/10^8, 275360460/10^8⟩
theorem cell8696_ok : cell8696.linearCheck = true ∨ cell8696.check = true :=
  Or.inr (by decide +kernel)

def cell8697 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 42, 42], ![42, 342, 354, 510, 510], 6544985/10^8, 277055718/10^8⟩
theorem cell8697_ok : cell8697.linearCheck = true ∨ cell8697.check = true :=
  Or.inr (by decide +kernel)

def cell8698 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 42, 43], ![42, 342, 354, 510, 522], 6544985/10^8, 274744518/10^8⟩
theorem cell8698_ok : cell8698.linearCheck = true ∨ cell8698.check = true :=
  Or.inr (by decide +kernel)

def cell8699 : QuadraticCell :=
  ⟨48, ![3, 28, 29, 43, 43], ![42, 342, 354, 522, 522], 6544985/10^8, 273041087/10^8⟩
theorem cell8699_ok : cell8699.linearCheck = true ∨ cell8699.check = true :=
  Or.inr (by decide +kernel)

def cell8700 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 34, 34], ![42, 354, 354, 414, 414], 6544985/10^8, 283797511/10^8⟩
theorem cell8700_ok : cell8700.linearCheck = true ∨ cell8700.check = true :=
  Or.inl (by decide +kernel)

def cell8701 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 34, 35], ![42, 354, 354, 414, 426], 6544985/10^8, 285812936/10^8⟩
theorem cell8701_ok : cell8701.linearCheck = true ∨ cell8701.check = true :=
  Or.inl (by decide +kernel)

def cell8702 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 35, 35], ![42, 354, 354, 426, 426], 6544985/10^8, 288408126/10^8⟩
theorem cell8702_ok : cell8702.linearCheck = true ∨ cell8702.check = true :=
  Or.inl (by decide +kernel)

def cell8703 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 40, 42], ![42, 354, 354, 486, 510], 6544985/10^8, 291475110/10^8⟩
theorem cell8703_ok : cell8703.linearCheck = true ∨ cell8703.check = true :=
  Or.inl (by decide +kernel)

def cell8704 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 40, 43], ![42, 354, 354, 486, 522], 6544985/10^8, 287965322/10^8⟩
theorem cell8704_ok : cell8704.linearCheck = true ∨ cell8704.check = true :=
  Or.inl (by decide +kernel)

def cell8705 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 41, 42], ![42, 354, 354, 498, 510], 6544985/10^8, 291356212/10^8⟩
theorem cell8705_ok : cell8705.linearCheck = true ∨ cell8705.check = true :=
  Or.inl (by decide +kernel)

def cell8706 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 41, 43], ![42, 354, 354, 498, 522], 6544985/10^8, 288418575/10^8⟩
theorem cell8706_ok : cell8706.linearCheck = true ∨ cell8706.check = true :=
  Or.inl (by decide +kernel)

def cell8707 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 42, 42], ![42, 354, 354, 510, 510], 6544985/10^8, 290113193/10^8⟩
theorem cell8707_ok : cell8707.linearCheck = true ∨ cell8707.check = true :=
  Or.inl (by decide +kernel)

def cell8708 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 42, 43], ![42, 354, 354, 510, 522], 6544985/10^8, 287752975/10^8⟩
theorem cell8708_ok : cell8708.linearCheck = true ∨ cell8708.check = true :=
  Or.inl (by decide +kernel)

def cell8709 : QuadraticCell :=
  ⟨48, ![3, 29, 29, 43, 43], ![42, 354, 354, 522, 522], 6544985/10^8, 285972185/10^8⟩
theorem cell8709_ok : cell8709.linearCheck = true ∨ cell8709.check = true :=
  Or.inl (by decide +kernel)

def cell8710 : QuadraticCell :=
  ⟨48, ![4, 4, 4, 20, 20], ![54, 54, 54, 246, 246], 6544985/10^8, 306615829/10^8⟩
theorem cell8710_ok : cell8710.linearCheck = true ∨ cell8710.check = true :=
  Or.inl (by decide +kernel)

def cell8711 : QuadraticCell :=
  ⟨48, ![4, 4, 4, 20, 21], ![54, 54, 54, 246, 258], 6544985/10^8, 293794708/10^8⟩
theorem cell8711_ok : cell8711.linearCheck = true ∨ cell8711.check = true :=
  Or.inl (by decide +kernel)

def cell8712 : QuadraticCell :=
  ⟨48, ![4, 4, 4, 21, 21], ![54, 54, 54, 258, 258], 6544985/10^8, 280997509/10^8⟩
theorem cell8712_ok : cell8712.linearCheck = true ∨ cell8712.check = true :=
  Or.inl (by decide +kernel)

def cell8713 : QuadraticCell :=
  ⟨48, ![4, 4, 5, 20, 20], ![54, 54, 66, 246, 246], 6544985/10^8, 311080582/10^8⟩
theorem cell8713_ok : cell8713.linearCheck = true ∨ cell8713.check = true :=
  Or.inl (by decide +kernel)

def cell8714 : QuadraticCell :=
  ⟨48, ![4, 4, 5, 20, 21], ![54, 54, 66, 246, 258], 6544985/10^8, 298164534/10^8⟩
theorem cell8714_ok : cell8714.linearCheck = true ∨ cell8714.check = true :=
  Or.inl (by decide +kernel)

def cell8715 : QuadraticCell :=
  ⟨48, ![4, 4, 5, 21, 21], ![54, 54, 66, 258, 258], 6544985/10^8, 285263486/10^8⟩
theorem cell8715_ok : cell8715.linearCheck = true ∨ cell8715.check = true :=
  Or.inl (by decide +kernel)

def cell8716 : QuadraticCell :=
  ⟨48, ![4, 4, 6, 20, 22], ![54, 54, 78, 246, 270], 6544985/10^8, 288768831/10^8⟩
theorem cell8716_ok : cell8716.linearCheck = true ∨ cell8716.check = true :=
  Or.inl (by decide +kernel)

def cell8717 : QuadraticCell :=
  ⟨48, ![4, 4, 6, 20, 23], ![54, 54, 78, 246, 282], 6544985/10^8, 276730823/10^8⟩
theorem cell8717_ok : cell8717.linearCheck = true ∨ cell8717.check = true :=
  Or.inr (by decide +kernel)

def cell8718 : QuadraticCell :=
  ⟨48, ![4, 4, 6, 21, 22], ![54, 54, 78, 258, 270], 6544985/10^8, 275805957/10^8⟩
theorem cell8718_ok : cell8718.linearCheck = true ∨ cell8718.check = true :=
  Or.inr (by decide +kernel)

def cell8719 : QuadraticCell :=
  ⟨48, ![4, 4, 6, 23, 25], ![54, 54, 78, 282, 306], 6544985/10^8, 219309727/10^8⟩
theorem cell8719_ok : cell8719.linearCheck = true ∨ cell8719.check = true :=
  Or.inr (by decide +kernel)

def cell8720 : QuadraticCell :=
  ⟨48, ![4, 4, 7, 20, 22], ![54, 54, 90, 246, 270], 6544985/10^8, 290761522/10^8⟩
theorem cell8720_ok : cell8720.linearCheck = true ∨ cell8720.check = true :=
  Or.inl (by decide +kernel)

def cell8721 : QuadraticCell :=
  ⟨48, ![4, 4, 7, 20, 23], ![54, 54, 90, 246, 282], 6544985/10^8, 278502550/10^8⟩
theorem cell8721_ok : cell8721.linearCheck = true ∨ cell8721.check = true :=
  Or.inl (by decide +kernel)

def cell8722 : QuadraticCell :=
  ⟨48, ![4, 4, 7, 21, 22], ![54, 54, 90, 258, 270], 6544985/10^8, 277732212/10^8⟩
theorem cell8722_ok : cell8722.linearCheck = true ∨ cell8722.check = true :=
  Or.inl (by decide +kernel)

def cell8723 : QuadraticCell :=
  ⟨48, ![4, 4, 7, 23, 25], ![54, 54, 90, 282, 306], 6544985/10^8, 219635043/10^8⟩
theorem cell8723_ok : cell8723.linearCheck = true ∨ cell8723.check = true :=
  Or.inr (by decide +kernel)

def cell8724 : QuadraticCell :=
  ⟨48, ![4, 4, 10, 36, 36], ![54, 54, 126, 438, 438], 6544985/10^8, 299038383/10^8⟩
theorem cell8724_ok : cell8724.linearCheck = true ∨ cell8724.check = true :=
  Or.inl (by decide +kernel)

def cell8725 : QuadraticCell :=
  ⟨48, ![4, 4, 10, 36, 37], ![54, 54, 126, 438, 450], 6544985/10^8, 312057981/10^8⟩
theorem cell8725_ok : cell8725.linearCheck = true ∨ cell8725.check = true :=
  Or.inl (by decide +kernel)

def cell8726 : QuadraticCell :=
  ⟨48, ![4, 4, 10, 37, 37], ![54, 54, 126, 450, 450], 6544985/10^8, 325082480/10^8⟩
theorem cell8726_ok : cell8726.linearCheck = true ∨ cell8726.check = true :=
  Or.inl (by decide +kernel)

def cell8727 : QuadraticCell :=
  ⟨48, ![4, 4, 11, 36, 36], ![54, 54, 138, 438, 438], 6544985/10^8, 286139188/10^8⟩
theorem cell8727_ok : cell8727.linearCheck = true ∨ cell8727.check = true :=
  Or.inl (by decide +kernel)

def cell8728 : QuadraticCell :=
  ⟨48, ![4, 4, 11, 36, 37], ![54, 54, 138, 438, 450], 6544985/10^8, 299167711/10^8⟩
theorem cell8728_ok : cell8728.linearCheck = true ∨ cell8728.check = true :=
  Or.inl (by decide +kernel)

def cell8729 : QuadraticCell :=
  ⟨48, ![4, 4, 11, 37, 37], ![54, 54, 138, 450, 450], 6544985/10^8, 312200591/10^8⟩
theorem cell8729_ok : cell8729.linearCheck = true ∨ cell8729.check = true :=
  Or.inl (by decide +kernel)

def cell8730 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 32, 34], ![54, 54, 150, 390, 414], 6544985/10^8, 197376154/10^8⟩
theorem cell8730_ok : cell8730.linearCheck = true ∨ cell8730.check = true :=
  Or.inl (by decide +kernel)

def cell8731 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 32, 35], ![54, 54, 150, 390, 426], 6544985/10^8, 210079979/10^8⟩
theorem cell8731_ok : cell8731.linearCheck = true ∨ cell8731.check = true :=
  Or.inl (by decide +kernel)

def cell8732 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 33, 34], ![54, 54, 150, 402, 414], 6544985/10^8, 208888753/10^8⟩
theorem cell8732_ok : cell8732.linearCheck = true ∨ cell8732.check = true :=
  Or.inl (by decide +kernel)

def cell8733 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 36, 37], ![54, 54, 150, 438, 450], 6544985/10^8, 286100076/10^8⟩
theorem cell8733_ok : cell8733.linearCheck = true ∨ cell8733.check = true :=
  Or.inl (by decide +kernel)

def cell8734 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 36, 38], ![54, 54, 150, 438, 462], 6544985/10^8, 298889298/10^8⟩
theorem cell8734_ok : cell8734.linearCheck = true ∨ cell8734.check = true :=
  Or.inl (by decide +kernel)

def cell8735 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 36, 39], ![54, 54, 150, 438, 474], 6544985/10^8, 311261161/10^8⟩
theorem cell8735_ok : cell8735.linearCheck = true ∨ cell8735.check = true :=
  Or.inl (by decide +kernel)

def cell8736 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 37, 37], ![54, 54, 150, 450, 450], 6544985/10^8, 299135196/10^8⟩
theorem cell8736_ok : cell8736.linearCheck = true ∨ cell8736.check = true :=
  Or.inl (by decide +kernel)

def cell8737 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 37, 38], ![54, 54, 150, 450, 462], 6544985/10^8, 311933811/10^8⟩
theorem cell8737_ok : cell8737.linearCheck = true ∨ cell8737.check = true :=
  Or.inl (by decide +kernel)

def cell8738 : QuadraticCell :=
  ⟨48, ![4, 4, 12, 37, 39], ![54, 54, 150, 450, 474], 6544985/10^8, 324317662/10^8⟩
theorem cell8738_ok : cell8738.linearCheck = true ∨ cell8738.check = true :=
  Or.inl (by decide +kernel)

def cell8739 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 32, 34], ![54, 54, 162, 390, 414], 6544985/10^8, 184296790/10^8⟩
theorem cell8739_ok : cell8739.linearCheck = true ∨ cell8739.check = true :=
  Or.inl (by decide +kernel)

def cell8740 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 32, 35], ![54, 54, 162, 390, 426], 6544985/10^8, 197005109/10^8⟩
theorem cell8740_ok : cell8740.linearCheck = true ∨ cell8740.check = true :=
  Or.inl (by decide +kernel)

def cell8741 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 33, 34], ![54, 54, 162, 402, 414], 6544985/10^8, 195821636/10^8⟩
theorem cell8741_ok : cell8741.linearCheck = true ∨ cell8741.check = true :=
  Or.inl (by decide +kernel)

def cell8742 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 33, 35], ![54, 54, 162, 402, 426], 6544985/10^8, 208620144/10^8⟩
theorem cell8742_ok : cell8742.linearCheck = true ∨ cell8742.check = true :=
  Or.inl (by decide +kernel)

def cell8743 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 34, 34], ![54, 54, 162, 414, 414], 6544985/10^8, 208175356/10^8⟩
theorem cell8743_ok : cell8743.linearCheck = true ∨ cell8743.check = true :=
  Or.inl (by decide +kernel)

def cell8744 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 36, 38], ![54, 54, 162, 438, 462], 6544985/10^8, 285848085/10^8⟩
theorem cell8744_ok : cell8744.linearCheck = true ∨ cell8744.check = true :=
  Or.inl (by decide +kernel)

def cell8745 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 36, 39], ![54, 54, 162, 438, 474], 6544985/10^8, 298206776/10^8⟩
theorem cell8745_ok : cell8745.linearCheck = true ∨ cell8745.check = true :=
  Or.inl (by decide +kernel)

def cell8746 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 37, 37], ![54, 54, 162, 450, 450], 6544985/10^8, 286100076/10^8⟩
theorem cell8746_ok : cell8746.linearCheck = true ∨ cell8746.check = true :=
  Or.inl (by decide +kernel)

def cell8747 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 37, 38], ![54, 54, 162, 450, 462], 6544985/10^8, 298889298/10^8⟩
theorem cell8747_ok : cell8747.linearCheck = true ∨ cell8747.check = true :=
  Or.inl (by decide +kernel)

def cell8748 : QuadraticCell :=
  ⟨48, ![4, 4, 13, 37, 39], ![54, 54, 162, 450, 474], 6544985/10^8, 311261161/10^8⟩
theorem cell8748_ok : cell8748.linearCheck = true ∨ cell8748.check = true :=
  Or.inl (by decide +kernel)

def cell8749 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 34, 34], ![54, 54, 174, 414, 414], 6544985/10^8, 195370380/10^8⟩
theorem cell8749_ok : cell8749.linearCheck = true ∨ cell8749.check = true :=
  Or.inl (by decide +kernel)

def cell8750 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 34, 35], ![54, 54, 174, 414, 426], 6544985/10^8, 208252150/10^8⟩
theorem cell8750_ok : cell8750.linearCheck = true ∨ cell8750.check = true :=
  Or.inl (by decide +kernel)

def cell8751 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 36, 39], ![54, 54, 174, 438, 474], 6544985/10^8, 285386970/10^8⟩
theorem cell8751_ok : cell8751.linearCheck = true ∨ cell8751.check = true :=
  Or.inl (by decide +kernel)

def cell8752 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 36, 40], ![54, 54, 174, 438, 486], 6544985/10^8, 297129095/10^8⟩
theorem cell8752_ok : cell8752.linearCheck = true ∨ cell8752.check = true :=
  Or.inl (by decide +kernel)

def cell8753 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 36, 41], ![54, 54, 174, 438, 498], 6544985/10^8, 308171613/10^8⟩
theorem cell8753_ok : cell8753.linearCheck = true ∨ cell8753.check = true :=
  Or.inl (by decide +kernel)

def cell8754 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 37, 38], ![54, 54, 174, 450, 462], 6544985/10^8, 286100076/10^8⟩
theorem cell8754_ok : cell8754.linearCheck = true ∨ cell8754.check = true :=
  Or.inl (by decide +kernel)

def cell8755 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 37, 39], ![54, 54, 174, 450, 474], 6544985/10^8, 298433701/10^8⟩
theorem cell8755_ok : cell8755.linearCheck = true ∨ cell8755.check = true :=
  Or.inl (by decide +kernel)

def cell8756 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 37, 40], ![54, 54, 174, 450, 486], 6544985/10^8, 310191565/10^8⟩
theorem cell8756_ok : cell8756.linearCheck = true ∨ cell8756.check = true :=
  Or.inl (by decide +kernel)

def cell8757 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 37, 41], ![54, 54, 174, 450, 498], 6544985/10^8, 321246339/10^8⟩
theorem cell8757_ok : cell8757.linearCheck = true ∨ cell8757.check = true :=
  Or.inl (by decide +kernel)

def cell8758 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 38, 38], ![54, 54, 174, 462, 462], 6544985/10^8, 298889298/10^8⟩
theorem cell8758_ok : cell8758.linearCheck = true ∨ cell8758.check = true :=
  Or.inl (by decide +kernel)

def cell8759 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 38, 39], ![54, 54, 174, 462, 474], 6544985/10^8, 311261161/10^8⟩
theorem cell8759_ok : cell8759.linearCheck = true ∨ cell8759.check = true :=
  Or.inl (by decide +kernel)

def cell8760 : QuadraticCell :=
  ⟨48, ![4, 4, 14, 39, 39], ![54, 54, 174, 474, 474], 6544985/10^8, 323688762/10^8⟩
theorem cell8760_ok : cell8760.linearCheck = true ∨ cell8760.check = true :=
  Or.inl (by decide +kernel)

def cell8761 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 34, 34], ![54, 54, 186, 414, 414], 6544985/10^8, 183105897/10^8⟩
theorem cell8761_ok : cell8761.linearCheck = true ∨ cell8761.check = true :=
  Or.inl (by decide +kernel)

def cell8762 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 34, 35], ![54, 54, 186, 414, 426], 6544985/10^8, 196037709/10^8⟩
theorem cell8762_ok : cell8762.linearCheck = true ∨ cell8762.check = true :=
  Or.inl (by decide +kernel)

def cell8763 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 34, 36], ![54, 54, 186, 414, 438], 6544985/10^8, 209116959/10^8⟩
theorem cell8763_ok : cell8763.linearCheck = true ∨ cell8763.check = true :=
  Or.inl (by decide +kernel)

def cell8764 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 35, 35], ![54, 54, 186, 426, 426], 6544985/10^8, 208988044/10^8⟩
theorem cell8764_ok : cell8764.linearCheck = true ∨ cell8764.check = true :=
  Or.inl (by decide +kernel)

def cell8765 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 36, 40], ![54, 54, 186, 438, 486], 6544985/10^8, 284723630/10^8⟩
theorem cell8765_ok : cell8765.linearCheck = true ∨ cell8765.check = true :=
  Or.inl (by decide +kernel)

def cell8766 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 36, 41], ![54, 54, 186, 438, 498], 6544985/10^8, 295670501/10^8⟩
theorem cell8766_ok : cell8766.linearCheck = true ∨ cell8766.check = true :=
  Or.inl (by decide +kernel)

def cell8767 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 37, 39], ![54, 54, 186, 450, 474], 6544985/10^8, 286100076/10^8⟩
theorem cell8767_ok : cell8767.linearCheck = true ∨ cell8767.check = true :=
  Or.inl (by decide +kernel)

def cell8768 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 37, 40], ![54, 54, 186, 450, 486], 6544985/10^8, 297775266/10^8⟩
theorem cell8768_ok : cell8768.linearCheck = true ∨ cell8768.check = true :=
  Or.inl (by decide +kernel)

def cell8769 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 37, 41], ![54, 54, 186, 450, 498], 6544985/10^8, 308739318/10^8⟩
theorem cell8769_ok : cell8769.linearCheck = true ∨ cell8769.check = true :=
  Or.inl (by decide +kernel)

def cell8770 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 38, 38], ![54, 54, 186, 462, 462], 6544985/10^8, 286580389/10^8⟩
theorem cell8770_ok : cell8770.linearCheck = true ∨ cell8770.check = true :=
  Or.inl (by decide +kernel)

def cell8771 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 38, 39], ![54, 54, 186, 462, 474], 6544985/10^8, 298889298/10^8⟩
theorem cell8771_ok : cell8771.linearCheck = true ∨ cell8771.check = true :=
  Or.inl (by decide +kernel)

def cell8772 : QuadraticCell :=
  ⟨48, ![4, 4, 15, 39, 39], ![54, 54, 186, 474, 474], 6544985/10^8, 311261161/10^8⟩
theorem cell8772_ok : cell8772.linearCheck = true ∨ cell8772.check = true :=
  Or.inl (by decide +kernel)

def cell8773 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 34, 36], ![54, 54, 198, 414, 438], 6544985/10^8, 197801006/10^8⟩
theorem cell8773_ok : cell8773.linearCheck = true ∨ cell8773.check = true :=
  Or.inl (by decide +kernel)

def cell8774 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 34, 37], ![54, 54, 198, 414, 450], 6544985/10^8, 210745429/10^8⟩
theorem cell8774_ok : cell8774.linearCheck = true ∨ cell8774.check = true :=
  Or.inl (by decide +kernel)

def cell8775 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 35, 36], ![54, 54, 198, 426, 438], 6544985/10^8, 210803807/10^8⟩
theorem cell8775_ok : cell8775.linearCheck = true ∨ cell8775.check = true :=
  Or.inl (by decide +kernel)

def cell8776 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 36, 41], ![54, 54, 198, 438, 498], 6544985/10^8, 283868048/10^8⟩
theorem cell8776_ok : cell8776.linearCheck = true ∨ cell8776.check = true :=
  Or.inl (by decide +kernel)

def cell8777 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 37, 39], ![54, 54, 198, 450, 474], 6544985/10^8, 274551641/10^8⟩
theorem cell8777_ok : cell8777.linearCheck = true ∨ cell8777.check = true :=
  Or.inr (by decide +kernel)

def cell8778 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 37, 40], ![54, 54, 198, 450, 486], 6544985/10^8, 286100076/10^8⟩
theorem cell8778_ok : cell8778.linearCheck = true ∨ cell8778.check = true :=
  Or.inl (by decide +kernel)

def cell8779 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 37, 41], ![54, 54, 198, 450, 498], 6544985/10^8, 296923952/10^8⟩
theorem cell8779_ok : cell8779.linearCheck = true ∨ cell8779.check = true :=
  Or.inl (by decide +kernel)

def cell8780 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 38, 38], ![54, 54, 198, 462, 462], 6544985/10^8, 275067996/10^8⟩
theorem cell8780_ok : cell8780.linearCheck = true ∨ cell8780.check = true :=
  Or.inr (by decide +kernel)

def cell8781 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 38, 39], ![54, 54, 198, 462, 474], 6544985/10^8, 287279685/10^8⟩
theorem cell8781_ok : cell8781.linearCheck = true ∨ cell8781.check = true :=
  Or.inl (by decide +kernel)

def cell8782 : QuadraticCell :=
  ⟨48, ![4, 4, 16, 39, 39], ![54, 54, 198, 474, 474], 6544985/10^8, 299564747/10^8⟩
theorem cell8782_ok : cell8782.linearCheck = true ∨ cell8782.check = true :=
  Or.inl (by decide +kernel)

def cell8783 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 34, 36], ![54, 54, 210, 414, 438], 6544985/10^8, 187747241/10^8⟩
theorem cell8783_ok : cell8783.linearCheck = true ∨ cell8783.check = true :=
  Or.inl (by decide +kernel)

def cell8784 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 34, 37], ![54, 54, 210, 414, 450], 6544985/10^8, 200601759/10^8⟩
theorem cell8784_ok : cell8784.linearCheck = true ∨ cell8784.check = true :=
  Or.inl (by decide +kernel)

def cell8785 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 35, 36], ![54, 54, 210, 426, 438], 6544985/10^8, 200798551/10^8⟩
theorem cell8785_ok : cell8785.linearCheck = true ∨ cell8785.check = true :=
  Or.inl (by decide +kernel)

def cell8786 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 35, 37], ![54, 54, 210, 426, 450], 6544985/10^8, 213641387/10^8⟩
theorem cell8786_ok : cell8786.linearCheck = true ∨ cell8786.check = true :=
  Or.inr (by decide +kernel)

def cell8787 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 36, 36], ![54, 54, 210, 438, 438], 6544985/10^8, 213852313/10^8⟩
theorem cell8787_ok : cell8787.linearCheck = true ∨ cell8787.check = true :=
  Or.inr (by decide +kernel)

def cell8788 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 36, 41], ![54, 54, 210, 438, 498], 6544985/10^8, 273069308/10^8⟩
theorem cell8788_ok : cell8788.linearCheck = true ∨ cell8788.check = true :=
  Or.inr (by decide +kernel)

def cell8789 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 37, 40], ![54, 54, 210, 450, 486], 6544985/10^8, 275472102/10^8⟩
theorem cell8789_ok : cell8789.linearCheck = true ∨ cell8789.check = true :=
  Or.inr (by decide +kernel)

def cell8790 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 37, 41], ![54, 54, 210, 450, 498], 6544985/10^8, 286100076/10^8⟩
theorem cell8790_ok : cell8790.linearCheck = true ∨ cell8790.check = true :=
  Or.inl (by decide +kernel)

def cell8791 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 38, 39], ![54, 54, 210, 462, 474], 6544985/10^8, 276738801/10^8⟩
theorem cell8791_ok : cell8791.linearCheck = true ∨ cell8791.check = true :=
  Or.inr (by decide +kernel)

def cell8792 : QuadraticCell :=
  ⟨48, ![4, 4, 17, 39, 39], ![54, 54, 210, 474, 474], 6544985/10^8, 288900051/10^8⟩
theorem cell8792_ok : cell8792.linearCheck = true ∨ cell8792.check = true :=
  Or.inl (by decide +kernel)

def cell8793 : QuadraticCell :=
  ⟨48, ![4, 4, 18, 18, 43], ![54, 54, 222, 222, 522], 6544985/10^8, 273420196/10^8⟩
theorem cell8793_ok : cell8793.linearCheck = true ∨ cell8793.check = true :=
  Or.inr (by decide +kernel)

def cell8794 : QuadraticCell :=
  ⟨48, ![4, 4, 18, 36, 36], ![54, 54, 222, 438, 438], 6544985/10^8, 205429016/10^8⟩
theorem cell8794_ok : cell8794.linearCheck = true ∨ cell8794.check = true :=
  Or.inl (by decide +kernel)

def cell8795 : QuadraticCell :=
  ⟨48, ![4, 4, 18, 36, 37], ![54, 54, 222, 438, 450], 6544985/10^8, 218154654/10^8⟩
theorem cell8795_ok : cell8795.linearCheck = true ∨ cell8795.check = true :=
  Or.inr (by decide +kernel)

def cell8796 : QuadraticCell :=
  ⟨48, ![4, 4, 19, 36, 36], ![54, 54, 234, 438, 438], 6544985/10^8, 198966638/10^8⟩
theorem cell8796_ok : cell8796.linearCheck = true ∨ cell8796.check = true :=
  Or.inl (by decide +kernel)

def cell8797 : QuadraticCell :=
  ⟨48, ![4, 4, 19, 36, 37], ![54, 54, 234, 438, 450], 6544985/10^8, 211509148/10^8⟩
theorem cell8797_ok : cell8797.linearCheck = true ∨ cell8797.check = true :=
  Or.inl (by decide +kernel)

def cell8798 : QuadraticCell :=
  ⟨48, ![4, 4, 20, 20, 42], ![54, 54, 246, 246, 510], 6544985/10^8, 210086648/10^8⟩
theorem cell8798_ok : cell8798.linearCheck = true ∨ cell8798.check = true :=
  Or.inl (by decide +kernel)

def cell8799 : QuadraticCell :=
  ⟨48, ![4, 4, 20, 21, 42], ![54, 54, 246, 258, 510], 6544985/10^8, 198631865/10^8⟩
theorem cell8799_ok : cell8799.linearCheck = true ∨ cell8799.check = true :=
  Or.inl (by decide +kernel)

def cell8800 : QuadraticCell :=
  ⟨48, ![4, 4, 20, 21, 43], ![54, 54, 246, 258, 522], 6544985/10^8, 211306609/10^8⟩
theorem cell8800_ok : cell8800.linearCheck = true ∨ cell8800.check = true :=
  Or.inl (by decide +kernel)

def cell8801 : QuadraticCell :=
  ⟨48, ![4, 4, 20, 36, 36], ![54, 54, 246, 438, 438], 6544985/10^8, 194775396/10^8⟩
theorem cell8801_ok : cell8801.linearCheck = true ∨ cell8801.check = true :=
  Or.inl (by decide +kernel)

def cell8802 : QuadraticCell :=
  ⟨48, ![4, 4, 20, 36, 37], ![54, 54, 246, 438, 450], 6544985/10^8, 207068902/10^8⟩
theorem cell8802_ok : cell8802.linearCheck = true ∨ cell8802.check = true :=
  Or.inl (by decide +kernel)

def cell8803 : QuadraticCell :=
  ⟨48, ![4, 4, 20, 37, 37], ![54, 54, 246, 450, 450], 6544985/10^8, 219453436/10^8⟩
theorem cell8803_ok : cell8803.linearCheck = true ∨ cell8803.check = true :=
  Or.inr (by decide +kernel)

def cell8804 : QuadraticCell :=
  ⟨48, ![4, 4, 21, 21, 42], ![54, 54, 258, 258, 510], 6544985/10^8, 187390079/10^8⟩
theorem cell8804_ok : cell8804.linearCheck = true ∨ cell8804.check = true :=
  Or.inl (by decide +kernel)

def cell8805 : QuadraticCell :=
  ⟨48, ![4, 4, 21, 21, 43], ![54, 54, 258, 258, 522], 6544985/10^8, 199950898/10^8⟩
theorem cell8805_ok : cell8805.linearCheck = true ∨ cell8805.check = true :=
  Or.inl (by decide +kernel)

def cell8806 : QuadraticCell :=
  ⟨48, ![4, 4, 21, 36, 36], ![54, 54, 258, 438, 438], 6544985/10^8, 193076442/10^8⟩
theorem cell8806_ok : cell8806.linearCheck = true ∨ cell8806.check = true :=
  Or.inl (by decide +kernel)

def cell8807 : QuadraticCell :=
  ⟨48, ![4, 4, 21, 36, 37], ![54, 54, 258, 438, 450], 6544985/10^8, 205054834/10^8⟩
theorem cell8807_ok : cell8807.linearCheck = true ∨ cell8807.check = true :=
  Or.inl (by decide +kernel)

def cell8808 : QuadraticCell :=
  ⟨48, ![4, 4, 21, 37, 37], ![54, 54, 258, 450, 450], 6544985/10^8, 217160454/10^8⟩
theorem cell8808_ok : cell8808.linearCheck = true ∨ cell8808.check = true :=
  Or.inr (by decide +kernel)

def cell8809 : QuadraticCell :=
  ⟨48, ![4, 5, 5, 20, 20], ![54, 66, 66, 246, 246], 6544985/10^8, 316024043/10^8⟩
theorem cell8809_ok : cell8809.linearCheck = true ∨ cell8809.check = true :=
  Or.inl (by decide +kernel)

def cell8810 : QuadraticCell :=
  ⟨48, ![4, 5, 5, 20, 21], ![54, 66, 66, 246, 258], 6544985/10^8, 303036390/10^8⟩
theorem cell8810_ok : cell8810.linearCheck = true ∨ cell8810.check = true :=
  Or.inl (by decide +kernel)

def cell8811 : QuadraticCell :=
  ⟨48, ![4, 5, 5, 21, 21], ![54, 66, 66, 258, 258], 6544985/10^8, 290057094/10^8⟩
theorem cell8811_ok : cell8811.linearCheck = true ∨ cell8811.check = true :=
  Or.inl (by decide +kernel)

def cell8812 : QuadraticCell :=
  ⟨48, ![4, 5, 6, 20, 22], ![54, 66, 78, 246, 270], 6544985/10^8, 294019317/10^8⟩
theorem cell8812_ok : cell8812.linearCheck = true ∨ cell8812.check = true :=
  Or.inl (by decide +kernel)

def cell8813 : QuadraticCell :=
  ⟨48, ![4, 5, 6, 20, 23], ![54, 66, 78, 246, 282], 6544985/10^8, 281776318/10^8⟩
theorem cell8813_ok : cell8813.linearCheck = true ∨ cell8813.check = true :=
  Or.inl (by decide +kernel)

def cell8814 : QuadraticCell :=
  ⟨48, ![4, 5, 6, 21, 22], ![54, 66, 78, 258, 270], 6544985/10^8, 280994206/10^8⟩
theorem cell8814_ok : cell8814.linearCheck = true ∨ cell8814.check = true :=
  Or.inl (by decide +kernel)

def cell8815 : QuadraticCell :=
  ⟨48, ![4, 5, 6, 21, 23], ![54, 66, 78, 258, 282], 6544985/10^8, 268772811/10^8⟩
theorem cell8815_ok : cell8815.linearCheck = true ∨ cell8815.check = true :=
  Or.inr (by decide +kernel)

def cell8816 : QuadraticCell :=
  ⟨48, ![4, 5, 6, 23, 25], ![54, 66, 78, 282, 306], 6544985/10^8, 222992045/10^8⟩
theorem cell8816_ok : cell8816.linearCheck = true ∨ cell8816.check = true :=
  Or.inr (by decide +kernel)

def cell8817 : QuadraticCell :=
  ⟨48, ![4, 5, 7, 20, 22], ![54, 66, 90, 246, 270], 6544985/10^8, 296534531/10^8⟩
theorem cell8817_ok : cell8817.linearCheck = true ∨ cell8817.check = true :=
  Or.inl (by decide +kernel)

def cell8818 : QuadraticCell :=
  ⟨48, ![4, 5, 7, 20, 23], ![54, 66, 90, 246, 282], 6544985/10^8, 284098856/10^8⟩
theorem cell8818_ok : cell8818.linearCheck = true ∨ cell8818.check = true :=
  Or.inl (by decide +kernel)

def cell8819 : QuadraticCell :=
  ⟨48, ![4, 5, 7, 21, 22], ![54, 66, 90, 258, 270], 6544985/10^8, 283468772/10^8⟩
theorem cell8819_ok : cell8819.linearCheck = true ∨ cell8819.check = true :=
  Or.inl (by decide +kernel)

def cell8820 : QuadraticCell :=
  ⟨48, ![4, 5, 7, 21, 23], ![54, 66, 90, 258, 282], 6544985/10^8, 271043394/10^8⟩
theorem cell8820_ok : cell8820.linearCheck = true ∨ cell8820.check = true :=
  Or.inr (by decide +kernel)

def cell8821 : QuadraticCell :=
  ⟨48, ![4, 5, 7, 23, 25], ![54, 66, 90, 282, 306], 6544985/10^8, 224050872/10^8⟩
theorem cell8821_ok : cell8821.linearCheck = true ∨ cell8821.check = true :=
  Or.inr (by decide +kernel)

def cell8822 : QuadraticCell :=
  ⟨48, ![4, 5, 10, 36, 36], ![54, 66, 126, 438, 438], 6544985/10^8, 291607150/10^8⟩
theorem cell8822_ok : cell8822.linearCheck = true ∨ cell8822.check = true :=
  Or.inl (by decide +kernel)

def cell8823 : QuadraticCell :=
  ⟨48, ![4, 5, 10, 36, 37], ![54, 66, 126, 438, 450], 6544985/10^8, 304663514/10^8⟩
theorem cell8823_ok : cell8823.linearCheck = true ∨ cell8823.check = true :=
  Or.inl (by decide +kernel)

def cell8824 : QuadraticCell :=
  ⟨48, ![4, 5, 10, 37, 37], ![54, 66, 126, 450, 450], 6544985/10^8, 317721873/10^8⟩
theorem cell8824_ok : cell8824.linearCheck = true ∨ cell8824.check = true :=
  Or.inl (by decide +kernel)

def cell8825 : QuadraticCell :=
  ⟨48, ![4, 5, 11, 36, 36], ![54, 66, 138, 438, 438], 6544985/10^8, 278798110/10^8⟩
theorem cell8825_ok : cell8825.linearCheck = true ∨ cell8825.check = true :=
  Or.inl (by decide +kernel)

def cell8826 : QuadraticCell :=
  ⟨48, ![4, 5, 11, 36, 37], ![54, 66, 138, 438, 450], 6544985/10^8, 291861214/10^8⟩
theorem cell8826_ok : cell8826.linearCheck = true ∨ cell8826.check = true :=
  Or.inl (by decide +kernel)

def cell8827 : QuadraticCell :=
  ⟨48, ![4, 5, 11, 37, 37], ![54, 66, 138, 450, 450], 6544985/10^8, 304925819/10^8⟩
theorem cell8827_ok : cell8827.linearCheck = true ∨ cell8827.check = true :=
  Or.inl (by decide +kernel)

def cell8828 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 32, 34], ![54, 66, 150, 390, 414], 6544985/10^8, 191015346/10^8⟩
theorem cell8828_ok : cell8828.linearCheck = true ∨ cell8828.check = true :=
  Or.inl (by decide +kernel)

def cell8829 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 32, 35], ![54, 66, 150, 390, 426], 6544985/10^8, 203521836/10^8⟩
theorem cell8829_ok : cell8829.linearCheck = true ∨ cell8829.check = true :=
  Or.inl (by decide +kernel)

def cell8830 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 33, 34], ![54, 66, 150, 402, 414], 6544985/10^8, 202157534/10^8⟩
theorem cell8830_ok : cell8830.linearCheck = true ∨ cell8830.check = true :=
  Or.inl (by decide +kernel)

def cell8831 : QuadraticCell :=
  ⟨48, ![4, 5, 12, 33, 35], ![54, 66, 150, 402, 426], 6544985/10^8, 214784751/10^8⟩
theorem cell8831_ok : cell8831.linearCheck = true ∨ cell8831.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell8448, cell8449, cell8450, cell8451, cell8452, cell8453, cell8454, cell8455, cell8456, cell8457, cell8458, cell8459]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8448_ok
  · exact cell8449_ok
  · exact cell8450_ok
  · exact cell8451_ok
  · exact cell8452_ok
  · exact cell8453_ok
  · exact cell8454_ok
  · exact cell8455_ok
  · exact cell8456_ok
  · exact cell8457_ok
  · exact cell8458_ok
  · exact cell8459_ok

def part1 : List QuadraticCell := [cell8460, cell8461, cell8462, cell8463, cell8464, cell8465, cell8466, cell8467, cell8468, cell8469, cell8470, cell8471]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8460_ok
  · exact cell8461_ok
  · exact cell8462_ok
  · exact cell8463_ok
  · exact cell8464_ok
  · exact cell8465_ok
  · exact cell8466_ok
  · exact cell8467_ok
  · exact cell8468_ok
  · exact cell8469_ok
  · exact cell8470_ok
  · exact cell8471_ok

def part2 : List QuadraticCell := [cell8472, cell8473, cell8474, cell8475, cell8476, cell8477, cell8478, cell8479, cell8480, cell8481, cell8482, cell8483]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8472_ok
  · exact cell8473_ok
  · exact cell8474_ok
  · exact cell8475_ok
  · exact cell8476_ok
  · exact cell8477_ok
  · exact cell8478_ok
  · exact cell8479_ok
  · exact cell8480_ok
  · exact cell8481_ok
  · exact cell8482_ok
  · exact cell8483_ok

def part3 : List QuadraticCell := [cell8484, cell8485, cell8486, cell8487, cell8488, cell8489, cell8490, cell8491, cell8492, cell8493, cell8494, cell8495]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8484_ok
  · exact cell8485_ok
  · exact cell8486_ok
  · exact cell8487_ok
  · exact cell8488_ok
  · exact cell8489_ok
  · exact cell8490_ok
  · exact cell8491_ok
  · exact cell8492_ok
  · exact cell8493_ok
  · exact cell8494_ok
  · exact cell8495_ok

def part4 : List QuadraticCell := [cell8496, cell8497, cell8498, cell8499, cell8500, cell8501, cell8502, cell8503, cell8504, cell8505, cell8506, cell8507]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8496_ok
  · exact cell8497_ok
  · exact cell8498_ok
  · exact cell8499_ok
  · exact cell8500_ok
  · exact cell8501_ok
  · exact cell8502_ok
  · exact cell8503_ok
  · exact cell8504_ok
  · exact cell8505_ok
  · exact cell8506_ok
  · exact cell8507_ok

def part5 : List QuadraticCell := [cell8508, cell8509, cell8510, cell8511, cell8512, cell8513, cell8514, cell8515, cell8516, cell8517, cell8518, cell8519]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8508_ok
  · exact cell8509_ok
  · exact cell8510_ok
  · exact cell8511_ok
  · exact cell8512_ok
  · exact cell8513_ok
  · exact cell8514_ok
  · exact cell8515_ok
  · exact cell8516_ok
  · exact cell8517_ok
  · exact cell8518_ok
  · exact cell8519_ok

def part6 : List QuadraticCell := [cell8520, cell8521, cell8522, cell8523, cell8524, cell8525, cell8526, cell8527, cell8528, cell8529, cell8530, cell8531]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8520_ok
  · exact cell8521_ok
  · exact cell8522_ok
  · exact cell8523_ok
  · exact cell8524_ok
  · exact cell8525_ok
  · exact cell8526_ok
  · exact cell8527_ok
  · exact cell8528_ok
  · exact cell8529_ok
  · exact cell8530_ok
  · exact cell8531_ok

def part7 : List QuadraticCell := [cell8532, cell8533, cell8534, cell8535, cell8536, cell8537, cell8538, cell8539, cell8540, cell8541, cell8542, cell8543]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8532_ok
  · exact cell8533_ok
  · exact cell8534_ok
  · exact cell8535_ok
  · exact cell8536_ok
  · exact cell8537_ok
  · exact cell8538_ok
  · exact cell8539_ok
  · exact cell8540_ok
  · exact cell8541_ok
  · exact cell8542_ok
  · exact cell8543_ok

def part8 : List QuadraticCell := [cell8544, cell8545, cell8546, cell8547, cell8548, cell8549, cell8550, cell8551, cell8552, cell8553, cell8554, cell8555]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8544_ok
  · exact cell8545_ok
  · exact cell8546_ok
  · exact cell8547_ok
  · exact cell8548_ok
  · exact cell8549_ok
  · exact cell8550_ok
  · exact cell8551_ok
  · exact cell8552_ok
  · exact cell8553_ok
  · exact cell8554_ok
  · exact cell8555_ok

def part9 : List QuadraticCell := [cell8556, cell8557, cell8558, cell8559, cell8560, cell8561, cell8562, cell8563, cell8564, cell8565, cell8566, cell8567]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8556_ok
  · exact cell8557_ok
  · exact cell8558_ok
  · exact cell8559_ok
  · exact cell8560_ok
  · exact cell8561_ok
  · exact cell8562_ok
  · exact cell8563_ok
  · exact cell8564_ok
  · exact cell8565_ok
  · exact cell8566_ok
  · exact cell8567_ok

def part10 : List QuadraticCell := [cell8568, cell8569, cell8570, cell8571, cell8572, cell8573, cell8574, cell8575, cell8576, cell8577, cell8578, cell8579]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8568_ok
  · exact cell8569_ok
  · exact cell8570_ok
  · exact cell8571_ok
  · exact cell8572_ok
  · exact cell8573_ok
  · exact cell8574_ok
  · exact cell8575_ok
  · exact cell8576_ok
  · exact cell8577_ok
  · exact cell8578_ok
  · exact cell8579_ok

def part11 : List QuadraticCell := [cell8580, cell8581, cell8582, cell8583, cell8584, cell8585, cell8586, cell8587, cell8588, cell8589, cell8590, cell8591]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8580_ok
  · exact cell8581_ok
  · exact cell8582_ok
  · exact cell8583_ok
  · exact cell8584_ok
  · exact cell8585_ok
  · exact cell8586_ok
  · exact cell8587_ok
  · exact cell8588_ok
  · exact cell8589_ok
  · exact cell8590_ok
  · exact cell8591_ok

def part12 : List QuadraticCell := [cell8592, cell8593, cell8594, cell8595, cell8596, cell8597, cell8598, cell8599, cell8600, cell8601, cell8602, cell8603]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8592_ok
  · exact cell8593_ok
  · exact cell8594_ok
  · exact cell8595_ok
  · exact cell8596_ok
  · exact cell8597_ok
  · exact cell8598_ok
  · exact cell8599_ok
  · exact cell8600_ok
  · exact cell8601_ok
  · exact cell8602_ok
  · exact cell8603_ok

def part13 : List QuadraticCell := [cell8604, cell8605, cell8606, cell8607, cell8608, cell8609, cell8610, cell8611, cell8612, cell8613, cell8614, cell8615]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8604_ok
  · exact cell8605_ok
  · exact cell8606_ok
  · exact cell8607_ok
  · exact cell8608_ok
  · exact cell8609_ok
  · exact cell8610_ok
  · exact cell8611_ok
  · exact cell8612_ok
  · exact cell8613_ok
  · exact cell8614_ok
  · exact cell8615_ok

def part14 : List QuadraticCell := [cell8616, cell8617, cell8618, cell8619, cell8620, cell8621, cell8622, cell8623, cell8624, cell8625, cell8626, cell8627]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8616_ok
  · exact cell8617_ok
  · exact cell8618_ok
  · exact cell8619_ok
  · exact cell8620_ok
  · exact cell8621_ok
  · exact cell8622_ok
  · exact cell8623_ok
  · exact cell8624_ok
  · exact cell8625_ok
  · exact cell8626_ok
  · exact cell8627_ok

def part15 : List QuadraticCell := [cell8628, cell8629, cell8630, cell8631, cell8632, cell8633, cell8634, cell8635, cell8636, cell8637, cell8638, cell8639]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8628_ok
  · exact cell8629_ok
  · exact cell8630_ok
  · exact cell8631_ok
  · exact cell8632_ok
  · exact cell8633_ok
  · exact cell8634_ok
  · exact cell8635_ok
  · exact cell8636_ok
  · exact cell8637_ok
  · exact cell8638_ok
  · exact cell8639_ok

def part16 : List QuadraticCell := [cell8640, cell8641, cell8642, cell8643, cell8644, cell8645, cell8646, cell8647, cell8648, cell8649, cell8650, cell8651]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8640_ok
  · exact cell8641_ok
  · exact cell8642_ok
  · exact cell8643_ok
  · exact cell8644_ok
  · exact cell8645_ok
  · exact cell8646_ok
  · exact cell8647_ok
  · exact cell8648_ok
  · exact cell8649_ok
  · exact cell8650_ok
  · exact cell8651_ok

def part17 : List QuadraticCell := [cell8652, cell8653, cell8654, cell8655, cell8656, cell8657, cell8658, cell8659, cell8660, cell8661, cell8662, cell8663]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8652_ok
  · exact cell8653_ok
  · exact cell8654_ok
  · exact cell8655_ok
  · exact cell8656_ok
  · exact cell8657_ok
  · exact cell8658_ok
  · exact cell8659_ok
  · exact cell8660_ok
  · exact cell8661_ok
  · exact cell8662_ok
  · exact cell8663_ok

def part18 : List QuadraticCell := [cell8664, cell8665, cell8666, cell8667, cell8668, cell8669, cell8670, cell8671, cell8672, cell8673, cell8674, cell8675]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8664_ok
  · exact cell8665_ok
  · exact cell8666_ok
  · exact cell8667_ok
  · exact cell8668_ok
  · exact cell8669_ok
  · exact cell8670_ok
  · exact cell8671_ok
  · exact cell8672_ok
  · exact cell8673_ok
  · exact cell8674_ok
  · exact cell8675_ok

def part19 : List QuadraticCell := [cell8676, cell8677, cell8678, cell8679, cell8680, cell8681, cell8682, cell8683, cell8684, cell8685, cell8686, cell8687]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8676_ok
  · exact cell8677_ok
  · exact cell8678_ok
  · exact cell8679_ok
  · exact cell8680_ok
  · exact cell8681_ok
  · exact cell8682_ok
  · exact cell8683_ok
  · exact cell8684_ok
  · exact cell8685_ok
  · exact cell8686_ok
  · exact cell8687_ok

def part20 : List QuadraticCell := [cell8688, cell8689, cell8690, cell8691, cell8692, cell8693, cell8694, cell8695, cell8696, cell8697, cell8698, cell8699]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8688_ok
  · exact cell8689_ok
  · exact cell8690_ok
  · exact cell8691_ok
  · exact cell8692_ok
  · exact cell8693_ok
  · exact cell8694_ok
  · exact cell8695_ok
  · exact cell8696_ok
  · exact cell8697_ok
  · exact cell8698_ok
  · exact cell8699_ok

def part21 : List QuadraticCell := [cell8700, cell8701, cell8702, cell8703, cell8704, cell8705, cell8706, cell8707, cell8708, cell8709, cell8710, cell8711]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8700_ok
  · exact cell8701_ok
  · exact cell8702_ok
  · exact cell8703_ok
  · exact cell8704_ok
  · exact cell8705_ok
  · exact cell8706_ok
  · exact cell8707_ok
  · exact cell8708_ok
  · exact cell8709_ok
  · exact cell8710_ok
  · exact cell8711_ok

def part22 : List QuadraticCell := [cell8712, cell8713, cell8714, cell8715, cell8716, cell8717, cell8718, cell8719, cell8720, cell8721, cell8722, cell8723]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8712_ok
  · exact cell8713_ok
  · exact cell8714_ok
  · exact cell8715_ok
  · exact cell8716_ok
  · exact cell8717_ok
  · exact cell8718_ok
  · exact cell8719_ok
  · exact cell8720_ok
  · exact cell8721_ok
  · exact cell8722_ok
  · exact cell8723_ok

def part23 : List QuadraticCell := [cell8724, cell8725, cell8726, cell8727, cell8728, cell8729, cell8730, cell8731, cell8732, cell8733, cell8734, cell8735]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8724_ok
  · exact cell8725_ok
  · exact cell8726_ok
  · exact cell8727_ok
  · exact cell8728_ok
  · exact cell8729_ok
  · exact cell8730_ok
  · exact cell8731_ok
  · exact cell8732_ok
  · exact cell8733_ok
  · exact cell8734_ok
  · exact cell8735_ok

def part24 : List QuadraticCell := [cell8736, cell8737, cell8738, cell8739, cell8740, cell8741, cell8742, cell8743, cell8744, cell8745, cell8746, cell8747]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8736_ok
  · exact cell8737_ok
  · exact cell8738_ok
  · exact cell8739_ok
  · exact cell8740_ok
  · exact cell8741_ok
  · exact cell8742_ok
  · exact cell8743_ok
  · exact cell8744_ok
  · exact cell8745_ok
  · exact cell8746_ok
  · exact cell8747_ok

def part25 : List QuadraticCell := [cell8748, cell8749, cell8750, cell8751, cell8752, cell8753, cell8754, cell8755, cell8756, cell8757, cell8758, cell8759]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8748_ok
  · exact cell8749_ok
  · exact cell8750_ok
  · exact cell8751_ok
  · exact cell8752_ok
  · exact cell8753_ok
  · exact cell8754_ok
  · exact cell8755_ok
  · exact cell8756_ok
  · exact cell8757_ok
  · exact cell8758_ok
  · exact cell8759_ok

def part26 : List QuadraticCell := [cell8760, cell8761, cell8762, cell8763, cell8764, cell8765, cell8766, cell8767, cell8768, cell8769, cell8770, cell8771]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8760_ok
  · exact cell8761_ok
  · exact cell8762_ok
  · exact cell8763_ok
  · exact cell8764_ok
  · exact cell8765_ok
  · exact cell8766_ok
  · exact cell8767_ok
  · exact cell8768_ok
  · exact cell8769_ok
  · exact cell8770_ok
  · exact cell8771_ok

def part27 : List QuadraticCell := [cell8772, cell8773, cell8774, cell8775, cell8776, cell8777, cell8778, cell8779, cell8780, cell8781, cell8782, cell8783]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8772_ok
  · exact cell8773_ok
  · exact cell8774_ok
  · exact cell8775_ok
  · exact cell8776_ok
  · exact cell8777_ok
  · exact cell8778_ok
  · exact cell8779_ok
  · exact cell8780_ok
  · exact cell8781_ok
  · exact cell8782_ok
  · exact cell8783_ok

def part28 : List QuadraticCell := [cell8784, cell8785, cell8786, cell8787, cell8788, cell8789, cell8790, cell8791, cell8792, cell8793, cell8794, cell8795]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8784_ok
  · exact cell8785_ok
  · exact cell8786_ok
  · exact cell8787_ok
  · exact cell8788_ok
  · exact cell8789_ok
  · exact cell8790_ok
  · exact cell8791_ok
  · exact cell8792_ok
  · exact cell8793_ok
  · exact cell8794_ok
  · exact cell8795_ok

def part29 : List QuadraticCell := [cell8796, cell8797, cell8798, cell8799, cell8800, cell8801, cell8802, cell8803, cell8804, cell8805, cell8806, cell8807]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8796_ok
  · exact cell8797_ok
  · exact cell8798_ok
  · exact cell8799_ok
  · exact cell8800_ok
  · exact cell8801_ok
  · exact cell8802_ok
  · exact cell8803_ok
  · exact cell8804_ok
  · exact cell8805_ok
  · exact cell8806_ok
  · exact cell8807_ok

def part30 : List QuadraticCell := [cell8808, cell8809, cell8810, cell8811, cell8812, cell8813, cell8814, cell8815, cell8816, cell8817, cell8818, cell8819]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8808_ok
  · exact cell8809_ok
  · exact cell8810_ok
  · exact cell8811_ok
  · exact cell8812_ok
  · exact cell8813_ok
  · exact cell8814_ok
  · exact cell8815_ok
  · exact cell8816_ok
  · exact cell8817_ok
  · exact cell8818_ok
  · exact cell8819_ok

def part31 : List QuadraticCell := [cell8820, cell8821, cell8822, cell8823, cell8824, cell8825, cell8826, cell8827, cell8828, cell8829, cell8830, cell8831]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell8820_ok
  · exact cell8821_ok
  · exact cell8822_ok
  · exact cell8823_ok
  · exact cell8824_ok
  · exact cell8825_ok
  · exact cell8826_ok
  · exact cell8827_ok
  · exact cell8828_ok
  · exact cell8829_ok
  · exact cell8830_ok
  · exact cell8831_ok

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
end Profiles48_8448_8832
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_8448_8832.all_physical
