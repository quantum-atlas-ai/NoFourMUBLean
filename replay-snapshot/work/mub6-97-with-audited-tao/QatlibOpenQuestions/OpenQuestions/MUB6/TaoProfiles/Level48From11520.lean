module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_11520_11860

def cell11520 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 28, 28], ![150, 150, 246, 342, 342], 6544985/10^8, 214913088/10^8⟩
theorem cell11520_ok : cell11520.linearCheck = true ∨ cell11520.check = true :=
  Or.inr (by decide +kernel)

def cell11521 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 28, 29], ![150, 150, 246, 342, 354], 6544985/10^8, 202267991/10^8⟩
theorem cell11521_ok : cell11521.linearCheck = true ∨ cell11521.check = true :=
  Or.inl (by decide +kernel)

def cell11522 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 29, 29], ![150, 150, 246, 354, 354], 6544985/10^8, 189681972/10^8⟩
theorem cell11522_ok : cell11522.linearCheck = true ∨ cell11522.check = true :=
  Or.inl (by decide +kernel)

def cell11523 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 26, 30], ![150, 150, 258, 318, 366], 6544985/10^8, 209359264/10^8⟩
theorem cell11523_ok : cell11523.linearCheck = true ∨ cell11523.check = true :=
  Or.inl (by decide +kernel)

def cell11524 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 26, 31], ![150, 150, 258, 318, 378], 6544985/10^8, 196280976/10^8⟩
theorem cell11524_ok : cell11524.linearCheck = true ∨ cell11524.check = true :=
  Or.inl (by decide +kernel)

def cell11525 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 27, 29], ![150, 150, 258, 330, 354], 6544985/10^8, 211142645/10^8⟩
theorem cell11525_ok : cell11525.linearCheck = true ∨ cell11525.check = true :=
  Or.inl (by decide +kernel)

def cell11526 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 27, 30], ![150, 150, 258, 330, 366], 6544985/10^8, 198267559/10^8⟩
theorem cell11526_ok : cell11526.linearCheck = true ∨ cell11526.check = true :=
  Or.inl (by decide +kernel)

def cell11527 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 27, 31], ![150, 150, 258, 330, 378], 6544985/10^8, 185206112/10^8⟩
theorem cell11527_ok : cell11527.linearCheck = true ∨ cell11527.check = true :=
  Or.inl (by decide +kernel)

def cell11528 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 28, 28], ![150, 150, 258, 342, 342], 6544985/10^8, 211764686/10^8⟩
theorem cell11528_ok : cell11528.linearCheck = true ∨ cell11528.check = true :=
  Or.inl (by decide +kernel)

def cell11529 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 28, 29], ![150, 150, 258, 342, 354], 6544985/10^8, 199349166/10^8⟩
theorem cell11529_ok : cell11529.linearCheck = true ∨ cell11529.check = true :=
  Or.inl (by decide +kernel)

def cell11530 : QuadraticCell :=
  ⟨48, ![12, 12, 21, 29, 29], ![150, 150, 258, 354, 354], 6544985/10^8, 187024338/10^8⟩
theorem cell11530_ok : cell11530.linearCheck = true ∨ cell11530.check = true :=
  Or.inl (by decide +kernel)

def cell11531 : QuadraticCell :=
  ⟨48, ![12, 12, 22, 28, 28], ![150, 150, 270, 342, 342], 6544985/10^8, 207717158/10^8⟩
theorem cell11531_ok : cell11531.linearCheck = true ∨ cell11531.check = true :=
  Or.inl (by decide +kernel)

def cell11532 : QuadraticCell :=
  ⟨48, ![12, 12, 22, 28, 29], ![150, 150, 270, 342, 354], 6544985/10^8, 195577470/10^8⟩
theorem cell11532_ok : cell11532.linearCheck = true ∨ cell11532.check = true :=
  Or.inl (by decide +kernel)

def cell11533 : QuadraticCell :=
  ⟨48, ![12, 12, 22, 29, 29], ![150, 150, 270, 354, 354], 6544985/10^8, 183567104/10^8⟩
theorem cell11533_ok : cell11533.linearCheck = true ∨ cell11533.check = true :=
  Or.inl (by decide +kernel)

def cell11534 : QuadraticCell :=
  ⟨48, ![12, 12, 23, 28, 28], ![150, 150, 282, 342, 342], 6544985/10^8, 202788296/10^8⟩
theorem cell11534_ok : cell11534.linearCheck = true ∨ cell11534.check = true :=
  Or.inl (by decide +kernel)

def cell11535 : QuadraticCell :=
  ⟨48, ![12, 12, 23, 28, 29], ![150, 150, 282, 342, 354], 6544985/10^8, 190969103/10^8⟩
theorem cell11535_ok : cell11535.linearCheck = true ∨ cell11535.check = true :=
  Or.inl (by decide +kernel)

def cell11536 : QuadraticCell :=
  ⟨48, ![12, 12, 23, 29, 29], ![150, 150, 282, 354, 354], 6544985/10^8, 179325148/10^8⟩
theorem cell11536_ok : cell11536.linearCheck = true ∨ cell11536.check = true :=
  Or.inl (by decide +kernel)

def cell11537 : QuadraticCell :=
  ⟨48, ![12, 13, 16, 28, 29], ![150, 162, 198, 342, 354], 6544985/10^8, 212200400/10^8⟩
theorem cell11537_ok : cell11537.linearCheck = true ∨ cell11537.check = true :=
  Or.inl (by decide +kernel)

def cell11538 : QuadraticCell :=
  ⟨48, ![12, 13, 16, 29, 29], ![150, 162, 198, 354, 354], 6544985/10^8, 199149755/10^8⟩
theorem cell11538_ok : cell11538.linearCheck = true ∨ cell11538.check = true :=
  Or.inl (by decide +kernel)

def cell11539 : QuadraticCell :=
  ⟨48, ![12, 13, 17, 28, 29], ![150, 162, 210, 342, 354], 6544985/10^8, 213457308/10^8⟩
theorem cell11539_ok : cell11539.linearCheck = true ∨ cell11539.check = true :=
  Or.inr (by decide +kernel)

def cell11540 : QuadraticCell :=
  ⟨48, ![12, 13, 17, 29, 29], ![150, 162, 210, 354, 354], 6544985/10^8, 200488497/10^8⟩
theorem cell11540_ok : cell11540.linearCheck = true ∨ cell11540.check = true :=
  Or.inl (by decide +kernel)

def cell11541 : QuadraticCell :=
  ⟨48, ![12, 13, 18, 26, 31], ![150, 162, 222, 318, 378], 6544985/10^8, 212136426/10^8⟩
theorem cell11541_ok : cell11541.linearCheck = true ∨ cell11541.check = true :=
  Or.inl (by decide +kernel)

def cell11542 : QuadraticCell :=
  ⟨48, ![12, 13, 18, 27, 30], ![150, 162, 222, 330, 366], 6544985/10^8, 213192188/10^8⟩
theorem cell11542_ok : cell11542.linearCheck = true ∨ cell11542.check = true :=
  Or.inr (by decide +kernel)

def cell11543 : QuadraticCell :=
  ⟨48, ![12, 13, 18, 27, 31], ![150, 162, 222, 330, 378], 6544985/10^8, 200167370/10^8⟩
theorem cell11543_ok : cell11543.linearCheck = true ∨ cell11543.check = true :=
  Or.inl (by decide +kernel)

def cell11544 : QuadraticCell :=
  ⟨48, ![12, 13, 18, 28, 29], ![150, 162, 222, 342, 354], 6544985/10^8, 213804002/10^8⟩
theorem cell11544_ok : cell11544.linearCheck = true ∨ cell11544.check = true :=
  Or.inr (by decide +kernel)

def cell11545 : QuadraticCell :=
  ⟨48, ![12, 13, 18, 29, 29], ![150, 162, 222, 354, 354], 6544985/10^8, 200968736/10^8⟩
theorem cell11545_ok : cell11545.linearCheck = true ∨ cell11545.check = true :=
  Or.inl (by decide +kernel)

def cell11546 : QuadraticCell :=
  ⟨48, ![12, 13, 19, 26, 31], ![150, 162, 234, 318, 378], 6544985/10^8, 210957770/10^8⟩
theorem cell11546_ok : cell11546.linearCheck = true ∨ cell11546.check = true :=
  Or.inl (by decide +kernel)

def cell11547 : QuadraticCell :=
  ⟨48, ![12, 13, 19, 27, 30], ![150, 162, 234, 330, 366], 6544985/10^8, 212422526/10^8⟩
theorem cell11547_ok : cell11547.linearCheck = true ∨ cell11547.check = true :=
  Or.inr (by decide +kernel)

def cell11548 : QuadraticCell :=
  ⟨48, ![12, 13, 19, 27, 31], ![150, 162, 234, 330, 378], 6544985/10^8, 199347427/10^8⟩
theorem cell11548_ok : cell11548.linearCheck = true ∨ cell11548.check = true :=
  Or.inl (by decide +kernel)

def cell11549 : QuadraticCell :=
  ⟨48, ![12, 13, 19, 28, 29], ![150, 162, 234, 342, 354], 6544985/10^8, 213238977/10^8⟩
theorem cell11549_ok : cell11549.linearCheck = true ∨ cell11549.check = true :=
  Or.inr (by decide +kernel)

def cell11550 : QuadraticCell :=
  ⟨48, ![12, 13, 19, 29, 29], ![150, 162, 234, 354, 354], 6544985/10^8, 200588415/10^8⟩
theorem cell11550_ok : cell11550.linearCheck = true ∨ cell11550.check = true :=
  Or.inl (by decide +kernel)

def cell11551 : QuadraticCell :=
  ⟨48, ![12, 13, 20, 26, 31], ![150, 162, 246, 318, 378], 6544985/10^8, 208878945/10^8⟩
theorem cell11551_ok : cell11551.linearCheck = true ∨ cell11551.check = true :=
  Or.inl (by decide +kernel)

def cell11552 : QuadraticCell :=
  ⟨48, ![12, 13, 20, 27, 30], ![150, 162, 246, 330, 366], 6544985/10^8, 210746808/10^8⟩
theorem cell11552_ok : cell11552.linearCheck = true ∨ cell11552.check = true :=
  Or.inl (by decide +kernel)

def cell11553 : QuadraticCell :=
  ⟨48, ![12, 13, 20, 27, 31], ![150, 162, 246, 330, 378], 6544985/10^8, 197673850/10^8⟩
theorem cell11553_ok : cell11553.linearCheck = true ∨ cell11553.check = true :=
  Or.inl (by decide +kernel)

def cell11554 : QuadraticCell :=
  ⟨48, ![12, 13, 20, 28, 29], ![150, 162, 246, 342, 354], 6544985/10^8, 211764686/10^8⟩
theorem cell11554_ok : cell11554.linearCheck = true ∨ cell11554.check = true :=
  Or.inl (by decide +kernel)

def cell11555 : QuadraticCell :=
  ⟨48, ![12, 13, 20, 29, 29], ![150, 162, 246, 354, 354], 6544985/10^8, 199349165/10^8⟩
theorem cell11555_ok : cell11555.linearCheck = true ∨ cell11555.check = true :=
  Or.inl (by decide +kernel)

def cell11556 : QuadraticCell :=
  ⟨48, ![12, 13, 21, 26, 30], ![150, 162, 258, 318, 366], 6544985/10^8, 218964724/10^8⟩
theorem cell11556_ok : cell11556.linearCheck = true ∨ cell11556.check = true :=
  Or.inr (by decide +kernel)

def cell11557 : QuadraticCell :=
  ⟨48, ![12, 13, 21, 26, 31], ![150, 162, 258, 318, 378], 6544985/10^8, 205908947/10^8⟩
theorem cell11557_ok : cell11557.linearCheck = true ∨ cell11557.check = true :=
  Or.inl (by decide +kernel)

def cell11558 : QuadraticCell :=
  ⟨48, ![12, 13, 21, 27, 30], ![150, 162, 258, 330, 366], 6544985/10^8, 208172295/10^8⟩
theorem cell11558_ok : cell11558.linearCheck = true ∨ cell11558.check = true :=
  Or.inl (by decide +kernel)

def cell11559 : QuadraticCell :=
  ⟨48, ![12, 13, 21, 27, 31], ![150, 162, 258, 330, 378], 6544985/10^8, 195153805/10^8⟩
theorem cell11559_ok : cell11559.linearCheck = true ∨ cell11559.check = true :=
  Or.inl (by decide +kernel)

def cell11560 : QuadraticCell :=
  ⟨48, ![12, 13, 21, 28, 29], ![150, 162, 258, 342, 354], 6544985/10^8, 209387523/10^8⟩
theorem cell11560_ok : cell11560.linearCheck = true ∨ cell11560.check = true :=
  Or.inl (by decide +kernel)

def cell11561 : QuadraticCell :=
  ⟨48, ![12, 13, 21, 29, 29], ![150, 162, 258, 354, 354], 6544985/10^8, 197256293/10^8⟩
theorem cell11561_ok : cell11561.linearCheck = true ∨ cell11561.check = true :=
  Or.inl (by decide +kernel)

def cell11562 : QuadraticCell :=
  ⟨48, ![12, 13, 22, 28, 28], ![150, 162, 270, 342, 342], 6544985/10^8, 218063114/10^8⟩
theorem cell11562_ok : cell11562.linearCheck = true ∨ cell11562.check = true :=
  Or.inr (by decide +kernel)

def cell11563 : QuadraticCell :=
  ⟨48, ![12, 13, 22, 28, 29], ![150, 162, 270, 342, 354], 6544985/10^8, 206117801/10^8⟩
theorem cell11563_ok : cell11563.linearCheck = true ∨ cell11563.check = true :=
  Or.inl (by decide +kernel)

def cell11564 : QuadraticCell :=
  ⟨48, ![12, 13, 22, 29, 29], ![150, 162, 270, 354, 354], 6544985/10^8, 194318758/10^8⟩
theorem cell11564_ok : cell11564.linearCheck = true ∨ cell11564.check = true :=
  Or.inl (by decide +kernel)

def cell11565 : QuadraticCell :=
  ⟨48, ![12, 13, 23, 28, 28], ![150, 162, 282, 342, 342], 6544985/10^8, 213580819/10^8⟩
theorem cell11565_ok : cell11565.linearCheck = true ∨ cell11565.check = true :=
  Or.inr (by decide +kernel)

def cell11566 : QuadraticCell :=
  ⟨48, ![12, 13, 23, 28, 29], ![150, 162, 282, 342, 354], 6544985/10^8, 201969722/10^8⟩
theorem cell11566_ok : cell11566.linearCheck = true ∨ cell11566.check = true :=
  Or.inl (by decide +kernel)

def cell11567 : QuadraticCell :=
  ⟨48, ![12, 13, 23, 29, 29], ![150, 162, 282, 354, 354], 6544985/10^8, 190549144/10^8⟩
theorem cell11567_ok : cell11567.linearCheck = true ∨ cell11567.check = true :=
  Or.inl (by decide +kernel)

def cell11568 : QuadraticCell :=
  ⟨48, ![12, 14, 18, 28, 30], ![150, 174, 222, 342, 366], 6544985/10^8, 208248854/10^8⟩
theorem cell11568_ok : cell11568.linearCheck = true ∨ cell11568.check = true :=
  Or.inl (by decide +kernel)

def cell11569 : QuadraticCell :=
  ⟨48, ![12, 14, 18, 28, 31], ![150, 174, 222, 342, 378], 6544985/10^8, 195170405/10^8⟩
theorem cell11569_ok : cell11569.linearCheck = true ∨ cell11569.check = true :=
  Or.inl (by decide +kernel)

def cell11570 : QuadraticCell :=
  ⟨48, ![12, 14, 18, 29, 30], ![150, 174, 222, 354, 366], 6544985/10^8, 195581667/10^8⟩
theorem cell11570_ok : cell11570.linearCheck = true ∨ cell11570.check = true :=
  Or.inl (by decide +kernel)

def cell11571 : QuadraticCell :=
  ⟨48, ![12, 14, 18, 29, 31], ![150, 174, 222, 354, 378], 6544985/10^8, 182501057/10^8⟩
theorem cell11571_ok : cell11571.linearCheck = true ∨ cell11571.check = true :=
  Or.inl (by decide +kernel)

def cell11572 : QuadraticCell :=
  ⟨48, ![12, 14, 19, 28, 30], ![150, 174, 234, 342, 366], 6544985/10^8, 208428530/10^8⟩
theorem cell11572_ok : cell11572.linearCheck = true ∨ cell11572.check = true :=
  Or.inl (by decide +kernel)

def cell11573 : QuadraticCell :=
  ⟨48, ![12, 14, 19, 28, 31], ![150, 174, 234, 342, 378], 6544985/10^8, 195362110/10^8⟩
theorem cell11573_ok : cell11573.linearCheck = true ∨ cell11573.check = true :=
  Or.inl (by decide +kernel)

def cell11574 : QuadraticCell :=
  ⟨48, ![12, 14, 19, 29, 30], ![150, 174, 234, 354, 366], 6544985/10^8, 195999043/10^8⟩
theorem cell11574_ok : cell11574.linearCheck = true ∨ cell11574.check = true :=
  Or.inl (by decide +kernel)

def cell11575 : QuadraticCell :=
  ⟨48, ![12, 14, 19, 29, 31], ![150, 174, 234, 354, 378], 6544985/10^8, 182948277/10^8⟩
theorem cell11575_ok : cell11575.linearCheck = true ∨ cell11575.check = true :=
  Or.inl (by decide +kernel)

def cell11576 : QuadraticCell :=
  ⟨48, ![12, 14, 20, 28, 30], ![150, 174, 246, 342, 366], 6544985/10^8, 207717159/10^8⟩
theorem cell11576_ok : cell11576.linearCheck = true ∨ cell11576.check = true :=
  Or.inl (by decide +kernel)

def cell11577 : QuadraticCell :=
  ⟨48, ![12, 14, 20, 28, 31], ![150, 174, 246, 342, 378], 6544985/10^8, 194717711/10^8⟩
theorem cell11577_ok : cell11577.linearCheck = true ∨ cell11577.check = true :=
  Or.inl (by decide +kernel)

def cell11578 : QuadraticCell :=
  ⟨48, ![12, 14, 20, 29, 30], ![150, 174, 246, 354, 366], 6544985/10^8, 195577471/10^8⟩
theorem cell11578_ok : cell11578.linearCheck = true ∨ cell11578.check = true :=
  Or.inl (by decide +kernel)

def cell11579 : QuadraticCell :=
  ⟨48, ![12, 14, 20, 29, 31], ![150, 174, 246, 354, 378], 6544985/10^8, 182618896/10^8⟩
theorem cell11579_ok : cell11579.linearCheck = true ∨ cell11579.check = true :=
  Or.inl (by decide +kernel)

def cell11580 : QuadraticCell :=
  ⟨48, ![12, 14, 21, 28, 30], ![150, 174, 258, 342, 366], 6544985/10^8, 206117803/10^8⟩
theorem cell11580_ok : cell11580.linearCheck = true ∨ cell11580.check = true :=
  Or.inl (by decide +kernel)

def cell11581 : QuadraticCell :=
  ⟨48, ![12, 14, 21, 28, 31], ![150, 174, 258, 342, 378], 6544985/10^8, 193239971/10^8⟩
theorem cell11581_ok : cell11581.linearCheck = true ∨ cell11581.check = true :=
  Or.inl (by decide +kernel)

def cell11582 : QuadraticCell :=
  ⟨48, ![12, 14, 21, 29, 30], ![150, 174, 258, 354, 366], 6544985/10^8, 194318760/10^8⟩
theorem cell11582_ok : cell11582.linearCheck = true ∨ cell11582.check = true :=
  Or.inl (by decide +kernel)

def cell11583 : QuadraticCell :=
  ⟨48, ![12, 14, 21, 29, 31], ![150, 174, 258, 354, 378], 6544985/10^8, 181514362/10^8⟩
theorem cell11583_ok : cell11583.linearCheck = true ∨ cell11583.check = true :=
  Or.inl (by decide +kernel)

def cell11584 : QuadraticCell :=
  ⟨48, ![12, 14, 22, 28, 30], ![150, 174, 270, 342, 366], 6544985/10^8, 203637343/10^8⟩
theorem cell11584_ok : cell11584.linearCheck = true ∨ cell11584.check = true :=
  Or.inl (by decide +kernel)

def cell11585 : QuadraticCell :=
  ⟨48, ![12, 14, 22, 28, 31], ![150, 174, 270, 342, 378], 6544985/10^8, 190935229/10^8⟩
theorem cell11585_ok : cell11585.linearCheck = true ∨ cell11585.check = true :=
  Or.inl (by decide +kernel)

def cell11586 : QuadraticCell :=
  ⟨48, ![12, 14, 22, 29, 30], ![150, 174, 270, 354, 366], 6544985/10^8, 192228304/10^8⟩
theorem cell11586_ok : cell11586.linearCheck = true ∨ cell11586.check = true :=
  Or.inl (by decide +kernel)

def cell11587 : QuadraticCell :=
  ⟨48, ![12, 14, 22, 29, 31], ![150, 174, 270, 354, 378], 6544985/10^8, 179639529/10^8⟩
theorem cell11587_ok : cell11587.linearCheck = true ∨ cell11587.check = true :=
  Or.inl (by decide +kernel)

def cell11588 : QuadraticCell :=
  ⟨48, ![12, 14, 23, 28, 30], ![150, 174, 282, 342, 366], 6544985/10^8, 200286460/10^8⟩
theorem cell11588_ok : cell11588.linearCheck = true ∨ cell11588.check = true :=
  Or.inl (by decide +kernel)

def cell11589 : QuadraticCell :=
  ⟨48, ![12, 14, 23, 28, 31], ![150, 174, 282, 342, 378], 6544985/10^8, 187813373/10^8⟩
theorem cell11589_ok : cell11589.linearCheck = true ∨ cell11589.check = true :=
  Or.inl (by decide +kernel)

def cell11590 : QuadraticCell :=
  ⟨48, ![12, 14, 23, 29, 30], ![150, 174, 282, 354, 366], 6544985/10^8, 189315069/10^8⟩
theorem cell11590_ok : cell11590.linearCheck = true ∨ cell11590.check = true :=
  Or.inl (by decide +kernel)

def cell11591 : QuadraticCell :=
  ⟨48, ![12, 14, 23, 29, 31], ![150, 174, 282, 354, 378], 6544985/10^8, 177002649/10^8⟩
theorem cell11591_ok : cell11591.linearCheck = true ∨ cell11591.check = true :=
  Or.inl (by decide +kernel)

def cell11592 : QuadraticCell :=
  ⟨48, ![12, 15, 18, 28, 30], ![150, 186, 222, 342, 366], 6544985/10^8, 214892870/10^8⟩
theorem cell11592_ok : cell11592.linearCheck = true ∨ cell11592.check = true :=
  Or.inr (by decide +kernel)

def cell11593 : QuadraticCell :=
  ⟨48, ![12, 15, 18, 28, 31], ![150, 186, 222, 342, 378], 6544985/10^8, 201821071/10^8⟩
theorem cell11593_ok : cell11593.linearCheck = true ∨ cell11593.check = true :=
  Or.inl (by decide +kernel)

def cell11594 : QuadraticCell :=
  ⟨48, ![12, 15, 18, 29, 30], ![150, 186, 222, 354, 366], 6544985/10^8, 202422775/10^8⟩
theorem cell11594_ok : cell11594.linearCheck = true ∨ cell11594.check = true :=
  Or.inl (by decide +kernel)

def cell11595 : QuadraticCell :=
  ⟨48, ![12, 15, 18, 29, 31], ![150, 186, 222, 354, 378], 6544985/10^8, 189362943/10^8⟩
theorem cell11595_ok : cell11595.linearCheck = true ∨ cell11595.check = true :=
  Or.inl (by decide +kernel)

def cell11596 : QuadraticCell :=
  ⟨48, ![12, 15, 19, 28, 30], ![150, 186, 234, 342, 366], 6544985/10^8, 215754887/10^8⟩
theorem cell11596_ok : cell11596.linearCheck = true ∨ cell11596.check = true :=
  Or.inr (by decide +kernel)

def cell11597 : QuadraticCell :=
  ⟨48, ![12, 15, 19, 28, 31], ![150, 186, 234, 342, 378], 6544985/10^8, 202738675/10^8⟩
theorem cell11597_ok : cell11597.linearCheck = true ∨ cell11597.check = true :=
  Or.inl (by decide +kernel)

def cell11598 : QuadraticCell :=
  ⟨48, ![12, 15, 19, 29, 30], ![150, 186, 234, 354, 366], 6544985/10^8, 203555335/10^8⟩
theorem cell11598_ok : cell11598.linearCheck = true ∨ cell11598.check = true :=
  Or.inl (by decide +kernel)

def cell11599 : QuadraticCell :=
  ⟨48, ![12, 15, 19, 29, 31], ![150, 186, 234, 354, 378], 6544985/10^8, 190573133/10^8⟩
theorem cell11599_ok : cell11599.linearCheck = true ∨ cell11599.check = true :=
  Or.inl (by decide +kernel)

def cell11600 : QuadraticCell :=
  ⟨48, ![12, 15, 20, 28, 30], ![150, 186, 246, 342, 366], 6544985/10^8, 215698000/10^8⟩
theorem cell11600_ok : cell11600.linearCheck = true ∨ cell11600.check = true :=
  Or.inr (by decide +kernel)

def cell11601 : QuadraticCell :=
  ⟨48, ![12, 15, 20, 28, 31], ![150, 186, 246, 342, 378], 6544985/10^8, 202788296/10^8⟩
theorem cell11601_ok : cell11601.linearCheck = true ∨ cell11601.check = true :=
  Or.inl (by decide +kernel)

def cell11602 : QuadraticCell :=
  ⟨48, ![12, 15, 20, 29, 30], ![150, 186, 246, 354, 366], 6544985/10^8, 203816552/10^8⟩
theorem cell11602_ok : cell11602.linearCheck = true ∨ cell11602.check = true :=
  Or.inl (by decide +kernel)

def cell11603 : QuadraticCell :=
  ⟨48, ![12, 15, 20, 29, 31], ![150, 186, 246, 354, 378], 6544985/10^8, 190969103/10^8⟩
theorem cell11603_ok : cell11603.linearCheck = true ∨ cell11603.check = true :=
  Or.inl (by decide +kernel)

def cell11604 : QuadraticCell :=
  ⟨48, ![12, 15, 21, 28, 30], ![150, 186, 258, 342, 366], 6544985/10^8, 214722457/10^8⟩
theorem cell11604_ok : cell11604.linearCheck = true ∨ cell11604.check = true :=
  Or.inr (by decide +kernel)

def cell11605 : QuadraticCell :=
  ⟨48, ![12, 15, 21, 28, 31], ![150, 186, 258, 342, 378], 6544985/10^8, 201969722/10^8⟩
theorem cell11605_ok : cell11605.linearCheck = true ∨ cell11605.check = true :=
  Or.inl (by decide +kernel)

def cell11606 : QuadraticCell :=
  ⟨48, ![12, 15, 21, 29, 30], ![150, 186, 258, 354, 366], 6544985/10^8, 203205305/10^8⟩
theorem cell11606_ok : cell11606.linearCheck = true ∨ cell11606.check = true :=
  Or.inl (by decide +kernel)

def cell11607 : QuadraticCell :=
  ⟨48, ![12, 15, 21, 29, 31], ![150, 186, 258, 354, 378], 6544985/10^8, 190549144/10^8⟩
theorem cell11607_ok : cell11607.linearCheck = true ∨ cell11607.check = true :=
  Or.inl (by decide +kernel)

def cell11608 : QuadraticCell :=
  ⟨48, ![12, 15, 22, 28, 30], ![150, 186, 270, 342, 366], 6544985/10^8, 212832502/10^8⟩
theorem cell11608_ok : cell11608.linearCheck = true ∨ cell11608.check = true :=
  Or.inr (by decide +kernel)

def cell11609 : QuadraticCell :=
  ⟨48, ![12, 15, 22, 28, 31], ![150, 186, 270, 342, 378], 6544985/10^8, 200286459/10^8⟩
theorem cell11609_ok : cell11609.linearCheck = true ∨ cell11609.check = true :=
  Or.inl (by decide +kernel)

def cell11610 : QuadraticCell :=
  ⟨48, ![12, 15, 22, 29, 30], ![150, 186, 270, 354, 366], 6544985/10^8, 201724213/10^8⟩
theorem cell11610_ok : cell11610.linearCheck = true ∨ cell11610.check = true :=
  Or.inl (by decide +kernel)

def cell11611 : QuadraticCell :=
  ⟨48, ![12, 15, 22, 29, 31], ![150, 186, 270, 354, 378], 6544985/10^8, 189315068/10^8⟩
theorem cell11611_ok : cell11611.linearCheck = true ∨ cell11611.check = true :=
  Or.inl (by decide +kernel)

def cell11612 : QuadraticCell :=
  ⟨48, ![12, 15, 23, 28, 30], ![150, 186, 282, 342, 366], 6544985/10^8, 210036366/10^8⟩
theorem cell11612_ok : cell11612.linearCheck = true ∨ cell11612.check = true :=
  Or.inl (by decide +kernel)

def cell11613 : QuadraticCell :=
  ⟨48, ![12, 15, 23, 28, 31], ![150, 186, 282, 342, 378], 6544985/10^8, 197745719/10^8⟩
theorem cell11613_ok : cell11613.linearCheck = true ∨ cell11613.check = true :=
  Or.inl (by decide +kernel)

def cell11614 : QuadraticCell :=
  ⟨48, ![12, 15, 23, 29, 30], ![150, 186, 282, 354, 366], 6544985/10^8, 199379626/10^8⟩
theorem cell11614_ok : cell11614.linearCheck = true ∨ cell11614.check = true :=
  Or.inl (by decide +kernel)

def cell11615 : QuadraticCell :=
  ⟨48, ![12, 15, 23, 29, 31], ![150, 186, 282, 354, 378], 6544985/10^8, 187272194/10^8⟩
theorem cell11615_ok : cell11615.linearCheck = true ∨ cell11615.check = true :=
  Or.inl (by decide +kernel)

def cell11616 : QuadraticCell :=
  ⟨48, ![12, 16, 22, 30, 30], ![150, 198, 270, 366, 366], 6544985/10^8, 198979864/10^8⟩
theorem cell11616_ok : cell11616.linearCheck = true ∨ cell11616.check = true :=
  Or.inl (by decide +kernel)

def cell11617 : QuadraticCell :=
  ⟨48, ![12, 16, 22, 30, 31], ![150, 198, 270, 366, 378], 6544985/10^8, 186946101/10^8⟩
theorem cell11617_ok : cell11617.linearCheck = true ∨ cell11617.check = true :=
  Or.inl (by decide +kernel)

def cell11618 : QuadraticCell :=
  ⟨48, ![12, 16, 22, 31, 31], ![150, 198, 270, 378, 378], 6544985/10^8, 175062585/10^8⟩
theorem cell11618_ok : cell11618.linearCheck = true ∨ cell11618.check = true :=
  Or.inl (by decide +kernel)

def cell11619 : QuadraticCell :=
  ⟨48, ![12, 16, 23, 30, 30], ![150, 198, 282, 366, 366], 6544985/10^8, 197659319/10^8⟩
theorem cell11619_ok : cell11619.linearCheck = true ∨ cell11619.check = true :=
  Or.inl (by decide +kernel)

def cell11620 : QuadraticCell :=
  ⟨48, ![12, 16, 23, 30, 31], ![150, 198, 282, 366, 378], 6544985/10^8, 186000451/10^8⟩
theorem cell11620_ok : cell11620.linearCheck = true ∨ cell11620.check = true :=
  Or.inl (by decide +kernel)

def cell11621 : QuadraticCell :=
  ⟨48, ![12, 16, 23, 31, 31], ![150, 198, 282, 378, 378], 6544985/10^8, 174543216/10^8⟩
theorem cell11621_ok : cell11621.linearCheck = true ∨ cell11621.check = true :=
  Or.inl (by decide +kernel)

def cell11622 : QuadraticCell :=
  ⟨48, ![12, 17, 22, 30, 30], ![150, 210, 270, 366, 366], 6544985/10^8, 207173066/10^8⟩
theorem cell11622_ok : cell11622.linearCheck = true ∨ cell11622.check = true :=
  Or.inl (by decide +kernel)

def cell11623 : QuadraticCell :=
  ⟨48, ![12, 17, 22, 30, 31], ![150, 210, 270, 366, 378], 6544985/10^8, 195417420/10^8⟩
theorem cell11623_ok : cell11623.linearCheck = true ∨ cell11623.check = true :=
  Or.inl (by decide +kernel)

def cell11624 : QuadraticCell :=
  ⟨48, ![12, 17, 22, 31, 31], ![150, 210, 270, 378, 378], 6544985/10^8, 183840863/10^8⟩
theorem cell11624_ok : cell11624.linearCheck = true ∨ cell11624.check = true :=
  Or.inl (by decide +kernel)

def cell11625 : QuadraticCell :=
  ⟨48, ![12, 17, 23, 30, 30], ![150, 210, 282, 366, 366], 6544985/10^8, 206491828/10^8⟩
theorem cell11625_ok : cell11625.linearCheck = true ∨ cell11625.check = true :=
  Or.inl (by decide +kernel)

def cell11626 : QuadraticCell :=
  ⟨48, ![12, 17, 23, 30, 31], ![150, 210, 282, 366, 378], 6544985/10^8, 195133972/10^8⟩
theorem cell11626_ok : cell11626.linearCheck = true ∨ cell11626.check = true :=
  Or.inl (by decide +kernel)

def cell11627 : QuadraticCell :=
  ⟨48, ![12, 17, 23, 31, 31], ![150, 210, 282, 378, 378], 6544985/10^8, 184005066/10^8⟩
theorem cell11627_ok : cell11627.linearCheck = true ∨ cell11627.check = true :=
  Or.inl (by decide +kernel)

def cell11628 : QuadraticCell :=
  ⟨48, ![13, 13, 16, 28, 29], ![162, 162, 198, 342, 354], 6544985/10^8, 219738507/10^8⟩
theorem cell11628_ok : cell11628.linearCheck = true ∨ cell11628.check = true :=
  Or.inr (by decide +kernel)

def cell11629 : QuadraticCell :=
  ⟨48, ![13, 13, 16, 29, 29], ![162, 162, 198, 354, 354], 6544985/10^8, 206749906/10^8⟩
theorem cell11629_ok : cell11629.linearCheck = true ∨ cell11629.check = true :=
  Or.inl (by decide +kernel)

def cell11630 : QuadraticCell :=
  ⟨48, ![13, 13, 17, 29, 29], ![162, 162, 210, 354, 354], 6544985/10^8, 208750796/10^8⟩
theorem cell11630_ok : cell11630.linearCheck = true ∨ cell11630.check = true :=
  Or.inl (by decide +kernel)

def cell11631 : QuadraticCell :=
  ⟨48, ![13, 13, 18, 26, 31], ![162, 162, 222, 318, 378], 6544985/10^8, 220442604/10^8⟩
theorem cell11631_ok : cell11631.linearCheck = true ∨ cell11631.check = true :=
  Or.inr (by decide +kernel)

def cell11632 : QuadraticCell :=
  ⟨48, ![13, 13, 18, 27, 30], ![162, 162, 222, 330, 366], 6544985/10^8, 221804856/10^8⟩
theorem cell11632_ok : cell11632.linearCheck = true ∨ cell11632.check = true :=
  Or.inr (by decide +kernel)

def cell11633 : QuadraticCell :=
  ⟨48, ![13, 13, 18, 27, 31], ![162, 162, 222, 330, 378], 6544985/10^8, 208737838/10^8⟩
theorem cell11633_ok : cell11633.linearCheck = true ∨ cell11633.check = true :=
  Or.inl (by decide +kernel)

def cell11634 : QuadraticCell :=
  ⟨48, ![13, 13, 18, 29, 29], ![162, 162, 222, 354, 354], 6544985/10^8, 209859906/10^8⟩
theorem cell11634_ok : cell11634.linearCheck = true ∨ cell11634.check = true :=
  Or.inl (by decide +kernel)

def cell11635 : QuadraticCell :=
  ⟨48, ![13, 13, 19, 26, 31], ![162, 162, 234, 318, 378], 6544985/10^8, 219859580/10^8⟩
theorem cell11635_ok : cell11635.linearCheck = true ∨ cell11635.check = true :=
  Or.inr (by decide +kernel)

def cell11636 : QuadraticCell :=
  ⟨48, ![13, 13, 19, 27, 31], ![162, 162, 234, 330, 378], 6544985/10^8, 208532687/10^8⟩
theorem cell11636_ok : cell11636.linearCheck = true ∨ cell11636.check = true :=
  Or.inl (by decide +kernel)

def cell11637 : QuadraticCell :=
  ⟨48, ![13, 13, 19, 29, 29], ![162, 162, 234, 354, 354], 6544985/10^8, 210072453/10^8⟩
theorem cell11637_ok : cell11637.linearCheck = true ∨ cell11637.check = true :=
  Or.inl (by decide +kernel)

def cell11638 : QuadraticCell :=
  ⟨48, ![13, 13, 20, 26, 31], ![162, 162, 246, 318, 378], 6544985/10^8, 218343283/10^8⟩
theorem cell11638_ok : cell11638.linearCheck = true ∨ cell11638.check = true :=
  Or.inr (by decide +kernel)

def cell11639 : QuadraticCell :=
  ⟨48, ![13, 13, 20, 27, 30], ![162, 162, 246, 330, 366], 6544985/10^8, 220479023/10^8⟩
theorem cell11639_ok : cell11639.linearCheck = true ∨ cell11639.check = true :=
  Or.inr (by decide +kernel)

def cell11640 : QuadraticCell :=
  ⟨48, ![13, 13, 20, 27, 31], ![162, 162, 246, 330, 378], 6544985/10^8, 207436152/10^8⟩
theorem cell11640_ok : cell11640.linearCheck = true ∨ cell11640.check = true :=
  Or.inl (by decide +kernel)

def cell11641 : QuadraticCell :=
  ⟨48, ![13, 13, 20, 29, 29], ![162, 162, 246, 354, 354], 6544985/10^8, 209387522/10^8⟩
theorem cell11641_ok : cell11641.linearCheck = true ∨ cell11641.check = true :=
  Or.inl (by decide +kernel)

def cell11642 : QuadraticCell :=
  ⟨48, ![13, 13, 21, 26, 31], ![162, 162, 258, 318, 378], 6544985/10^8, 215900377/10^8⟩
theorem cell11642_ok : cell11642.linearCheck = true ∨ cell11642.check = true :=
  Or.inr (by decide +kernel)

def cell11643 : QuadraticCell :=
  ⟨48, ![13, 13, 21, 27, 30], ![162, 162, 258, 330, 366], 6544985/10^8, 218411514/10^8⟩
theorem cell11643_ok : cell11643.linearCheck = true ∨ cell11643.check = true :=
  Or.inr (by decide +kernel)

def cell11644 : QuadraticCell :=
  ⟨48, ![13, 13, 21, 27, 31], ![162, 162, 258, 330, 378], 6544985/10^8, 205452955/10^8⟩
theorem cell11644_ok : cell11644.linearCheck = true ∨ cell11644.check = true :=
  Or.inl (by decide +kernel)

def cell11645 : QuadraticCell :=
  ⟨48, ![13, 13, 21, 28, 29], ![162, 162, 258, 342, 354], 6544985/10^8, 219746183/10^8⟩
theorem cell11645_ok : cell11645.linearCheck = true ∨ cell11645.check = true :=
  Or.inr (by decide +kernel)

def cell11646 : QuadraticCell :=
  ⟨48, ![13, 13, 21, 29, 29], ![162, 162, 258, 354, 354], 6544985/10^8, 207808066/10^8⟩
theorem cell11646_ok : cell11646.linearCheck = true ∨ cell11646.check = true :=
  Or.inl (by decide +kernel)

def cell11647 : QuadraticCell :=
  ⟨48, ![13, 13, 22, 28, 29], ![162, 162, 270, 342, 354], 6544985/10^8, 216934908/10^8⟩
theorem cell11647_ok : cell11647.linearCheck = true ∨ cell11647.check = true :=
  Or.inr (by decide +kernel)

def cell11648 : QuadraticCell :=
  ⟨48, ![13, 13, 22, 29, 29], ![162, 162, 270, 354, 354], 6544985/10^8, 205340896/10^8⟩
theorem cell11648_ok : cell11648.linearCheck = true ∨ cell11648.check = true :=
  Or.inl (by decide +kernel)

def cell11649 : QuadraticCell :=
  ⟨48, ![13, 13, 23, 28, 29], ![162, 162, 282, 342, 354], 6544985/10^8, 213205404/10^8⟩
theorem cell11649_ok : cell11649.linearCheck = true ∨ cell11649.check = true :=
  Or.inr (by decide +kernel)

def cell11650 : QuadraticCell :=
  ⟨48, ![13, 13, 23, 29, 29], ![162, 162, 282, 354, 354], 6544985/10^8, 201996657/10^8⟩
theorem cell11650_ok : cell11650.linearCheck = true ∨ cell11650.check = true :=
  Or.inl (by decide +kernel)

def cell11651 : QuadraticCell :=
  ⟨48, ![13, 14, 18, 28, 30], ![162, 174, 222, 342, 366], 6544985/10^8, 217537104/10^8⟩
theorem cell11651_ok : cell11651.linearCheck = true ∨ cell11651.check = true :=
  Or.inr (by decide +kernel)

def cell11652 : QuadraticCell :=
  ⟨48, ![13, 14, 18, 28, 31], ![162, 174, 222, 342, 378], 6544985/10^8, 204461042/10^8⟩
theorem cell11652_ok : cell11652.linearCheck = true ∨ cell11652.check = true :=
  Or.inl (by decide +kernel)

def cell11653 : QuadraticCell :=
  ⟨48, ![13, 14, 18, 29, 30], ![162, 174, 222, 354, 366], 6544985/10^8, 205026565/10^8⟩
theorem cell11653_ok : cell11653.linearCheck = true ∨ cell11653.check = true :=
  Or.inl (by decide +kernel)

def cell11654 : QuadraticCell :=
  ⟨48, ![13, 14, 18, 29, 31], ![162, 174, 222, 354, 378], 6544985/10^8, 191959276/10^8⟩
theorem cell11654_ok : cell11654.linearCheck = true ∨ cell11654.check = true :=
  Or.inl (by decide +kernel)

def cell11655 : QuadraticCell :=
  ⟨48, ![13, 14, 19, 28, 30], ![162, 174, 234, 342, 366], 6544985/10^8, 218264139/10^8⟩
theorem cell11655_ok : cell11655.linearCheck = true ∨ cell11655.check = true :=
  Or.inr (by decide +kernel)

def cell11656 : QuadraticCell :=
  ⟨48, ![13, 14, 19, 28, 31], ![162, 174, 234, 342, 378], 6544985/10^8, 205234404/10^8⟩
theorem cell11656_ok : cell11656.linearCheck = true ∨ cell11656.check = true :=
  Or.inl (by decide +kernel)

def cell11657 : QuadraticCell :=
  ⟨48, ![13, 14, 19, 29, 30], ![162, 174, 234, 354, 366], 6544985/10^8, 206012874/10^8⟩
theorem cell11657_ok : cell11657.linearCheck = true ∨ cell11657.check = true :=
  Or.inl (by decide +kernel)

def cell11658 : QuadraticCell :=
  ⟨48, ![13, 14, 19, 29, 31], ![162, 174, 234, 354, 378], 6544985/10^8, 193012371/10^8⟩
theorem cell11658_ok : cell11658.linearCheck = true ∨ cell11658.check = true :=
  Or.inl (by decide +kernel)

def cell11659 : QuadraticCell :=
  ⟨48, ![13, 14, 20, 28, 30], ![162, 174, 246, 342, 366], 6544985/10^8, 218063115/10^8⟩
theorem cell11659_ok : cell11659.linearCheck = true ∨ cell11659.check = true :=
  Or.inr (by decide +kernel)

def cell11660 : QuadraticCell :=
  ⟨48, ![13, 14, 20, 28, 31], ![162, 174, 246, 342, 378], 6544985/10^8, 205129507/10^8⟩
theorem cell11660_ok : cell11660.linearCheck = true ∨ cell11660.check = true :=
  Or.inl (by decide +kernel)

def cell11661 : QuadraticCell :=
  ⟨48, ![13, 14, 20, 29, 30], ![162, 174, 246, 354, 366], 6544985/10^8, 206117802/10^8⟩
theorem cell11661_ok : cell11661.linearCheck = true ∨ cell11661.check = true :=
  Or.inl (by decide +kernel)

def cell11662 : QuadraticCell :=
  ⟨48, ![13, 14, 20, 29, 31], ![162, 174, 246, 354, 378], 6544985/10^8, 193239971/10^8⟩
theorem cell11662_ok : cell11662.linearCheck = true ∨ cell11662.check = true :=
  Or.inl (by decide +kernel)

def cell11663 : QuadraticCell :=
  ⟨48, ![13, 14, 21, 28, 30], ![162, 174, 258, 342, 366], 6544985/10^8, 216934910/10^8⟩
theorem cell11663_ok : cell11663.linearCheck = true ∨ cell11663.check = true :=
  Or.inr (by decide +kernel)

def cell11664 : QuadraticCell :=
  ⟨48, ![13, 14, 21, 28, 31], ![162, 174, 258, 342, 378], 6544985/10^8, 204146803/10^8⟩
theorem cell11664_ok : cell11664.linearCheck = true ∨ cell11664.check = true :=
  Or.inl (by decide +kernel)

def cell11665 : QuadraticCell :=
  ⟨48, ![13, 14, 21, 29, 30], ![162, 174, 258, 354, 366], 6544985/10^8, 205340898/10^8⟩
theorem cell11665_ok : cell11665.linearCheck = true ∨ cell11665.check = true :=
  Or.inl (by decide +kernel)

def cell11666 : QuadraticCell :=
  ⟨48, ![13, 14, 21, 29, 31], ![162, 174, 258, 354, 378], 6544985/10^8, 192641095/10^8⟩
theorem cell11666_ok : cell11666.linearCheck = true ∨ cell11666.check = true :=
  Or.inl (by decide +kernel)

def cell11667 : QuadraticCell :=
  ⟨48, ![13, 14, 22, 28, 30], ![162, 174, 270, 342, 366], 6544985/10^8, 214884458/10^8⟩
theorem cell11667_ok : cell11667.linearCheck = true ∨ cell11667.check = true :=
  Or.inr (by decide +kernel)

def cell11668 : QuadraticCell :=
  ⟨48, ![13, 14, 22, 28, 31], ![162, 174, 270, 342, 378], 6544985/10^8, 202290506/10^8⟩
theorem cell11668_ok : cell11668.linearCheck = true ∨ cell11668.check = true :=
  Or.inl (by decide +kernel)

def cell11669 : QuadraticCell :=
  ⟨48, ![13, 14, 22, 29, 30], ![162, 174, 270, 354, 366], 6544985/10^8, 203685496/10^8⟩
theorem cell11669_ok : cell11669.linearCheck = true ∨ cell11669.check = true :=
  Or.inl (by decide +kernel)

def cell11670 : QuadraticCell :=
  ⟨48, ![13, 14, 22, 29, 31], ![162, 174, 270, 354, 378], 6544985/10^8, 191218317/10^8⟩
theorem cell11670_ok : cell11670.linearCheck = true ∨ cell11670.check = true :=
  Or.inl (by decide +kernel)

def cell11671 : QuadraticCell :=
  ⟨48, ![13, 14, 23, 28, 30], ![162, 174, 282, 342, 366], 6544985/10^8, 211920735/10^8⟩
theorem cell11671_ok : cell11671.linearCheck = true ∨ cell11671.check = true :=
  Or.inl (by decide +kernel)

def cell11672 : QuadraticCell :=
  ⟨48, ![13, 14, 23, 28, 31], ![162, 174, 282, 342, 378], 6544985/10^8, 199568583/10^8⟩
theorem cell11672_ok : cell11672.linearCheck = true ∨ cell11672.check = true :=
  Or.inl (by decide +kernel)

def cell11673 : QuadraticCell :=
  ⟨48, ![13, 14, 23, 29, 30], ![162, 174, 282, 354, 366], 6544985/10^8, 201158705/10^8⟩
theorem cell11673_ok : cell11673.linearCheck = true ∨ cell11673.check = true :=
  Or.inl (by decide +kernel)

def cell11674 : QuadraticCell :=
  ⟨48, ![13, 14, 23, 29, 31], ![162, 174, 282, 354, 378], 6544985/10^8, 188977753/10^8⟩
theorem cell11674_ok : cell11674.linearCheck = true ∨ cell11674.check = true :=
  Or.inl (by decide +kernel)

def cell11675 : QuadraticCell :=
  ⟨48, ![13, 15, 18, 28, 31], ![162, 186, 222, 342, 378], 6544985/10^8, 211601324/10^8⟩
theorem cell11675_ok : cell11675.linearCheck = true ∨ cell11675.check = true :=
  Or.inl (by decide +kernel)

def cell11676 : QuadraticCell :=
  ⟨48, ![13, 15, 18, 29, 30], ![162, 186, 222, 354, 366], 6544985/10^8, 212342244/10^8⟩
theorem cell11676_ok : cell11676.linearCheck = true ∨ cell11676.check = true :=
  Or.inr (by decide +kernel)

def cell11677 : QuadraticCell :=
  ⟨48, ![13, 15, 18, 29, 31], ![162, 186, 222, 354, 378], 6544985/10^8, 199325355/10^8⟩
theorem cell11677_ok : cell11677.linearCheck = true ∨ cell11677.check = true :=
  Or.inl (by decide +kernel)

def cell11678 : QuadraticCell :=
  ⟨48, ![13, 15, 19, 28, 31], ![162, 186, 234, 342, 378], 6544985/10^8, 213045352/10^8⟩
theorem cell11678_ok : cell11678.linearCheck = true ∨ cell11678.check = true :=
  Or.inr (by decide +kernel)

def cell11679 : QuadraticCell :=
  ⟨48, ![13, 15, 19, 29, 30], ![162, 186, 234, 354, 366], 6544985/10^8, 213988316/10^8⟩
theorem cell11679_ok : cell11679.linearCheck = true ∨ cell11679.check = true :=
  Or.inr (by decide +kernel)

def cell11680 : QuadraticCell :=
  ⟨48, ![13, 15, 19, 29, 31], ![162, 186, 234, 354, 378], 6544985/10^8, 201078014/10^8⟩
theorem cell11680_ok : cell11680.linearCheck = true ∨ cell11680.check = true :=
  Or.inl (by decide +kernel)

def cell11681 : QuadraticCell :=
  ⟨48, ![13, 15, 20, 28, 31], ![162, 186, 246, 342, 378], 6544985/10^8, 213580819/10^8⟩
theorem cell11681_ok : cell11681.linearCheck = true ∨ cell11681.check = true :=
  Or.inr (by decide +kernel)

def cell11682 : QuadraticCell :=
  ⟨48, ![13, 15, 20, 29, 30], ![162, 186, 246, 354, 366], 6544985/10^8, 214722456/10^8⟩
theorem cell11682_ok : cell11682.linearCheck = true ∨ cell11682.check = true :=
  Or.inr (by decide +kernel)

def cell11683 : QuadraticCell :=
  ⟨48, ![13, 15, 20, 29, 31], ![162, 186, 246, 354, 378], 6544985/10^8, 201969722/10^8⟩
theorem cell11683_ok : cell11683.linearCheck = true ∨ cell11683.check = true :=
  Or.inl (by decide +kernel)

def cell11684 : QuadraticCell :=
  ⟨48, ![13, 15, 21, 28, 31], ![162, 186, 258, 342, 378], 6544985/10^8, 213205404/10^8⟩
theorem cell11684_ok : cell11684.linearCheck = true ∨ cell11684.check = true :=
  Or.inr (by decide +kernel)

def cell11685 : QuadraticCell :=
  ⟨48, ![13, 15, 21, 29, 30], ![162, 186, 258, 354, 366], 6544985/10^8, 214541476/10^8⟩
theorem cell11685_ok : cell11685.linearCheck = true ∨ cell11685.check = true :=
  Or.inr (by decide +kernel)

def cell11686 : QuadraticCell :=
  ⟨48, ![13, 15, 21, 29, 31], ![162, 186, 258, 354, 378], 6544985/10^8, 201996657/10^8⟩
theorem cell11686_ok : cell11686.linearCheck = true ∨ cell11686.check = true :=
  Or.inl (by decide +kernel)

def cell11687 : QuadraticCell :=
  ⟨48, ![13, 15, 22, 28, 31], ![162, 186, 270, 342, 378], 6544985/10^8, 211920735/10^8⟩
theorem cell11687_ok : cell11687.linearCheck = true ∨ cell11687.check = true :=
  Or.inl (by decide +kernel)

def cell11688 : QuadraticCell :=
  ⟨48, ![13, 15, 22, 29, 30], ![162, 186, 270, 354, 366], 6544985/10^8, 213446160/10^8⟩
theorem cell11688_ok : cell11688.linearCheck = true ∨ cell11688.check = true :=
  Or.inr (by decide +kernel)

def cell11689 : QuadraticCell :=
  ⟨48, ![13, 15, 22, 29, 31], ![162, 186, 270, 354, 378], 6544985/10^8, 201158704/10^8⟩
theorem cell11689_ok : cell11689.linearCheck = true ∨ cell11689.check = true :=
  Or.inl (by decide +kernel)

def cell11690 : QuadraticCell :=
  ⟨48, ![13, 15, 23, 28, 31], ![162, 186, 282, 342, 378], 6544985/10^8, 209732379/10^8⟩
theorem cell11690_ok : cell11690.linearCheck = true ∨ cell11690.check = true :=
  Or.inl (by decide +kernel)

def cell11691 : QuadraticCell :=
  ⟨48, ![13, 15, 23, 29, 30], ![162, 186, 282, 354, 366], 6544985/10^8, 211441268/10^8⟩
theorem cell11691_ok : cell11691.linearCheck = true ∨ cell11691.check = true :=
  Or.inl (by decide +kernel)

def cell11692 : QuadraticCell :=
  ⟨48, ![13, 15, 23, 29, 31], ![162, 186, 282, 354, 378], 6544985/10^8, 199459453/10^8⟩
theorem cell11692_ok : cell11692.linearCheck = true ∨ cell11692.check = true :=
  Or.inl (by decide +kernel)

def cell11693 : QuadraticCell :=
  ⟨48, ![13, 16, 22, 30, 30], ![162, 198, 270, 366, 366], 6544985/10^8, 211109988/10^8⟩
theorem cell11693_ok : cell11693.linearCheck = true ∨ cell11693.check = true :=
  Or.inl (by decide +kernel)

def cell11694 : QuadraticCell :=
  ⟨48, ![13, 16, 22, 30, 31], ![162, 198, 270, 366, 378], 6544985/10^8, 199201680/10^8⟩
theorem cell11694_ok : cell11694.linearCheck = true ∨ cell11694.check = true :=
  Or.inl (by decide +kernel)

def cell11695 : QuadraticCell :=
  ⟨48, ![13, 16, 22, 31, 31], ![162, 198, 270, 378, 378], 6544985/10^8, 187449720/10^8⟩
theorem cell11695_ok : cell11695.linearCheck = true ∨ cell11695.check = true :=
  Or.inl (by decide +kernel)

def cell11696 : QuadraticCell :=
  ⟨48, ![13, 16, 23, 30, 30], ![162, 198, 282, 366, 366], 6544985/10^8, 210076692/10^8⟩
theorem cell11696_ok : cell11696.linearCheck = true ∨ cell11696.check = true :=
  Or.inl (by decide +kernel)

def cell11697 : QuadraticCell :=
  ⟨48, ![13, 16, 23, 30, 31], ![162, 198, 282, 366, 378], 6544985/10^8, 198537658/10^8⟩
theorem cell11697_ok : cell11697.linearCheck = true ∨ cell11697.check = true :=
  Or.inl (by decide +kernel)

def cell11698 : QuadraticCell :=
  ⟨48, ![13, 16, 23, 31, 31], ![162, 198, 282, 378, 378], 6544985/10^8, 187201475/10^8⟩
theorem cell11698_ok : cell11698.linearCheck = true ∨ cell11698.check = true :=
  Or.inl (by decide +kernel)

def cell11699 : QuadraticCell :=
  ⟨48, ![13, 17, 22, 30, 30], ![162, 210, 270, 366, 366], 6544985/10^8, 219525576/10^8⟩
theorem cell11699_ok : cell11699.linearCheck = true ∨ cell11699.check = true :=
  Or.inr (by decide +kernel)

def cell11700 : QuadraticCell :=
  ⟨48, ![13, 17, 22, 30, 31], ![162, 210, 270, 366, 378], 6544985/10^8, 207886487/10^8⟩
theorem cell11700_ok : cell11700.linearCheck = true ∨ cell11700.check = true :=
  Or.inl (by decide +kernel)

def cell11701 : QuadraticCell :=
  ⟨48, ![13, 17, 22, 31, 31], ![162, 210, 270, 378, 378], 6544985/10^8, 196428893/10^8⟩
theorem cell11701_ok : cell11701.linearCheck = true ∨ cell11701.check = true :=
  Or.inl (by decide +kernel)

def cell11702 : QuadraticCell :=
  ⟨48, ![13, 17, 23, 30, 30], ![162, 210, 282, 366, 366], 6544985/10^8, 219085015/10^8⟩
theorem cell11702_ok : cell11702.linearCheck = true ∨ cell11702.check = true :=
  Or.inr (by decide +kernel)

def cell11703 : QuadraticCell :=
  ⟨48, ![13, 17, 23, 30, 31], ![162, 210, 282, 366, 378], 6544985/10^8, 207833249/10^8⟩
theorem cell11703_ok : cell11703.linearCheck = true ∨ cell11703.check = true :=
  Or.inl (by decide +kernel)

def cell11704 : QuadraticCell :=
  ⟨48, ![13, 17, 23, 31, 31], ![162, 210, 282, 378, 378], 6544985/10^8, 196807726/10^8⟩
theorem cell11704_ok : cell11704.linearCheck = true ∨ cell11704.check = true :=
  Or.inl (by decide +kernel)

def cell11705 : QuadraticCell :=
  ⟨48, ![14, 14, 18, 30, 30], ![174, 174, 222, 366, 366], 6544985/10^8, 200929863/10^8⟩
theorem cell11705_ok : cell11705.linearCheck = true ∨ cell11705.check = true :=
  Or.inl (by decide +kernel)

def cell11706 : QuadraticCell :=
  ⟨48, ![14, 14, 18, 30, 31], ![174, 174, 222, 366, 378], 6544985/10^8, 187926149/10^8⟩
theorem cell11706_ok : cell11706.linearCheck = true ∨ cell11706.check = true :=
  Or.inl (by decide +kernel)

def cell11707 : QuadraticCell :=
  ⟨48, ![14, 14, 18, 31, 31], ![174, 174, 222, 378, 378], 6544985/10^8, 174933904/10^8⟩
theorem cell11707_ok : cell11707.linearCheck = true ∨ cell11707.check = true :=
  Or.inl (by decide +kernel)

def cell11708 : QuadraticCell :=
  ⟨48, ![14, 14, 19, 30, 30], ![174, 174, 234, 366, 366], 6544985/10^8, 202717484/10^8⟩
theorem cell11708_ok : cell11708.linearCheck = true ∨ cell11708.check = true :=
  Or.inl (by decide +kernel)

def cell11709 : QuadraticCell :=
  ⟨48, ![14, 14, 19, 30, 31], ![174, 174, 234, 366, 378], 6544985/10^8, 189836261/10^8⟩
theorem cell11709_ok : cell11709.linearCheck = true ∨ cell11709.check = true :=
  Or.inl (by decide +kernel)

def cell11710 : QuadraticCell :=
  ⟨48, ![14, 14, 19, 31, 31], ![174, 174, 234, 378, 378], 6544985/10^8, 176984291/10^8⟩
theorem cell11710_ok : cell11710.linearCheck = true ∨ cell11710.check = true :=
  Or.inl (by decide +kernel)

def cell11711 : QuadraticCell :=
  ⟨48, ![14, 14, 20, 30, 30], ![174, 174, 246, 366, 366], 6544985/10^8, 203637344/10^8⟩
theorem cell11711_ok : cell11711.linearCheck = true ∨ cell11711.check = true :=
  Or.inl (by decide +kernel)

def cell11712 : QuadraticCell :=
  ⟨48, ![14, 14, 20, 30, 31], ![174, 174, 246, 366, 378], 6544985/10^8, 190935230/10^8⟩
theorem cell11712_ok : cell11712.linearCheck = true ∨ cell11712.check = true :=
  Or.inl (by decide +kernel)

def cell11713 : QuadraticCell :=
  ⟨48, ![14, 14, 20, 31, 31], ![174, 174, 246, 378, 378], 6544985/10^8, 178287863/10^8⟩
theorem cell11713_ok : cell11713.linearCheck = true ∨ cell11713.check = true :=
  Or.inl (by decide +kernel)

def cell11714 : QuadraticCell :=
  ⟨48, ![14, 14, 21, 30, 30], ![174, 174, 258, 366, 366], 6544985/10^8, 203685497/10^8⟩
theorem cell11714_ok : cell11714.linearCheck = true ∨ cell11714.check = true :=
  Or.inl (by decide +kernel)

def cell11715 : QuadraticCell :=
  ⟨48, ![14, 14, 21, 30, 31], ![174, 174, 258, 366, 378], 6544985/10^8, 191218318/10^8⟩
theorem cell11715_ok : cell11715.linearCheck = true ∨ cell11715.check = true :=
  Or.inl (by decide +kernel)

def cell11716 : QuadraticCell :=
  ⟨48, ![14, 14, 21, 31, 31], ![174, 174, 258, 378, 378], 6544985/10^8, 178838795/10^8⟩
theorem cell11716_ok : cell11716.linearCheck = true ∨ cell11716.check = true :=
  Or.inl (by decide +kernel)

def cell11717 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 28, 32], ![174, 174, 270, 342, 390], 6544985/10^8, 200133810/10^8⟩
theorem cell11717_ok : cell11717.linearCheck = true ∨ cell11717.check = true :=
  Or.inl (by decide +kernel)

def cell11718 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 28, 33], ![174, 174, 270, 342, 402], 6544985/10^8, 187086519/10^8⟩
theorem cell11718_ok : cell11718.linearCheck = true ∨ cell11718.check = true :=
  Or.inl (by decide +kernel)

def cell11719 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 29, 32], ![174, 174, 270, 354, 390], 6544985/10^8, 189424755/10^8⟩
theorem cell11719_ok : cell11719.linearCheck = true ∨ cell11719.check = true :=
  Or.inl (by decide +kernel)

def cell11720 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 29, 33], ![174, 174, 270, 354, 402], 6544985/10^8, 176425397/10^8⟩
theorem cell11720_ok : cell11720.linearCheck = true ∨ cell11720.check = true :=
  Or.inl (by decide +kernel)

def cell11721 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 30, 30], ![174, 174, 270, 366, 366], 6544985/10^8, 202861736/10^8⟩
theorem cell11721_ok : cell11721.linearCheck = true ∨ cell11721.check = true :=
  Or.inl (by decide +kernel)

def cell11722 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 30, 31], ![174, 174, 270, 366, 378], 6544985/10^8, 190684305/10^8⟩
theorem cell11722_ok : cell11722.linearCheck = true ∨ cell11722.check = true :=
  Or.inl (by decide +kernel)

def cell11723 : QuadraticCell :=
  ⟨48, ![14, 14, 22, 31, 31], ![174, 174, 270, 378, 378], 6544985/10^8, 178634626/10^8⟩
theorem cell11723_ok : cell11723.linearCheck = true ∨ cell11723.check = true :=
  Or.inl (by decide +kernel)

def cell11724 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 28, 32], ![174, 174, 282, 342, 390], 6544985/10^8, 198044503/10^8⟩
theorem cell11724_ok : cell11724.linearCheck = true ∨ cell11724.check = true :=
  Or.inl (by decide +kernel)

def cell11725 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 28, 33], ![174, 174, 282, 342, 402], 6544985/10^8, 185089217/10^8⟩
theorem cell11725_ok : cell11725.linearCheck = true ∨ cell11725.check = true :=
  Or.inl (by decide +kernel)

def cell11726 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 29, 32], ![174, 174, 282, 354, 390], 6544985/10^8, 187861111/10^8⟩
theorem cell11726_ok : cell11726.linearCheck = true ∨ cell11726.check = true :=
  Or.inl (by decide +kernel)

def cell11727 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 29, 33], ![174, 174, 282, 354, 402], 6544985/10^8, 174998712/10^8⟩
theorem cell11727_ok : cell11727.linearCheck = true ∨ cell11727.check = true :=
  Or.inl (by decide +kernel)

def cell11728 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 30, 30], ![174, 174, 282, 366, 366], 6544985/10^8, 201169594/10^8⟩
theorem cell11728_ok : cell11728.linearCheck = true ∨ cell11728.check = true :=
  Or.inl (by decide +kernel)

def cell11729 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 30, 31], ![174, 174, 282, 366, 378], 6544985/10^8, 189335492/10^8⟩
theorem cell11729_ok : cell11729.linearCheck = true ∨ cell11729.check = true :=
  Or.inl (by decide +kernel)

def cell11730 : QuadraticCell :=
  ⟨48, ![14, 14, 23, 31, 31], ![174, 174, 282, 378, 378], 6544985/10^8, 177676270/10^8⟩
theorem cell11730_ok : cell11730.linearCheck = true ∨ cell11730.check = true :=
  Or.inl (by decide +kernel)

def cell11731 : QuadraticCell :=
  ⟨48, ![14, 14, 24, 30, 30], ![174, 174, 294, 366, 366], 6544985/10^8, 198616324/10^8⟩
theorem cell11731_ok : cell11731.linearCheck = true ∨ cell11731.check = true :=
  Or.inl (by decide +kernel)

def cell11732 : QuadraticCell :=
  ⟨48, ![14, 14, 24, 30, 31], ![174, 174, 294, 366, 378], 6544985/10^8, 187177692/10^8⟩
theorem cell11732_ok : cell11732.linearCheck = true ∨ cell11732.check = true :=
  Or.inl (by decide +kernel)

def cell11733 : QuadraticCell :=
  ⟨48, ![14, 14, 24, 31, 31], ![174, 174, 294, 378, 378], 6544985/10^8, 175968004/10^8⟩
theorem cell11733_ok : cell11733.linearCheck = true ∨ cell11733.check = true :=
  Or.inl (by decide +kernel)

def cell11734 : QuadraticCell :=
  ⟨48, ![14, 14, 25, 30, 30], ![174, 174, 306, 366, 366], 6544985/10^8, 195212872/10^8⟩
theorem cell11734_ok : cell11734.linearCheck = true ∨ cell11734.check = true :=
  Or.inl (by decide +kernel)

def cell11735 : QuadraticCell :=
  ⟨48, ![14, 14, 25, 30, 31], ![174, 174, 306, 366, 378], 6544985/10^8, 184220210/10^8⟩
theorem cell11735_ok : cell11735.linearCheck = true ∨ cell11735.check = true :=
  Or.inl (by decide +kernel)

def cell11736 : QuadraticCell :=
  ⟨48, ![14, 14, 25, 31, 31], ![174, 174, 306, 378, 378], 6544985/10^8, 173517467/10^8⟩
theorem cell11736_ok : cell11736.linearCheck = true ∨ cell11736.check = true :=
  Or.inl (by decide +kernel)

def cell11737 : QuadraticCell :=
  ⟨48, ![14, 15, 18, 30, 30], ![174, 186, 222, 366, 366], 6544985/10^8, 208888649/10^8⟩
theorem cell11737_ok : cell11737.linearCheck = true ∨ cell11737.check = true :=
  Or.inl (by decide +kernel)

def cell11738 : QuadraticCell :=
  ⟨48, ![14, 15, 18, 30, 31], ![174, 186, 222, 366, 378], 6544985/10^8, 195976510/10^8⟩
theorem cell11738_ok : cell11738.linearCheck = true ∨ cell11738.check = true :=
  Or.inl (by decide +kernel)

def cell11739 : QuadraticCell :=
  ⟨48, ![14, 15, 18, 31, 31], ![174, 186, 222, 378, 378], 6544985/10^8, 183088293/10^8⟩
theorem cell11739_ok : cell11739.linearCheck = true ∨ cell11739.check = true :=
  Or.inl (by decide +kernel)

def cell11740 : QuadraticCell :=
  ⟨48, ![14, 15, 19, 30, 30], ![174, 186, 234, 366, 366], 6544985/10^8, 211311133/10^8⟩
theorem cell11740_ok : cell11740.linearCheck = true ∨ cell11740.check = true :=
  Or.inl (by decide +kernel)

def cell11741 : QuadraticCell :=
  ⟨48, ![14, 15, 19, 30, 31], ![174, 186, 234, 366, 378], 6544985/10^8, 198556591/10^8⟩
theorem cell11741_ok : cell11741.linearCheck = true ∨ cell11741.check = true :=
  Or.inl (by decide +kernel)

def cell11742 : QuadraticCell :=
  ⟨48, ![14, 15, 19, 31, 31], ![174, 186, 234, 378, 378], 6544985/10^8, 185847385/10^8⟩
theorem cell11742_ok : cell11742.linearCheck = true ∨ cell11742.check = true :=
  Or.inl (by decide +kernel)

def cell11743 : QuadraticCell :=
  ⟨48, ![14, 15, 20, 30, 30], ![174, 186, 246, 366, 366], 6544985/10^8, 212832503/10^8⟩
theorem cell11743_ok : cell11743.linearCheck = true ∨ cell11743.check = true :=
  Or.inr (by decide +kernel)

def cell11744 : QuadraticCell :=
  ⟨48, ![14, 15, 20, 30, 31], ![174, 186, 246, 366, 378], 6544985/10^8, 200286460/10^8⟩
theorem cell11744_ok : cell11744.linearCheck = true ∨ cell11744.check = true :=
  Or.inl (by decide +kernel)

def cell11745 : QuadraticCell :=
  ⟨48, ![14, 15, 20, 31, 31], ![174, 186, 246, 378, 378], 6544985/10^8, 187813373/10^8⟩
theorem cell11745_ok : cell11745.linearCheck = true ∨ cell11745.check = true :=
  Or.inl (by decide +kernel)

def cell11746 : QuadraticCell :=
  ⟨48, ![14, 15, 21, 30, 30], ![174, 186, 258, 366, 366], 6544985/10^8, 213446162/10^8⟩
theorem cell11746_ok : cell11746.linearCheck = true ∨ cell11746.check = true :=
  Or.inr (by decide +kernel)

def cell11747 : QuadraticCell :=
  ⟨48, ![14, 15, 21, 30, 31], ![174, 186, 258, 366, 378], 6544985/10^8, 201158706/10^8⟩
theorem cell11747_ok : cell11747.linearCheck = true ∨ cell11747.check = true :=
  Or.inl (by decide +kernel)

def cell11748 : QuadraticCell :=
  ⟨48, ![14, 15, 21, 31, 31], ![174, 186, 258, 378, 378], 6544985/10^8, 188977753/10^8⟩
theorem cell11748_ok : cell11748.linearCheck = true ∨ cell11748.check = true :=
  Or.inl (by decide +kernel)

def cell11749 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 28, 32], ![174, 186, 270, 342, 390], 6544985/10^8, 210174801/10^8⟩
theorem cell11749_ok : cell11749.linearCheck = true ∨ cell11749.check = true :=
  Or.inl (by decide +kernel)

def cell11750 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 28, 33], ![174, 186, 270, 342, 402], 6544985/10^8, 197178333/10^8⟩
theorem cell11750_ok : cell11750.linearCheck = true ∨ cell11750.check = true :=
  Or.inl (by decide +kernel)

def cell11751 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 29, 32], ![174, 186, 270, 354, 390], 6544985/10^8, 199782567/10^8⟩
theorem cell11751_ok : cell11751.linearCheck = true ∨ cell11751.check = true :=
  Or.inl (by decide +kernel)

def cell11752 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 29, 33], ![174, 186, 270, 354, 402], 6544985/10^8, 186856310/10^8⟩
theorem cell11752_ok : cell11752.linearCheck = true ∨ cell11752.check = true :=
  Or.inl (by decide +kernel)

def cell11753 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 30, 30], ![174, 186, 270, 366, 366], 6544985/10^8, 213149450/10^8⟩
theorem cell11753_ok : cell11753.linearCheck = true ∨ cell11753.check = true :=
  Or.inr (by decide +kernel)

def cell11754 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 30, 31], ![174, 186, 270, 366, 378], 6544985/10^8, 201169593/10^8⟩
theorem cell11754_ok : cell11754.linearCheck = true ∨ cell11754.check = true :=
  Or.inl (by decide +kernel)

def cell11755 : QuadraticCell :=
  ⟨48, ![14, 15, 22, 31, 31], ![174, 186, 270, 378, 378], 6544985/10^8, 189335491/10^8⟩
theorem cell11755_ok : cell11755.linearCheck = true ∨ cell11755.check = true :=
  Or.inl (by decide +kernel)

def cell11756 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 28, 32], ![174, 186, 282, 342, 390], 6544985/10^8, 208596819/10^8⟩
theorem cell11756_ok : cell11756.linearCheck = true ∨ cell11756.check = true :=
  Or.inl (by decide +kernel)

def cell11757 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 28, 33], ![174, 186, 282, 342, 402], 6544985/10^8, 195721870/10^8⟩
theorem cell11757_ok : cell11757.linearCheck = true ∨ cell11757.check = true :=
  Or.inl (by decide +kernel)

def cell11758 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 29, 32], ![174, 186, 282, 354, 390], 6544985/10^8, 198731567/10^8⟩
theorem cell11758_ok : cell11758.linearCheck = true ∨ cell11758.check = true :=
  Or.inl (by decide +kernel)

def cell11759 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 29, 33], ![174, 186, 282, 354, 402], 6544985/10^8, 185970460/10^8⟩
theorem cell11759_ok : cell11759.linearCheck = true ∨ cell11759.check = true :=
  Or.inl (by decide +kernel)

def cell11760 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 30, 30], ![174, 186, 282, 366, 366], 6544985/10^8, 211943653/10^8⟩
theorem cell11760_ok : cell11760.linearCheck = true ∨ cell11760.check = true :=
  Or.inl (by decide +kernel)

def cell11761 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 30, 31], ![174, 186, 282, 366, 378], 6544985/10^8, 200319076/10^8⟩
theorem cell11761_ok : cell11761.linearCheck = true ∨ cell11761.check = true :=
  Or.inl (by decide +kernel)

def cell11762 : QuadraticCell :=
  ⟨48, ![14, 15, 23, 31, 31], ![174, 186, 282, 378, 378], 6544985/10^8, 188885039/10^8⟩
theorem cell11762_ok : cell11762.linearCheck = true ∨ cell11762.check = true :=
  Or.inl (by decide +kernel)

def cell11763 : QuadraticCell :=
  ⟨48, ![14, 15, 24, 30, 30], ![174, 186, 294, 366, 366], 6544985/10^8, 209833999/10^8⟩
theorem cell11763_ok : cell11763.linearCheck = true ∨ cell11763.check = true :=
  Or.inl (by decide +kernel)

def cell11764 : QuadraticCell :=
  ⟨48, ![14, 15, 24, 30, 31], ![174, 186, 294, 366, 378], 6544985/10^8, 198610797/10^8⟩
theorem cell11764_ok : cell11764.linearCheck = true ∨ cell11764.check = true :=
  Or.inl (by decide +kernel)

def cell11765 : QuadraticCell :=
  ⟨48, ![14, 15, 24, 31, 31], ![174, 186, 294, 378, 378], 6544985/10^8, 187628345/10^8⟩
theorem cell11765_ok : cell11765.linearCheck = true ∨ cell11765.check = true :=
  Or.inl (by decide +kernel)

def cell11766 : QuadraticCell :=
  ⟨48, ![14, 15, 25, 30, 30], ![174, 186, 306, 366, 366], 6544985/10^8, 206829635/10^8⟩
theorem cell11766_ok : cell11766.linearCheck = true ∨ cell11766.check = true :=
  Or.inl (by decide +kernel)

def cell11767 : QuadraticCell :=
  ⟨48, ![14, 15, 25, 30, 31], ![174, 186, 306, 366, 378], 6544985/10^8, 196052073/10^8⟩
theorem cell11767_ok : cell11767.linearCheck = true ∨ cell11767.check = true :=
  Or.inl (by decide +kernel)

def cell11768 : QuadraticCell :=
  ⟨48, ![14, 15, 25, 31, 31], ![174, 186, 306, 378, 378], 6544985/10^8, 185570844/10^8⟩
theorem cell11768_ok : cell11768.linearCheck = true ∨ cell11768.check = true :=
  Or.inl (by decide +kernel)

def cell11769 : QuadraticCell :=
  ⟨48, ![14, 16, 20, 30, 32], ![174, 198, 246, 366, 390], 6544985/10^8, 196079582/10^8⟩
theorem cell11769_ok : cell11769.linearCheck = true ∨ cell11769.check = true :=
  Or.inl (by decide +kernel)

def cell11770 : QuadraticCell :=
  ⟨48, ![14, 16, 20, 30, 33], ![174, 198, 246, 366, 402], 6544985/10^8, 183064409/10^8⟩
theorem cell11770_ok : cell11770.linearCheck = true ∨ cell11770.check = true :=
  Or.inl (by decide +kernel)

def cell11771 : QuadraticCell :=
  ⟨48, ![14, 16, 20, 31, 32], ![174, 198, 246, 378, 390], 6544985/10^8, 183887795/10^8⟩
theorem cell11771_ok : cell11771.linearCheck = true ∨ cell11771.check = true :=
  Or.inl (by decide +kernel)

def cell11772 : QuadraticCell :=
  ⟨48, ![14, 16, 20, 31, 33], ![174, 198, 246, 378, 402], 6544985/10^8, 170911210/10^8⟩
theorem cell11772_ok : cell11772.linearCheck = true ∨ cell11772.check = true :=
  Or.inl (by decide +kernel)

def cell11773 : QuadraticCell :=
  ⟨48, ![14, 16, 21, 30, 32], ![174, 198, 258, 366, 390], 6544985/10^8, 197771379/10^8⟩
theorem cell11773_ok : cell11773.linearCheck = true ∨ cell11773.check = true :=
  Or.inl (by decide +kernel)

def cell11774 : QuadraticCell :=
  ⟨48, ![14, 16, 21, 30, 33], ![174, 198, 258, 366, 402], 6544985/10^8, 184875345/10^8⟩
theorem cell11774_ok : cell11774.linearCheck = true ∨ cell11774.check = true :=
  Or.inl (by decide +kernel)

def cell11775 : QuadraticCell :=
  ⟨48, ![14, 16, 21, 31, 32], ![174, 198, 258, 378, 390], 6544985/10^8, 185929035/10^8⟩
theorem cell11775_ok : cell11775.linearCheck = true ∨ cell11775.check = true :=
  Or.inl (by decide +kernel)

def cell11776 : QuadraticCell :=
  ⟨48, ![14, 16, 21, 31, 33], ![174, 198, 258, 378, 402], 6544985/10^8, 173105536/10^8⟩
theorem cell11776_ok : cell11776.linearCheck = true ∨ cell11776.check = true :=
  Or.inl (by decide +kernel)

def cell11777 : QuadraticCell :=
  ⟨48, ![14, 16, 22, 30, 32], ![174, 198, 270, 366, 390], 6544985/10^8, 198616323/10^8⟩
theorem cell11777_ok : cell11777.linearCheck = true ∨ cell11777.check = true :=
  Or.inl (by decide +kernel)

def cell11778 : QuadraticCell :=
  ⟨48, ![14, 16, 22, 30, 33], ![174, 198, 270, 366, 402], 6544985/10^8, 185899128/10^8⟩
theorem cell11778_ok : cell11778.linearCheck = true ∨ cell11778.check = true :=
  Or.inl (by decide +kernel)

def cell11779 : QuadraticCell :=
  ⟨48, ![14, 16, 22, 31, 32], ![174, 198, 270, 378, 390], 6544985/10^8, 187177691/10^8⟩
theorem cell11779_ok : cell11779.linearCheck = true ∨ cell11779.check = true :=
  Or.inl (by decide +kernel)

def cell11780 : QuadraticCell :=
  ⟨48, ![14, 16, 22, 31, 33], ![174, 198, 270, 378, 402], 6544985/10^8, 174573982/10^8⟩
theorem cell11780_ok : cell11780.linearCheck = true ∨ cell11780.check = true :=
  Or.inl (by decide +kernel)

def cell11781 : QuadraticCell :=
  ⟨48, ![14, 16, 23, 30, 32], ![174, 198, 282, 366, 390], 6544985/10^8, 198610797/10^8⟩
theorem cell11781_ok : cell11781.linearCheck = true ∨ cell11781.check = true :=
  Or.inl (by decide +kernel)

def cell11782 : QuadraticCell :=
  ⟨48, ![14, 16, 23, 30, 33], ![174, 198, 282, 366, 402], 6544985/10^8, 186131298/10^8⟩
theorem cell11782_ok : cell11782.linearCheck = true ∨ cell11782.check = true :=
  Or.inl (by decide +kernel)

def cell11783 : QuadraticCell :=
  ⟨48, ![14, 16, 23, 31, 32], ![174, 198, 282, 378, 390], 6544985/10^8, 187628345/10^8⟩
theorem cell11783_ok : cell11783.linearCheck = true ∨ cell11783.check = true :=
  Or.inl (by decide +kernel)

def cell11784 : QuadraticCell :=
  ⟨48, ![14, 16, 23, 31, 33], ![174, 198, 282, 378, 402], 6544985/10^8, 175309875/10^8⟩
theorem cell11784_ok : cell11784.linearCheck = true ∨ cell11784.check = true :=
  Or.inl (by decide +kernel)

def cell11785 : QuadraticCell :=
  ⟨48, ![14, 16, 24, 30, 32], ![174, 198, 294, 366, 390], 6544985/10^8, 197754825/10^8⟩
theorem cell11785_ok : cell11785.linearCheck = true ∨ cell11785.check = true :=
  Or.inl (by decide +kernel)

def cell11786 : QuadraticCell :=
  ⟨48, ![14, 16, 24, 30, 33], ![174, 198, 294, 366, 402], 6544985/10^8, 185570845/10^8⟩
theorem cell11786_ok : cell11786.linearCheck = true ∨ cell11786.check = true :=
  Or.inl (by decide +kernel)

def cell11787 : QuadraticCell :=
  ⟨48, ![14, 16, 24, 31, 32], ![174, 198, 294, 378, 390], 6544985/10^8, 187279042/10^8⟩
theorem cell11787_ok : cell11787.linearCheck = true ∨ cell11787.check = true :=
  Or.inl (by decide +kernel)

def cell11788 : QuadraticCell :=
  ⟨48, ![14, 16, 25, 30, 32], ![174, 198, 306, 366, 390], 6544985/10^8, 196052073/10^8⟩
theorem cell11788_ok : cell11788.linearCheck = true ∨ cell11788.check = true :=
  Or.inl (by decide +kernel)

def cell11789 : QuadraticCell :=
  ⟨48, ![14, 16, 25, 30, 33], ![174, 198, 306, 366, 402], 6544985/10^8, 184220210/10^8⟩
theorem cell11789_ok : cell11789.linearCheck = true ∨ cell11789.check = true :=
  Or.inl (by decide +kernel)

def cell11790 : QuadraticCell :=
  ⟨48, ![14, 16, 25, 31, 32], ![174, 198, 306, 378, 390], 6544985/10^8, 186131297/10^8⟩
theorem cell11790_ok : cell11790.linearCheck = true ∨ cell11790.check = true :=
  Or.inl (by decide +kernel)

def cell11791 : QuadraticCell :=
  ⟨48, ![14, 16, 26, 30, 32], ![174, 198, 318, 366, 390], 6544985/10^8, 193509832/10^8⟩
theorem cell11791_ok : cell11791.linearCheck = true ∨ cell11791.check = true :=
  Or.inl (by decide +kernel)

def cell11792 : QuadraticCell :=
  ⟨48, ![14, 16, 26, 30, 33], ![174, 198, 318, 366, 402], 6544985/10^8, 182085274/10^8⟩
theorem cell11792_ok : cell11792.linearCheck = true ∨ cell11792.check = true :=
  Or.inl (by decide +kernel)

def cell11793 : QuadraticCell :=
  ⟨48, ![14, 16, 26, 31, 32], ![174, 198, 318, 378, 390], 6544985/10^8, 184190090/10^8⟩
theorem cell11793_ok : cell11793.linearCheck = true ∨ cell11793.check = true :=
  Or.inl (by decide +kernel)

def cell11794 : QuadraticCell :=
  ⟨48, ![14, 16, 27, 30, 32], ![174, 198, 330, 366, 390], 6544985/10^8, 190138990/10^8⟩
theorem cell11794_ok : cell11794.linearCheck = true ∨ cell11794.check = true :=
  Or.inl (by decide +kernel)

def cell11795 : QuadraticCell :=
  ⟨48, ![14, 16, 27, 30, 33], ![174, 198, 330, 366, 402], 6544985/10^8, 179175342/10^8⟩
theorem cell11795_ok : cell11795.linearCheck = true ∨ cell11795.check = true :=
  Or.inl (by decide +kernel)

def cell11796 : QuadraticCell :=
  ⟨48, ![14, 16, 27, 31, 32], ![174, 198, 330, 378, 390], 6544985/10^8, 181463849/10^8⟩
theorem cell11796_ok : cell11796.linearCheck = true ∨ cell11796.check = true :=
  Or.inl (by decide +kernel)

def cell11797 : QuadraticCell :=
  ⟨48, ![14, 17, 20, 30, 32], ![174, 210, 246, 366, 390], 6544985/10^8, 203960870/10^8⟩
theorem cell11797_ok : cell11797.linearCheck = true ∨ cell11797.check = true :=
  Or.inl (by decide +kernel)

def cell11798 : QuadraticCell :=
  ⟨48, ![14, 17, 20, 30, 33], ![174, 210, 246, 366, 402], 6544985/10^8, 191034837/10^8⟩
theorem cell11798_ok : cell11798.linearCheck = true ∨ cell11798.check = true :=
  Or.inl (by decide +kernel)

def cell11799 : QuadraticCell :=
  ⟨48, ![14, 17, 20, 31, 32], ![174, 210, 246, 378, 390], 6544985/10^8, 192039021/10^8⟩
theorem cell11799_ok : cell11799.linearCheck = true ∨ cell11799.check = true :=
  Or.inl (by decide +kernel)

def cell11800 : QuadraticCell :=
  ⟨48, ![14, 17, 21, 30, 32], ![174, 210, 258, 366, 390], 6544985/10^8, 206307321/10^8⟩
theorem cell11800_ok : cell11800.linearCheck = true ∨ cell11800.check = true :=
  Or.inl (by decide +kernel)

def cell11801 : QuadraticCell :=
  ⟨48, ![14, 17, 21, 30, 33], ![174, 210, 258, 366, 402], 6544985/10^8, 193538066/10^8⟩
theorem cell11801_ok : cell11801.linearCheck = true ∨ cell11801.check = true :=
  Or.inl (by decide +kernel)

def cell11802 : QuadraticCell :=
  ⟨48, ![14, 17, 21, 31, 32], ![174, 210, 258, 378, 390], 6544985/10^8, 194756847/10^8⟩
theorem cell11802_ok : cell11802.linearCheck = true ∨ cell11802.check = true :=
  Or.inl (by decide +kernel)

def cell11803 : QuadraticCell :=
  ⟨48, ![14, 17, 22, 30, 32], ![174, 210, 270, 366, 390], 6544985/10^8, 207771813/10^8⟩
theorem cell11803_ok : cell11803.linearCheck = true ∨ cell11803.check = true :=
  Or.inl (by decide +kernel)

def cell11804 : QuadraticCell :=
  ⟨48, ![14, 17, 22, 30, 33], ![174, 210, 270, 366, 402], 6544985/10^8, 195212872/10^8⟩
theorem cell11804_ok : cell11804.linearCheck = true ∨ cell11804.check = true :=
  Or.inl (by decide +kernel)

def cell11805 : QuadraticCell :=
  ⟨48, ![14, 17, 22, 31, 32], ![174, 210, 270, 378, 390], 6544985/10^8, 196640792/10^8⟩
theorem cell11805_ok : cell11805.linearCheck = true ∨ cell11805.check = true :=
  Or.inl (by decide +kernel)

def cell11806 : QuadraticCell :=
  ⟨48, ![14, 17, 23, 30, 32], ![174, 210, 282, 366, 390], 6544985/10^8, 208348043/10^8⟩
theorem cell11806_ok : cell11806.linearCheck = true ∨ cell11806.check = true :=
  Or.inl (by decide +kernel)

def cell11807 : QuadraticCell :=
  ⟨48, ![14, 17, 23, 30, 33], ![174, 210, 282, 366, 402], 6544985/10^8, 196052074/10^8⟩
theorem cell11807_ok : cell11807.linearCheck = true ∨ cell11807.check = true :=
  Or.inl (by decide +kernel)

def cell11808 : QuadraticCell :=
  ⟨48, ![14, 17, 23, 31, 32], ![174, 210, 282, 378, 390], 6544985/10^8, 197682788/10^8⟩
theorem cell11808_ok : cell11808.linearCheck = true ∨ cell11808.check = true :=
  Or.inl (by decide +kernel)

def cell11809 : QuadraticCell :=
  ⟨48, ![14, 17, 24, 30, 32], ![174, 210, 294, 366, 390], 6544985/10^8, 208033533/10^8⟩
theorem cell11809_ok : cell11809.linearCheck = true ∨ cell11809.check = true :=
  Or.inl (by decide +kernel)

def cell11810 : QuadraticCell :=
  ⟨48, ![14, 17, 24, 31, 32], ![174, 210, 294, 378, 390], 6544985/10^8, 197878372/10^8⟩
theorem cell11810_ok : cell11810.linearCheck = true ∨ cell11810.check = true :=
  Or.inl (by decide +kernel)

def cell11811 : QuadraticCell :=
  ⟨48, ![14, 17, 25, 30, 32], ![174, 210, 306, 366, 390], 6544985/10^8, 206829635/10^8⟩
theorem cell11811_ok : cell11811.linearCheck = true ∨ cell11811.check = true :=
  Or.inl (by decide +kernel)

def cell11812 : QuadraticCell :=
  ⟨48, ![14, 17, 25, 31, 32], ![174, 210, 306, 378, 390], 6544985/10^8, 197226704/10^8⟩
theorem cell11812_ok : cell11812.linearCheck = true ∨ cell11812.check = true :=
  Or.inl (by decide +kernel)

def cell11813 : QuadraticCell :=
  ⟨48, ![14, 17, 26, 30, 32], ![174, 210, 318, 366, 390], 6544985/10^8, 204741530/10^8⟩
theorem cell11813_ok : cell11813.linearCheck = true ∨ cell11813.check = true :=
  Or.inl (by decide +kernel)

def cell11814 : QuadraticCell :=
  ⟨48, ![14, 17, 26, 31, 32], ![174, 210, 318, 378, 390], 6544985/10^8, 195730578/10^8⟩
theorem cell11814_ok : cell11814.linearCheck = true ∨ cell11814.check = true :=
  Or.inl (by decide +kernel)

def cell11815 : QuadraticCell :=
  ⟨48, ![14, 17, 27, 30, 32], ![174, 210, 330, 366, 390], 6544985/10^8, 201778204/10^8⟩
theorem cell11815_ok : cell11815.linearCheck = true ∨ cell11815.check = true :=
  Or.inl (by decide +kernel)

def cell11816 : QuadraticCell :=
  ⟨48, ![14, 17, 27, 31, 32], ![174, 210, 330, 378, 390], 6544985/10^8, 193396400/10^8⟩
theorem cell11816_ok : cell11816.linearCheck = true ∨ cell11816.check = true :=
  Or.inl (by decide +kernel)

def cell11817 : QuadraticCell :=
  ⟨48, ![14, 18, 24, 32, 32], ![174, 222, 294, 390, 390], 6544985/10^8, 197199595/10^8⟩
theorem cell11817_ok : cell11817.linearCheck = true ∨ cell11817.check = true :=
  Or.inl (by decide +kernel)

def cell11818 : QuadraticCell :=
  ⟨48, ![14, 18, 25, 32, 32], ![174, 222, 306, 390, 390], 6544985/10^8, 197602749/10^8⟩
theorem cell11818_ok : cell11818.linearCheck = true ∨ cell11818.check = true :=
  Or.inl (by decide +kernel)

def cell11819 : QuadraticCell :=
  ⟨48, ![14, 19, 24, 32, 32], ![174, 234, 294, 390, 390], 6544985/10^8, 206635641/10^8⟩
theorem cell11819_ok : cell11819.linearCheck = true ∨ cell11819.check = true :=
  Or.inl (by decide +kernel)

def cell11820 : QuadraticCell :=
  ⟨48, ![14, 19, 25, 32, 32], ![174, 234, 306, 390, 390], 6544985/10^8, 207604022/10^8⟩
theorem cell11820_ok : cell11820.linearCheck = true ∨ cell11820.check = true :=
  Or.inl (by decide +kernel)

def cell11821 : QuadraticCell :=
  ⟨48, ![15, 15, 18, 30, 30], ![186, 186, 222, 366, 366], 6544985/10^8, 217343808/10^8⟩
theorem cell11821_ok : cell11821.linearCheck = true ∨ cell11821.check = true :=
  Or.inr (by decide +kernel)

def cell11822 : QuadraticCell :=
  ⟨48, ![15, 15, 18, 30, 31], ![186, 186, 222, 366, 378], 6544985/10^8, 204547190/10^8⟩
theorem cell11822_ok : cell11822.linearCheck = true ∨ cell11822.check = true :=
  Or.inl (by decide +kernel)

def cell11823 : QuadraticCell :=
  ⟨48, ![15, 15, 18, 31, 31], ![186, 186, 222, 378, 378], 6544985/10^8, 191788896/10^8⟩
theorem cell11823_ok : cell11823.linearCheck = true ∨ cell11823.check = true :=
  Or.inl (by decide +kernel)

def cell11824 : QuadraticCell :=
  ⟨48, ![15, 15, 19, 30, 30], ![186, 186, 234, 366, 366], 6544985/10^8, 220346584/10^8⟩
theorem cell11824_ok : cell11824.linearCheck = true ∨ cell11824.check = true :=
  Or.inr (by decide +kernel)

def cell11825 : QuadraticCell :=
  ⟨48, ![15, 15, 19, 30, 31], ![186, 186, 234, 366, 378], 6544985/10^8, 207735022/10^8⟩
theorem cell11825_ok : cell11825.linearCheck = true ∨ cell11825.check = true :=
  Or.inl (by decide +kernel)

def cell11826 : QuadraticCell :=
  ⟨48, ![15, 15, 19, 31, 31], ![186, 186, 234, 378, 378], 6544985/10^8, 195185212/10^8⟩
theorem cell11826_ok : cell11826.linearCheck = true ∨ cell11826.check = true :=
  Or.inl (by decide +kernel)

def cell11827 : QuadraticCell :=
  ⟨48, ![15, 15, 20, 30, 31], ![186, 186, 246, 366, 378], 6544985/10^8, 210036366/10^8⟩
theorem cell11827_ok : cell11827.linearCheck = true ∨ cell11827.check = true :=
  Or.inl (by decide +kernel)

def cell11828 : QuadraticCell :=
  ⟨48, ![15, 15, 20, 31, 31], ![186, 186, 246, 378, 378], 6544985/10^8, 197745719/10^8⟩
theorem cell11828_ok : cell11828.linearCheck = true ∨ cell11828.check = true :=
  Or.inl (by decide +kernel)

def cell11829 : QuadraticCell :=
  ⟨48, ![15, 15, 21, 30, 31], ![186, 186, 258, 366, 378], 6544985/10^8, 211441268/10^8⟩
theorem cell11829_ok : cell11829.linearCheck = true ∨ cell11829.check = true :=
  Or.inl (by decide +kernel)

def cell11830 : QuadraticCell :=
  ⟨48, ![15, 15, 21, 31, 31], ![186, 186, 258, 378, 378], 6544985/10^8, 199459453/10^8⟩
theorem cell11830_ok : cell11830.linearCheck = true ∨ cell11830.check = true :=
  Or.inl (by decide +kernel)

def cell11831 : QuadraticCell :=
  ⟨48, ![15, 15, 22, 28, 32], ![186, 186, 270, 342, 390], 6544985/10^8, 220534709/10^8⟩
theorem cell11831_ok : cell11831.linearCheck = true ∨ cell11831.check = true :=
  Or.inr (by decide +kernel)

def cell11832 : QuadraticCell :=
  ⟨48, ![15, 15, 22, 29, 32], ![186, 186, 270, 354, 390], 6544985/10^8, 210443853/10^8⟩
theorem cell11832_ok : cell11832.linearCheck = true ∨ cell11832.check = true :=
  Or.inl (by decide +kernel)

def cell11833 : QuadraticCell :=
  ⟨48, ![15, 15, 22, 30, 31], ![186, 186, 270, 366, 378], 6544985/10^8, 211943652/10^8⟩
theorem cell11833_ok : cell11833.linearCheck = true ∨ cell11833.check = true :=
  Or.inl (by decide +kernel)

def cell11834 : QuadraticCell :=
  ⟨48, ![15, 15, 22, 31, 31], ![186, 186, 270, 378, 378], 6544985/10^8, 200319075/10^8⟩
theorem cell11834_ok : cell11834.linearCheck = true ∨ cell11834.check = true :=
  Or.inl (by decide +kernel)

def cell11835 : QuadraticCell :=
  ⟨48, ![15, 15, 23, 28, 32], ![186, 186, 282, 342, 390], 6544985/10^8, 219421618/10^8⟩
theorem cell11835_ok : cell11835.linearCheck = true ∨ cell11835.check = true :=
  Or.inr (by decide +kernel)

def cell11836 : QuadraticCell :=
  ⟨48, ![15, 15, 23, 29, 32], ![186, 186, 282, 354, 390], 6544985/10^8, 209854426/10^8⟩
theorem cell11836_ok : cell11836.linearCheck = true ∨ cell11836.check = true :=
  Or.inl (by decide +kernel)

def cell11837 : QuadraticCell :=
  ⟨48, ![15, 15, 23, 30, 31], ![186, 186, 282, 366, 378], 6544985/10^8, 211541347/10^8⟩
theorem cell11837_ok : cell11837.linearCheck = true ∨ cell11837.check = true :=
  Or.inl (by decide +kernel)

def cell11838 : QuadraticCell :=
  ⟨48, ![15, 15, 23, 31, 31], ![186, 186, 282, 378, 378], 6544985/10^8, 200320904/10^8⟩
theorem cell11838_ok : cell11838.linearCheck = true ∨ cell11838.check = true :=
  Or.inl (by decide +kernel)

def cell11839 : QuadraticCell :=
  ⟨48, ![15, 15, 24, 30, 31], ![186, 186, 294, 366, 378], 6544985/10^8, 210236092/10^8⟩
theorem cell11839_ok : cell11839.linearCheck = true ∨ cell11839.check = true :=
  Or.inl (by decide +kernel)

def cell11840 : QuadraticCell :=
  ⟨48, ![15, 15, 24, 31, 31], ![186, 186, 294, 378, 378], 6544985/10^8, 199464931/10^8⟩
theorem cell11840_ok : cell11840.linearCheck = true ∨ cell11840.check = true :=
  Or.inl (by decide +kernel)

def cell11841 : QuadraticCell :=
  ⟨48, ![15, 15, 25, 30, 30], ![186, 186, 306, 366, 366], 6544985/10^8, 218611838/10^8⟩
theorem cell11841_ok : cell11841.linearCheck = true ∨ cell11841.check = true :=
  Or.inr (by decide +kernel)

def cell11842 : QuadraticCell :=
  ⟨48, ![15, 15, 25, 30, 31], ![186, 186, 306, 366, 378], 6544985/10^8, 208033532/10^8⟩
theorem cell11842_ok : cell11842.linearCheck = true ∨ cell11842.check = true :=
  Or.inl (by decide +kernel)

def cell11843 : QuadraticCell :=
  ⟨48, ![15, 15, 25, 31, 31], ![186, 186, 306, 378, 378], 6544985/10^8, 197754824/10^8⟩
theorem cell11843_ok : cell11843.linearCheck = true ∨ cell11843.check = true :=
  Or.inl (by decide +kernel)

def cell11844 : QuadraticCell :=
  ⟨48, ![15, 16, 20, 30, 32], ![186, 198, 246, 366, 390], 6544985/10^8, 206346234/10^8⟩
theorem cell11844_ok : cell11844.linearCheck = true ∨ cell11844.check = true :=
  Or.inl (by decide +kernel)

def cell11845 : QuadraticCell :=
  ⟨48, ![15, 16, 20, 31, 32], ![186, 198, 246, 378, 390], 6544985/10^8, 194358391/10^8⟩
theorem cell11845_ok : cell11845.linearCheck = true ∨ cell11845.check = true :=
  Or.inl (by decide +kernel)

def cell11846 : QuadraticCell :=
  ⟨48, ![15, 16, 21, 30, 32], ![186, 198, 258, 366, 390], 6544985/10^8, 208535512/10^8⟩
theorem cell11846_ok : cell11846.linearCheck = true ∨ cell11846.check = true :=
  Or.inl (by decide +kernel)

def cell11847 : QuadraticCell :=
  ⟨48, ![15, 16, 21, 31, 32], ![186, 198, 258, 378, 390], 6544985/10^8, 196906183/10^8⟩
theorem cell11847_ok : cell11847.linearCheck = true ∨ cell11847.check = true :=
  Or.inl (by decide +kernel)

def cell11848 : QuadraticCell :=
  ⟨48, ![15, 16, 22, 30, 32], ![186, 198, 270, 366, 390], 6544985/10^8, 209833998/10^8⟩
theorem cell11848_ok : cell11848.linearCheck = true ∨ cell11848.check = true :=
  Or.inl (by decide +kernel)

def cell11849 : QuadraticCell :=
  ⟨48, ![15, 16, 22, 31, 32], ![186, 198, 270, 378, 390], 6544985/10^8, 198610796/10^8⟩
theorem cell11849_ok : cell11849.linearCheck = true ∨ cell11849.check = true :=
  Or.inl (by decide +kernel)

def cell11850 : QuadraticCell :=
  ⟨48, ![15, 16, 23, 30, 32], ![186, 198, 282, 366, 390], 6544985/10^8, 210236092/10^8⟩
theorem cell11850_ok : cell11850.linearCheck = true ∨ cell11850.check = true :=
  Or.inl (by decide +kernel)

def cell11851 : QuadraticCell :=
  ⟨48, ![15, 16, 23, 31, 32], ![186, 198, 282, 378, 390], 6544985/10^8, 199464931/10^8⟩
theorem cell11851_ok : cell11851.linearCheck = true ∨ cell11851.check = true :=
  Or.inl (by decide +kernel)

def cell11852 : QuadraticCell :=
  ⟨48, ![15, 16, 24, 30, 32], ![186, 198, 294, 366, 390], 6544985/10^8, 209740061/10^8⟩
theorem cell11852_ok : cell11852.linearCheck = true ∨ cell11852.check = true :=
  Or.inl (by decide +kernel)

def cell11853 : QuadraticCell :=
  ⟨48, ![15, 16, 25, 30, 32], ![186, 198, 306, 366, 390], 6544985/10^8, 208348042/10^8⟩
theorem cell11853_ok : cell11853.linearCheck = true ∨ cell11853.check = true :=
  Or.inl (by decide +kernel)

def cell11854 : QuadraticCell :=
  ⟨48, ![15, 16, 26, 30, 32], ![186, 198, 318, 366, 390], 6544985/10^8, 206066041/10^8⟩
theorem cell11854_ok : cell11854.linearCheck = true ∨ cell11854.check = true :=
  Or.inl (by decide +kernel)

def cell11855 : QuadraticCell :=
  ⟨48, ![15, 16, 27, 30, 32], ![186, 198, 330, 366, 390], 6544985/10^8, 202903903/10^8⟩
theorem cell11855_ok : cell11855.linearCheck = true ∨ cell11855.check = true :=
  Or.inl (by decide +kernel)

def cell11856 : QuadraticCell :=
  ⟨48, ![15, 17, 20, 30, 32], ![186, 210, 246, 366, 390], 6544985/10^8, 214620938/10^8⟩
theorem cell11856_ok : cell11856.linearCheck = true ∨ cell11856.check = true :=
  Or.inr (by decide +kernel)

def cell11857 : QuadraticCell :=
  ⟨48, ![15, 17, 21, 30, 32], ![186, 210, 258, 366, 390], 6544985/10^8, 217409285/10^8⟩
theorem cell11857_ok : cell11857.linearCheck = true ∨ cell11857.check = true :=
  Or.inr (by decide +kernel)

def cell11858 : QuadraticCell :=
  ⟨48, ![15, 17, 22, 30, 32], ![186, 210, 270, 366, 390], 6544985/10^8, 219275020/10^8⟩
theorem cell11858_ok : cell11858.linearCheck = true ∨ cell11858.check = true :=
  Or.inr (by decide +kernel)

def cell11859 : QuadraticCell :=
  ⟨48, ![15, 17, 23, 30, 32], ![186, 210, 282, 366, 390], 6544985/10^8, 220209941/10^8⟩
theorem cell11859_ok : cell11859.linearCheck = true ∨ cell11859.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell11520, cell11521, cell11522, cell11523, cell11524, cell11525, cell11526, cell11527, cell11528, cell11529, cell11530, cell11531]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11520_ok
  · exact cell11521_ok
  · exact cell11522_ok
  · exact cell11523_ok
  · exact cell11524_ok
  · exact cell11525_ok
  · exact cell11526_ok
  · exact cell11527_ok
  · exact cell11528_ok
  · exact cell11529_ok
  · exact cell11530_ok
  · exact cell11531_ok

def part1 : List QuadraticCell := [cell11532, cell11533, cell11534, cell11535, cell11536, cell11537, cell11538, cell11539, cell11540, cell11541, cell11542, cell11543]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11532_ok
  · exact cell11533_ok
  · exact cell11534_ok
  · exact cell11535_ok
  · exact cell11536_ok
  · exact cell11537_ok
  · exact cell11538_ok
  · exact cell11539_ok
  · exact cell11540_ok
  · exact cell11541_ok
  · exact cell11542_ok
  · exact cell11543_ok

def part2 : List QuadraticCell := [cell11544, cell11545, cell11546, cell11547, cell11548, cell11549, cell11550, cell11551, cell11552, cell11553, cell11554, cell11555]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11544_ok
  · exact cell11545_ok
  · exact cell11546_ok
  · exact cell11547_ok
  · exact cell11548_ok
  · exact cell11549_ok
  · exact cell11550_ok
  · exact cell11551_ok
  · exact cell11552_ok
  · exact cell11553_ok
  · exact cell11554_ok
  · exact cell11555_ok

def part3 : List QuadraticCell := [cell11556, cell11557, cell11558, cell11559, cell11560, cell11561, cell11562, cell11563, cell11564, cell11565, cell11566, cell11567]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11556_ok
  · exact cell11557_ok
  · exact cell11558_ok
  · exact cell11559_ok
  · exact cell11560_ok
  · exact cell11561_ok
  · exact cell11562_ok
  · exact cell11563_ok
  · exact cell11564_ok
  · exact cell11565_ok
  · exact cell11566_ok
  · exact cell11567_ok

def part4 : List QuadraticCell := [cell11568, cell11569, cell11570, cell11571, cell11572, cell11573, cell11574, cell11575, cell11576, cell11577, cell11578, cell11579]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11568_ok
  · exact cell11569_ok
  · exact cell11570_ok
  · exact cell11571_ok
  · exact cell11572_ok
  · exact cell11573_ok
  · exact cell11574_ok
  · exact cell11575_ok
  · exact cell11576_ok
  · exact cell11577_ok
  · exact cell11578_ok
  · exact cell11579_ok

def part5 : List QuadraticCell := [cell11580, cell11581, cell11582, cell11583, cell11584, cell11585, cell11586, cell11587, cell11588, cell11589, cell11590, cell11591]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11580_ok
  · exact cell11581_ok
  · exact cell11582_ok
  · exact cell11583_ok
  · exact cell11584_ok
  · exact cell11585_ok
  · exact cell11586_ok
  · exact cell11587_ok
  · exact cell11588_ok
  · exact cell11589_ok
  · exact cell11590_ok
  · exact cell11591_ok

def part6 : List QuadraticCell := [cell11592, cell11593, cell11594, cell11595, cell11596, cell11597, cell11598, cell11599, cell11600, cell11601, cell11602, cell11603]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11592_ok
  · exact cell11593_ok
  · exact cell11594_ok
  · exact cell11595_ok
  · exact cell11596_ok
  · exact cell11597_ok
  · exact cell11598_ok
  · exact cell11599_ok
  · exact cell11600_ok
  · exact cell11601_ok
  · exact cell11602_ok
  · exact cell11603_ok

def part7 : List QuadraticCell := [cell11604, cell11605, cell11606, cell11607, cell11608, cell11609, cell11610, cell11611, cell11612, cell11613, cell11614, cell11615]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11604_ok
  · exact cell11605_ok
  · exact cell11606_ok
  · exact cell11607_ok
  · exact cell11608_ok
  · exact cell11609_ok
  · exact cell11610_ok
  · exact cell11611_ok
  · exact cell11612_ok
  · exact cell11613_ok
  · exact cell11614_ok
  · exact cell11615_ok

def part8 : List QuadraticCell := [cell11616, cell11617, cell11618, cell11619, cell11620, cell11621, cell11622, cell11623, cell11624, cell11625, cell11626, cell11627]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11616_ok
  · exact cell11617_ok
  · exact cell11618_ok
  · exact cell11619_ok
  · exact cell11620_ok
  · exact cell11621_ok
  · exact cell11622_ok
  · exact cell11623_ok
  · exact cell11624_ok
  · exact cell11625_ok
  · exact cell11626_ok
  · exact cell11627_ok

def part9 : List QuadraticCell := [cell11628, cell11629, cell11630, cell11631, cell11632, cell11633, cell11634, cell11635, cell11636, cell11637, cell11638, cell11639]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11628_ok
  · exact cell11629_ok
  · exact cell11630_ok
  · exact cell11631_ok
  · exact cell11632_ok
  · exact cell11633_ok
  · exact cell11634_ok
  · exact cell11635_ok
  · exact cell11636_ok
  · exact cell11637_ok
  · exact cell11638_ok
  · exact cell11639_ok

def part10 : List QuadraticCell := [cell11640, cell11641, cell11642, cell11643, cell11644, cell11645, cell11646, cell11647, cell11648, cell11649, cell11650, cell11651]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11640_ok
  · exact cell11641_ok
  · exact cell11642_ok
  · exact cell11643_ok
  · exact cell11644_ok
  · exact cell11645_ok
  · exact cell11646_ok
  · exact cell11647_ok
  · exact cell11648_ok
  · exact cell11649_ok
  · exact cell11650_ok
  · exact cell11651_ok

def part11 : List QuadraticCell := [cell11652, cell11653, cell11654, cell11655, cell11656, cell11657, cell11658, cell11659, cell11660, cell11661, cell11662, cell11663]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11652_ok
  · exact cell11653_ok
  · exact cell11654_ok
  · exact cell11655_ok
  · exact cell11656_ok
  · exact cell11657_ok
  · exact cell11658_ok
  · exact cell11659_ok
  · exact cell11660_ok
  · exact cell11661_ok
  · exact cell11662_ok
  · exact cell11663_ok

def part12 : List QuadraticCell := [cell11664, cell11665, cell11666, cell11667, cell11668, cell11669, cell11670, cell11671, cell11672, cell11673, cell11674, cell11675]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11664_ok
  · exact cell11665_ok
  · exact cell11666_ok
  · exact cell11667_ok
  · exact cell11668_ok
  · exact cell11669_ok
  · exact cell11670_ok
  · exact cell11671_ok
  · exact cell11672_ok
  · exact cell11673_ok
  · exact cell11674_ok
  · exact cell11675_ok

def part13 : List QuadraticCell := [cell11676, cell11677, cell11678, cell11679, cell11680, cell11681, cell11682, cell11683, cell11684, cell11685, cell11686, cell11687]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11676_ok
  · exact cell11677_ok
  · exact cell11678_ok
  · exact cell11679_ok
  · exact cell11680_ok
  · exact cell11681_ok
  · exact cell11682_ok
  · exact cell11683_ok
  · exact cell11684_ok
  · exact cell11685_ok
  · exact cell11686_ok
  · exact cell11687_ok

def part14 : List QuadraticCell := [cell11688, cell11689, cell11690, cell11691, cell11692, cell11693, cell11694, cell11695, cell11696, cell11697, cell11698, cell11699]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11688_ok
  · exact cell11689_ok
  · exact cell11690_ok
  · exact cell11691_ok
  · exact cell11692_ok
  · exact cell11693_ok
  · exact cell11694_ok
  · exact cell11695_ok
  · exact cell11696_ok
  · exact cell11697_ok
  · exact cell11698_ok
  · exact cell11699_ok

def part15 : List QuadraticCell := [cell11700, cell11701, cell11702, cell11703, cell11704, cell11705, cell11706, cell11707, cell11708, cell11709, cell11710, cell11711]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11700_ok
  · exact cell11701_ok
  · exact cell11702_ok
  · exact cell11703_ok
  · exact cell11704_ok
  · exact cell11705_ok
  · exact cell11706_ok
  · exact cell11707_ok
  · exact cell11708_ok
  · exact cell11709_ok
  · exact cell11710_ok
  · exact cell11711_ok

def part16 : List QuadraticCell := [cell11712, cell11713, cell11714, cell11715, cell11716, cell11717, cell11718, cell11719, cell11720, cell11721, cell11722, cell11723]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11712_ok
  · exact cell11713_ok
  · exact cell11714_ok
  · exact cell11715_ok
  · exact cell11716_ok
  · exact cell11717_ok
  · exact cell11718_ok
  · exact cell11719_ok
  · exact cell11720_ok
  · exact cell11721_ok
  · exact cell11722_ok
  · exact cell11723_ok

def part17 : List QuadraticCell := [cell11724, cell11725, cell11726, cell11727, cell11728, cell11729, cell11730, cell11731, cell11732, cell11733, cell11734, cell11735]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11724_ok
  · exact cell11725_ok
  · exact cell11726_ok
  · exact cell11727_ok
  · exact cell11728_ok
  · exact cell11729_ok
  · exact cell11730_ok
  · exact cell11731_ok
  · exact cell11732_ok
  · exact cell11733_ok
  · exact cell11734_ok
  · exact cell11735_ok

def part18 : List QuadraticCell := [cell11736, cell11737, cell11738, cell11739, cell11740, cell11741, cell11742, cell11743, cell11744, cell11745, cell11746, cell11747]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11736_ok
  · exact cell11737_ok
  · exact cell11738_ok
  · exact cell11739_ok
  · exact cell11740_ok
  · exact cell11741_ok
  · exact cell11742_ok
  · exact cell11743_ok
  · exact cell11744_ok
  · exact cell11745_ok
  · exact cell11746_ok
  · exact cell11747_ok

def part19 : List QuadraticCell := [cell11748, cell11749, cell11750, cell11751, cell11752, cell11753, cell11754, cell11755, cell11756, cell11757, cell11758, cell11759]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11748_ok
  · exact cell11749_ok
  · exact cell11750_ok
  · exact cell11751_ok
  · exact cell11752_ok
  · exact cell11753_ok
  · exact cell11754_ok
  · exact cell11755_ok
  · exact cell11756_ok
  · exact cell11757_ok
  · exact cell11758_ok
  · exact cell11759_ok

def part20 : List QuadraticCell := [cell11760, cell11761, cell11762, cell11763, cell11764, cell11765, cell11766, cell11767, cell11768, cell11769, cell11770, cell11771]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11760_ok
  · exact cell11761_ok
  · exact cell11762_ok
  · exact cell11763_ok
  · exact cell11764_ok
  · exact cell11765_ok
  · exact cell11766_ok
  · exact cell11767_ok
  · exact cell11768_ok
  · exact cell11769_ok
  · exact cell11770_ok
  · exact cell11771_ok

def part21 : List QuadraticCell := [cell11772, cell11773, cell11774, cell11775, cell11776, cell11777, cell11778, cell11779, cell11780, cell11781, cell11782, cell11783]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11772_ok
  · exact cell11773_ok
  · exact cell11774_ok
  · exact cell11775_ok
  · exact cell11776_ok
  · exact cell11777_ok
  · exact cell11778_ok
  · exact cell11779_ok
  · exact cell11780_ok
  · exact cell11781_ok
  · exact cell11782_ok
  · exact cell11783_ok

def part22 : List QuadraticCell := [cell11784, cell11785, cell11786, cell11787, cell11788, cell11789, cell11790, cell11791, cell11792, cell11793, cell11794, cell11795]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11784_ok
  · exact cell11785_ok
  · exact cell11786_ok
  · exact cell11787_ok
  · exact cell11788_ok
  · exact cell11789_ok
  · exact cell11790_ok
  · exact cell11791_ok
  · exact cell11792_ok
  · exact cell11793_ok
  · exact cell11794_ok
  · exact cell11795_ok

def part23 : List QuadraticCell := [cell11796, cell11797, cell11798, cell11799, cell11800, cell11801, cell11802, cell11803, cell11804, cell11805, cell11806, cell11807]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11796_ok
  · exact cell11797_ok
  · exact cell11798_ok
  · exact cell11799_ok
  · exact cell11800_ok
  · exact cell11801_ok
  · exact cell11802_ok
  · exact cell11803_ok
  · exact cell11804_ok
  · exact cell11805_ok
  · exact cell11806_ok
  · exact cell11807_ok

def part24 : List QuadraticCell := [cell11808, cell11809, cell11810, cell11811, cell11812, cell11813, cell11814, cell11815, cell11816, cell11817, cell11818, cell11819]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11808_ok
  · exact cell11809_ok
  · exact cell11810_ok
  · exact cell11811_ok
  · exact cell11812_ok
  · exact cell11813_ok
  · exact cell11814_ok
  · exact cell11815_ok
  · exact cell11816_ok
  · exact cell11817_ok
  · exact cell11818_ok
  · exact cell11819_ok

def part25 : List QuadraticCell := [cell11820, cell11821, cell11822, cell11823, cell11824, cell11825, cell11826, cell11827, cell11828, cell11829, cell11830, cell11831]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11820_ok
  · exact cell11821_ok
  · exact cell11822_ok
  · exact cell11823_ok
  · exact cell11824_ok
  · exact cell11825_ok
  · exact cell11826_ok
  · exact cell11827_ok
  · exact cell11828_ok
  · exact cell11829_ok
  · exact cell11830_ok
  · exact cell11831_ok

def part26 : List QuadraticCell := [cell11832, cell11833, cell11834, cell11835, cell11836, cell11837, cell11838, cell11839, cell11840, cell11841, cell11842, cell11843]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11832_ok
  · exact cell11833_ok
  · exact cell11834_ok
  · exact cell11835_ok
  · exact cell11836_ok
  · exact cell11837_ok
  · exact cell11838_ok
  · exact cell11839_ok
  · exact cell11840_ok
  · exact cell11841_ok
  · exact cell11842_ok
  · exact cell11843_ok

def part27 : List QuadraticCell := [cell11844, cell11845, cell11846, cell11847, cell11848, cell11849, cell11850, cell11851, cell11852, cell11853, cell11854, cell11855]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11844_ok
  · exact cell11845_ok
  · exact cell11846_ok
  · exact cell11847_ok
  · exact cell11848_ok
  · exact cell11849_ok
  · exact cell11850_ok
  · exact cell11851_ok
  · exact cell11852_ok
  · exact cell11853_ok
  · exact cell11854_ok
  · exact cell11855_ok

def part28 : List QuadraticCell := [cell11856, cell11857, cell11858, cell11859]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact cell11856_ok
  · exact cell11857_ok
  · exact cell11858_ok
  · exact cell11859_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles48_11520_11860
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_11520_11860.all_physical
