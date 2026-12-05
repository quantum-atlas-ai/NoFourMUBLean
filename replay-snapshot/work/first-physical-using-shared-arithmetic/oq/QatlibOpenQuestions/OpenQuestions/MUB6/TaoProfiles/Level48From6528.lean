module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_6528_6912

def cell6528 : QuadraticCell :=
  ⟨48, ![2, 6, 17, 19, 39], ![30, 78, 210, 234, 474], 6544985/10^8, 215134708/10^8⟩
theorem cell6528_ok : cell6528.linearCheck = true ∨ cell6528.check = true :=
  Or.inr (by decide +kernel)

def cell6529 : QuadraticCell :=
  ⟨48, ![2, 6, 17, 39, 39], ![30, 78, 210, 474, 474], 6544985/10^8, 283168132/10^8⟩
theorem cell6529_ok : cell6529.linearCheck = true ∨ cell6529.check = true :=
  Or.inl (by decide +kernel)

def cell6530 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 18, 38], ![30, 78, 222, 222, 462], 6544985/10^8, 202879789/10^8⟩
theorem cell6530_ok : cell6530.linearCheck = true ∨ cell6530.check = true :=
  Or.inl (by decide +kernel)

def cell6531 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 18, 39], ![30, 78, 222, 222, 474], 6544985/10^8, 214988100/10^8⟩
theorem cell6531_ok : cell6531.linearCheck = true ∨ cell6531.check = true :=
  Or.inr (by decide +kernel)

def cell6532 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 19, 38], ![30, 78, 222, 234, 462], 6544985/10^8, 189905762/10^8⟩
theorem cell6532_ok : cell6532.linearCheck = true ∨ cell6532.check = true :=
  Or.inl (by decide +kernel)

def cell6533 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 19, 39], ![30, 78, 222, 234, 474], 6544985/10^8, 202058195/10^8⟩
theorem cell6533_ok : cell6533.linearCheck = true ∨ cell6533.check = true :=
  Or.inl (by decide +kernel)

def cell6534 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 19, 40], ![30, 78, 222, 234, 486], 6544985/10^8, 214798234/10^8⟩
theorem cell6534_ok : cell6534.linearCheck = true ∨ cell6534.check = true :=
  Or.inr (by decide +kernel)

def cell6535 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 20, 40], ![30, 78, 222, 246, 486], 6544985/10^8, 202346625/10^8⟩
theorem cell6535_ok : cell6535.linearCheck = true ∨ cell6535.check = true :=
  Or.inl (by decide +kernel)

def cell6536 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 20, 41], ![30, 78, 222, 246, 498], 6544985/10^8, 215395798/10^8⟩
theorem cell6536_ok : cell6536.linearCheck = true ∨ cell6536.check = true :=
  Or.inr (by decide +kernel)

def cell6537 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 21, 40], ![30, 78, 222, 258, 486], 6544985/10^8, 190665428/10^8⟩
theorem cell6537_ok : cell6537.linearCheck = true ∨ cell6537.check = true :=
  Or.inl (by decide +kernel)

def cell6538 : QuadraticCell :=
  ⟨48, ![2, 6, 18, 21, 41], ![30, 78, 222, 258, 498], 6544985/10^8, 203735466/10^8⟩
theorem cell6538_ok : cell6538.linearCheck = true ∨ cell6538.check = true :=
  Or.inl (by decide +kernel)

def cell6539 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 19, 38], ![30, 78, 234, 234, 462], 6544985/10^8, 176947433/10^8⟩
theorem cell6539_ok : cell6539.linearCheck = true ∨ cell6539.check = true :=
  Or.inl (by decide +kernel)

def cell6540 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 19, 39], ![30, 78, 234, 234, 474], 6544985/10^8, 189149018/10^8⟩
theorem cell6540_ok : cell6540.linearCheck = true ∨ cell6540.check = true :=
  Or.inl (by decide +kernel)

def cell6541 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 19, 40], ![30, 78, 234, 234, 486], 6544985/10^8, 201920681/10^8⟩
theorem cell6541_ok : cell6541.linearCheck = true ∨ cell6541.check = true :=
  Or.inl (by decide +kernel)

def cell6542 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 19, 41], ![30, 78, 234, 234, 498], 6544985/10^8, 214962244/10^8⟩
theorem cell6542_ok : cell6542.linearCheck = true ∨ cell6542.check = true :=
  Or.inr (by decide +kernel)

def cell6543 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 20, 40], ![30, 78, 234, 246, 486], 6544985/10^8, 189518112/10^8⟩
theorem cell6543_ok : cell6543.linearCheck = true ∨ cell6543.check = true :=
  Or.inl (by decide +kernel)

def cell6544 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 20, 41], ![30, 78, 234, 246, 498], 6544985/10^8, 202577794/10^8⟩
theorem cell6544_ok : cell6544.linearCheck = true ∨ cell6544.check = true :=
  Or.inl (by decide +kernel)

def cell6545 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 21, 40], ![30, 78, 234, 258, 486], 6544985/10^8, 177923603/10^8⟩
theorem cell6545_ok : cell6545.linearCheck = true ∨ cell6545.check = true :=
  Or.inl (by decide +kernel)

def cell6546 : QuadraticCell :=
  ⟨48, ![2, 6, 19, 21, 41], ![30, 78, 234, 258, 498], 6544985/10^8, 191000257/10^8⟩
theorem cell6546_ok : cell6546.linearCheck = true ∨ cell6546.check = true :=
  Or.inl (by decide +kernel)

def cell6547 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 20, 22], ![30, 90, 90, 246, 270], 6544985/10^8, 287523691/10^8⟩
theorem cell6547_ok : cell6547.linearCheck = true ∨ cell6547.check = true :=
  Or.inl (by decide +kernel)

def cell6548 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 20, 23], ![30, 90, 90, 246, 282], 6544985/10^8, 275023143/10^8⟩
theorem cell6548_ok : cell6548.linearCheck = true ∨ cell6548.check = true :=
  Or.inr (by decide +kernel)

def cell6549 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 21, 22], ![30, 90, 90, 258, 270], 6544985/10^8, 274449378/10^8⟩
theorem cell6549_ok : cell6549.linearCheck = true ∨ cell6549.check = true :=
  Or.inr (by decide +kernel)

def cell6550 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 23, 24], ![30, 90, 90, 282, 294], 6544985/10^8, 225085588/10^8⟩
theorem cell6550_ok : cell6550.linearCheck = true ∨ cell6550.check = true :=
  Or.inr (by decide +kernel)

def cell6551 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 23, 25], ![30, 90, 90, 282, 306], 6544985/10^8, 214593614/10^8⟩
theorem cell6551_ok : cell6551.linearCheck = true ∨ cell6551.check = true :=
  Or.inr (by decide +kernel)

def cell6552 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 24, 24], ![30, 90, 90, 294, 294], 6544985/10^8, 213642789/10^8⟩
theorem cell6552_ok : cell6552.linearCheck = true ∨ cell6552.check = true :=
  Or.inr (by decide +kernel)

def cell6553 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 24, 25], ![30, 90, 90, 294, 306], 6544985/10^8, 203394731/10^8⟩
theorem cell6553_ok : cell6553.linearCheck = true ∨ cell6553.check = true :=
  Or.inl (by decide +kernel)

def cell6554 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 25, 25], ![30, 90, 90, 306, 306], 6544985/10^8, 193488495/10^8⟩
theorem cell6554_ok : cell6554.linearCheck = true ∨ cell6554.check = true :=
  Or.inl (by decide +kernel)

def cell6555 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 30, 32], ![30, 90, 90, 366, 390], 6544985/10^8, 198502240/10^8⟩
theorem cell6555_ok : cell6555.linearCheck = true ∨ cell6555.check = true :=
  Or.inl (by decide +kernel)

def cell6556 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 30, 33], ![30, 90, 90, 366, 402], 6544985/10^8, 209682775/10^8⟩
theorem cell6556_ok : cell6556.linearCheck = true ∨ cell6556.check = true :=
  Or.inl (by decide +kernel)

def cell6557 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 31, 32], ![30, 90, 90, 378, 390], 6544985/10^8, 207606039/10^8⟩
theorem cell6557_ok : cell6557.linearCheck = true ∨ cell6557.check = true :=
  Or.inl (by decide +kernel)

def cell6558 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 31, 33], ![30, 90, 90, 378, 402], 6544985/10^8, 219076561/10^8⟩
theorem cell6558_ok : cell6558.linearCheck = true ∨ cell6558.check = true :=
  Or.inr (by decide +kernel)

def cell6559 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 32, 32], ![30, 90, 90, 390, 390], 6544985/10^8, 218183725/10^8⟩
theorem cell6559_ok : cell6559.linearCheck = true ∨ cell6559.check = true :=
  Or.inr (by decide +kernel)

def cell6560 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 34, 35], ![30, 90, 90, 414, 426], 6544985/10^8, 279758302/10^8⟩
theorem cell6560_ok : cell6560.linearCheck = true ∨ cell6560.check = true :=
  Or.inl (by decide +kernel)

def cell6561 : QuadraticCell :=
  ⟨48, ![2, 7, 7, 35, 35], ![30, 90, 90, 426, 426], 6544985/10^8, 292728630/10^8⟩
theorem cell6561_ok : cell6561.linearCheck = true ∨ cell6561.check = true :=
  Or.inl (by decide +kernel)

def cell6562 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 20, 22], ![30, 90, 102, 246, 270], 6544985/10^8, 289129763/10^8⟩
theorem cell6562_ok : cell6562.linearCheck = true ∨ cell6562.check = true :=
  Or.inl (by decide +kernel)

def cell6563 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 20, 23], ![30, 90, 102, 246, 282], 6544985/10^8, 276465042/10^8⟩
theorem cell6563_ok : cell6563.linearCheck = true ∨ cell6563.check = true :=
  Or.inr (by decide +kernel)

def cell6564 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 21, 22], ![30, 90, 102, 258, 270], 6544985/10^8, 276050613/10^8⟩
theorem cell6564_ok : cell6564.linearCheck = true ∨ cell6564.check = true :=
  Or.inr (by decide +kernel)

def cell6565 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 23, 25], ![30, 90, 102, 282, 306], 6544985/10^8, 214946488/10^8⟩
theorem cell6565_ok : cell6565.linearCheck = true ∨ cell6565.check = true :=
  Or.inr (by decide +kernel)

def cell6566 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 24, 24], ![30, 90, 102, 294, 294], 6544985/10^8, 214084175/10^8⟩
theorem cell6566_ok : cell6566.linearCheck = true ∨ cell6566.check = true :=
  Or.inr (by decide +kernel)

def cell6567 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 24, 25], ![30, 90, 102, 294, 306], 6544985/10^8, 203346718/10^8⟩
theorem cell6567_ok : cell6567.linearCheck = true ∨ cell6567.check = true :=
  Or.inl (by decide +kernel)

def cell6568 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 25, 25], ![30, 90, 102, 306, 306], 6544985/10^8, 192898800/10^8⟩
theorem cell6568_ok : cell6568.linearCheck = true ∨ cell6568.check = true :=
  Or.inl (by decide +kernel)

def cell6569 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 30, 32], ![30, 90, 102, 366, 390], 6544985/10^8, 188628610/10^8⟩
theorem cell6569_ok : cell6569.linearCheck = true ∨ cell6569.check = true :=
  Or.inl (by decide +kernel)

def cell6570 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 30, 33], ![30, 90, 102, 366, 402], 6544985/10^8, 199512409/10^8⟩
theorem cell6570_ok : cell6570.linearCheck = true ∨ cell6570.check = true :=
  Or.inl (by decide +kernel)

def cell6571 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 31, 32], ![30, 90, 102, 378, 390], 6544985/10^8, 197328667/10^8⟩
theorem cell6571_ok : cell6571.linearCheck = true ∨ cell6571.check = true :=
  Or.inl (by decide +kernel)

def cell6572 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 31, 33], ![30, 90, 102, 378, 402], 6544985/10^8, 208551185/10^8⟩
theorem cell6572_ok : cell6572.linearCheck = true ∨ cell6572.check = true :=
  Or.inl (by decide +kernel)

def cell6573 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 32, 32], ![30, 90, 102, 390, 390], 6544985/10^8, 207606039/10^8⟩
theorem cell6573_ok : cell6573.linearCheck = true ∨ cell6573.check = true :=
  Or.inl (by decide +kernel)

def cell6574 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 32, 33], ![30, 90, 102, 390, 402], 6544985/10^8, 219076561/10^8⟩
theorem cell6574_ok : cell6574.linearCheck = true ∨ cell6574.check = true :=
  Or.inr (by decide +kernel)

def cell6575 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 34, 36], ![30, 90, 102, 414, 438], 6544985/10^8, 281600055/10^8⟩
theorem cell6575_ok : cell6575.linearCheck = true ∨ cell6575.check = true :=
  Or.inl (by decide +kernel)

def cell6576 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 34, 37], ![30, 90, 102, 414, 450], 6544985/10^8, 294610994/10^8⟩
theorem cell6576_ok : cell6576.linearCheck = true ∨ cell6576.check = true :=
  Or.inl (by decide +kernel)

def cell6577 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 35, 35], ![30, 90, 102, 426, 426], 6544985/10^8, 281450210/10^8⟩
theorem cell6577_ok : cell6577.linearCheck = true ∨ cell6577.check = true :=
  Or.inl (by decide +kernel)

def cell6578 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 35, 36], ![30, 90, 102, 426, 438], 6544985/10^8, 294528530/10^8⟩
theorem cell6578_ok : cell6578.linearCheck = true ∨ cell6578.check = true :=
  Or.inl (by decide +kernel)

def cell6579 : QuadraticCell :=
  ⟨48, ![2, 7, 8, 35, 37], ![30, 90, 102, 426, 450], 6544985/10^8, 307529913/10^8⟩
theorem cell6579_ok : cell6579.linearCheck = true ∨ cell6579.check = true :=
  Or.inl (by decide +kernel)

def cell6580 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 20, 22], ![30, 90, 114, 246, 270], 6544985/10^8, 289617211/10^8⟩
theorem cell6580_ok : cell6580.linearCheck = true ∨ cell6580.check = true :=
  Or.inl (by decide +kernel)

def cell6581 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 20, 23], ![30, 90, 114, 246, 282], 6544985/10^8, 276814846/10^8⟩
theorem cell6581_ok : cell6581.linearCheck = true ∨ cell6581.check = true :=
  Or.inr (by decide +kernel)

def cell6582 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 21, 22], ![30, 90, 114, 258, 270], 6544985/10^8, 276561114/10^8⟩
theorem cell6582_ok : cell6582.linearCheck = true ∨ cell6582.check = true :=
  Or.inr (by decide +kernel)

def cell6583 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 23, 25], ![30, 90, 114, 282, 306], 6544985/10^8, 214383388/10^8⟩
theorem cell6583_ok : cell6583.linearCheck = true ∨ cell6583.check = true :=
  Or.inr (by decide +kernel)

def cell6584 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 24, 24], ![30, 90, 114, 294, 294], 6544985/10^8, 213612791/10^8⟩
theorem cell6584_ok : cell6584.linearCheck = true ∨ cell6584.check = true :=
  Or.inr (by decide +kernel)

def cell6585 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 24, 25], ![30, 90, 114, 294, 306], 6544985/10^8, 202428198/10^8⟩
theorem cell6585_ok : cell6585.linearCheck = true ∨ cell6585.check = true :=
  Or.inl (by decide +kernel)

def cell6586 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 25, 25], ![30, 90, 114, 306, 306], 6544985/10^8, 191484026/10^8⟩
theorem cell6586_ok : cell6586.linearCheck = true ∨ cell6586.check = true :=
  Or.inl (by decide +kernel)

def cell6587 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 30, 32], ![30, 90, 114, 366, 390], 6544985/10^8, 178040751/10^8⟩
theorem cell6587_ok : cell6587.linearCheck = true ∨ cell6587.check = true :=
  Or.inl (by decide +kernel)

def cell6588 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 30, 33], ![30, 90, 114, 366, 402], 6544985/10^8, 188628610/10^8⟩
theorem cell6588_ok : cell6588.linearCheck = true ∨ cell6588.check = true :=
  Or.inl (by decide +kernel)

def cell6589 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 31, 32], ![30, 90, 114, 378, 390], 6544985/10^8, 186348636/10^8⟩
theorem cell6589_ok : cell6589.linearCheck = true ∨ cell6589.check = true :=
  Or.inl (by decide +kernel)

def cell6590 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 31, 33], ![30, 90, 114, 378, 402], 6544985/10^8, 197328667/10^8⟩
theorem cell6590_ok : cell6590.linearCheck = true ∨ cell6590.check = true :=
  Or.inl (by decide +kernel)

def cell6591 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 32, 32], ![30, 90, 114, 390, 390], 6544985/10^8, 196336958/10^8⟩
theorem cell6591_ok : cell6591.linearCheck = true ∨ cell6591.check = true :=
  Or.inl (by decide +kernel)

def cell6592 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 32, 33], ![30, 90, 114, 390, 402], 6544985/10^8, 207606039/10^8⟩
theorem cell6592_ok : cell6592.linearCheck = true ∨ cell6592.check = true :=
  Or.inl (by decide +kernel)

def cell6593 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 34, 37], ![30, 90, 114, 414, 450], 6544985/10^8, 282732283/10^8⟩
theorem cell6593_ok : cell6593.linearCheck = true ∨ cell6593.check = true :=
  Or.inl (by decide +kernel)

def cell6594 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 35, 36], ![30, 90, 114, 426, 438], 6544985/10^8, 282585871/10^8⟩
theorem cell6594_ok : cell6594.linearCheck = true ∨ cell6594.check = true :=
  Or.inl (by decide +kernel)

def cell6595 : QuadraticCell :=
  ⟨48, ![2, 7, 9, 35, 37], ![30, 90, 114, 426, 450], 6544985/10^8, 295611245/10^8⟩
theorem cell6595_ok : cell6595.linearCheck = true ∨ cell6595.check = true :=
  Or.inl (by decide +kernel)

def cell6596 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 14, 38], ![30, 90, 174, 174, 462], 6544985/10^8, 302759828/10^8⟩
theorem cell6596_ok : cell6596.linearCheck = true ∨ cell6596.check = true :=
  Or.inl (by decide +kernel)

def cell6597 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 14, 39], ![30, 90, 174, 174, 474], 6544985/10^8, 314973738/10^8⟩
theorem cell6597_ok : cell6597.linearCheck = true ∨ cell6597.check = true :=
  Or.inl (by decide +kernel)

def cell6598 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 15, 38], ![30, 90, 174, 186, 462], 6544985/10^8, 290621363/10^8⟩
theorem cell6598_ok : cell6598.linearCheck = true ∨ cell6598.check = true :=
  Or.inl (by decide +kernel)

def cell6599 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 15, 39], ![30, 90, 174, 186, 474], 6544985/10^8, 302759828/10^8⟩
theorem cell6599_ok : cell6599.linearCheck = true ∨ cell6599.check = true :=
  Or.inl (by decide +kernel)

def cell6600 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 16, 38], ![30, 90, 174, 198, 462], 6544985/10^8, 277998125/10^8⟩
theorem cell6600_ok : cell6600.linearCheck = true ∨ cell6600.check = true :=
  Or.inl (by decide +kernel)

def cell6601 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 16, 39], ![30, 90, 174, 198, 474], 6544985/10^8, 290080017/10^8⟩
theorem cell6601_ok : cell6601.linearCheck = true ∨ cell6601.check = true :=
  Or.inl (by decide +kernel)

def cell6602 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 16, 40], ![30, 90, 174, 198, 486], 6544985/10^8, 302759828/10^8⟩
theorem cell6602_ok : cell6602.linearCheck = true ∨ cell6602.check = true :=
  Or.inl (by decide +kernel)

def cell6603 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 16, 41], ![30, 90, 174, 198, 498], 6544985/10^8, 315761982/10^8⟩
theorem cell6603_ok : cell6603.linearCheck = true ∨ cell6603.check = true :=
  Or.inl (by decide +kernel)

def cell6604 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 17, 39], ![30, 90, 174, 210, 474], 6544985/10^8, 277102479/10^8⟩
theorem cell6604_ok : cell6604.linearCheck = true ∨ cell6604.check = true :=
  Or.inr (by decide +kernel)

def cell6605 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 17, 40], ![30, 90, 174, 210, 486], 6544985/10^8, 289764737/10^8⟩
theorem cell6605_ok : cell6605.linearCheck = true ∨ cell6605.check = true :=
  Or.inl (by decide +kernel)

def cell6606 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 17, 41], ![30, 90, 174, 210, 498], 6544985/10^8, 302759828/10^8⟩
theorem cell6606_ok : cell6606.linearCheck = true ∨ cell6606.check = true :=
  Or.inl (by decide +kernel)

def cell6607 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 37, 39], ![30, 90, 174, 450, 474], 6544985/10^8, 282718375/10^8⟩
theorem cell6607_ok : cell6607.linearCheck = true ∨ cell6607.check = true :=
  Or.inl (by decide +kernel)

def cell6608 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 38, 38], ![30, 90, 174, 462, 462], 6544985/10^8, 283144195/10^8⟩
theorem cell6608_ok : cell6608.linearCheck = true ∨ cell6608.check = true :=
  Or.inl (by decide +kernel)

def cell6609 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 38, 39], ![30, 90, 174, 462, 474], 6544985/10^8, 295589871/10^8⟩
theorem cell6609_ok : cell6609.linearCheck = true ∨ cell6609.check = true :=
  Or.inl (by decide +kernel)

def cell6610 : QuadraticCell :=
  ⟨48, ![2, 7, 14, 39, 39], ![30, 90, 174, 474, 474], 6544985/10^8, 308088160/10^8⟩
theorem cell6610_ok : cell6610.linearCheck = true ∨ cell6610.check = true :=
  Or.inl (by decide +kernel)

def cell6611 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 15, 38], ![30, 90, 186, 186, 462], 6544985/10^8, 278568206/10^8⟩
theorem cell6611_ok : cell6611.linearCheck = true ∨ cell6611.check = true :=
  Or.inl (by decide +kernel)

def cell6612 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 15, 39], ![30, 90, 186, 186, 474], 6544985/10^8, 290621363/10^8⟩
theorem cell6612_ok : cell6612.linearCheck = true ∨ cell6612.check = true :=
  Or.inl (by decide +kernel)

def cell6613 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 16, 39], ![30, 90, 186, 198, 474], 6544985/10^8, 277998125/10^8⟩
theorem cell6613_ok : cell6613.linearCheck = true ∨ cell6613.check = true :=
  Or.inl (by decide +kernel)

def cell6614 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 16, 40], ![30, 90, 186, 198, 486], 6544985/10^8, 290621363/10^8⟩
theorem cell6614_ok : cell6614.linearCheck = true ∨ cell6614.check = true :=
  Or.inl (by decide +kernel)

def cell6615 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 16, 41], ![30, 90, 186, 198, 498], 6544985/10^8, 303598991/10^8⟩
theorem cell6615_ok : cell6615.linearCheck = true ∨ cell6615.check = true :=
  Or.inl (by decide +kernel)

def cell6616 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 17, 40], ![30, 90, 186, 210, 486], 6544985/10^8, 277653402/10^8⟩
theorem cell6616_ok : cell6616.linearCheck = true ∨ cell6616.check = true :=
  Or.inr (by decide +kernel)

def cell6617 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 17, 41], ![30, 90, 186, 210, 498], 6544985/10^8, 290621363/10^8⟩
theorem cell6617_ok : cell6617.linearCheck = true ∨ cell6617.check = true :=
  Or.inl (by decide +kernel)

def cell6618 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 38, 39], ![30, 90, 186, 462, 474], 6544985/10^8, 283144195/10^8⟩
theorem cell6618_ok : cell6618.linearCheck = true ∨ cell6618.check = true :=
  Or.inl (by decide +kernel)

def cell6619 : QuadraticCell :=
  ⟨48, ![2, 7, 15, 39, 39], ![30, 90, 186, 474, 474], 6544985/10^8, 295589871/10^8⟩
theorem cell6619_ok : cell6619.linearCheck = true ∨ cell6619.check = true :=
  Or.inl (by decide +kernel)

def cell6620 : QuadraticCell :=
  ⟨48, ![2, 7, 16, 16, 40], ![30, 90, 198, 198, 486], 6544985/10^8, 277998125/10^8⟩
theorem cell6620_ok : cell6620.linearCheck = true ∨ cell6620.check = true :=
  Or.inl (by decide +kernel)

def cell6621 : QuadraticCell :=
  ⟨48, ![2, 7, 16, 16, 41], ![30, 90, 198, 198, 498], 6544985/10^8, 290955753/10^8⟩
theorem cell6621_ok : cell6621.linearCheck = true ∨ cell6621.check = true :=
  Or.inl (by decide +kernel)

def cell6622 : QuadraticCell :=
  ⟨48, ![2, 7, 16, 17, 36], ![30, 90, 198, 210, 438], 6544985/10^8, 220283206/10^8⟩
theorem cell6622_ok : cell6622.linearCheck = true ∨ cell6622.check = true :=
  Or.inr (by decide +kernel)

def cell6623 : QuadraticCell :=
  ⟨48, ![2, 7, 16, 17, 41], ![30, 90, 198, 210, 498], 6544985/10^8, 277998125/10^8⟩
theorem cell6623_ok : cell6623.linearCheck = true ∨ cell6623.check = true :=
  Or.inl (by decide +kernel)

def cell6624 : QuadraticCell :=
  ⟨48, ![2, 7, 16, 19, 38], ![30, 90, 198, 234, 462], 6544985/10^8, 214531827/10^8⟩
theorem cell6624_ok : cell6624.linearCheck = true ∨ cell6624.check = true :=
  Or.inr (by decide +kernel)

def cell6625 : QuadraticCell :=
  ⟨48, ![2, 7, 16, 39, 39], ![30, 90, 198, 474, 474], 6544985/10^8, 283791752/10^8⟩
theorem cell6625_ok : cell6625.linearCheck = true ∨ cell6625.check = true :=
  Or.inl (by decide +kernel)

def cell6626 : QuadraticCell :=
  ⟨48, ![2, 7, 17, 17, 36], ![30, 90, 210, 210, 438], 6544985/10^8, 207651505/10^8⟩
theorem cell6626_ok : cell6626.linearCheck = true ∨ cell6626.check = true :=
  Or.inl (by decide +kernel)

def cell6627 : QuadraticCell :=
  ⟨48, ![2, 7, 17, 17, 37], ![30, 90, 210, 210, 450], 6544985/10^8, 217017964/10^8⟩
theorem cell6627_ok : cell6627.linearCheck = true ∨ cell6627.check = true :=
  Or.inr (by decide +kernel)

def cell6628 : QuadraticCell :=
  ⟨48, ![2, 7, 17, 18, 38], ![30, 90, 210, 222, 462], 6544985/10^8, 214734621/10^8⟩
theorem cell6628_ok : cell6628.linearCheck = true ∨ cell6628.check = true :=
  Or.inr (by decide +kernel)

def cell6629 : QuadraticCell :=
  ⟨48, ![2, 7, 17, 19, 38], ![30, 90, 210, 234, 462], 6544985/10^8, 201682099/10^8⟩
theorem cell6629_ok : cell6629.linearCheck = true ∨ cell6629.check = true :=
  Or.inl (by decide +kernel)

def cell6630 : QuadraticCell :=
  ⟨48, ![2, 7, 17, 19, 39], ![30, 90, 210, 234, 474], 6544985/10^8, 213504189/10^8⟩
theorem cell6630_ok : cell6630.linearCheck = true ∨ cell6630.check = true :=
  Or.inr (by decide +kernel)

def cell6631 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 18, 38], ![30, 90, 222, 222, 462], 6544985/10^8, 201685583/10^8⟩
theorem cell6631_ok : cell6631.linearCheck = true ∨ cell6631.check = true :=
  Or.inl (by decide +kernel)

def cell6632 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 18, 39], ![30, 90, 222, 222, 474], 6544985/10^8, 213461112/10^8⟩
theorem cell6632_ok : cell6632.linearCheck = true ∨ cell6632.check = true :=
  Or.inr (by decide +kernel)

def cell6633 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 19, 38], ![30, 90, 222, 234, 462], 6544985/10^8, 188629437/10^8⟩
theorem cell6633_ok : cell6633.linearCheck = true ∨ cell6633.check = true :=
  Or.inl (by decide +kernel)

def cell6634 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 19, 39], ![30, 90, 222, 234, 474], 6544985/10^8, 200432725/10^8⟩
theorem cell6634_ok : cell6634.linearCheck = true ∨ cell6634.check = true :=
  Or.inl (by decide +kernel)

def cell6635 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 19, 40], ![30, 90, 222, 234, 486], 6544985/10^8, 212962645/10^8⟩
theorem cell6635_ok : cell6635.linearCheck = true ∨ cell6635.check = true :=
  Or.inr (by decide +kernel)

def cell6636 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 20, 40], ![30, 90, 222, 246, 486], 6544985/10^8, 200285538/10^8⟩
theorem cell6636_ok : cell6636.linearCheck = true ∨ cell6636.check = true :=
  Or.inl (by decide +kernel)

def cell6637 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 20, 41], ![30, 90, 222, 246, 498], 6544985/10^8, 213253184/10^8⟩
theorem cell6637_ok : cell6637.linearCheck = true ∨ cell6637.check = true :=
  Or.inr (by decide +kernel)

def cell6638 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 21, 40], ![30, 90, 222, 258, 486], 6544985/10^8, 188241536/10^8⟩
theorem cell6638_ok : cell6638.linearCheck = true ∨ cell6638.check = true :=
  Or.inl (by decide +kernel)

def cell6639 : QuadraticCell :=
  ⟨48, ![2, 7, 18, 21, 41], ![30, 90, 222, 258, 498], 6544985/10^8, 201248954/10^8⟩
theorem cell6639_ok : cell6639.linearCheck = true ∨ cell6639.check = true :=
  Or.inl (by decide +kernel)

def cell6640 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 19, 38], ![30, 90, 234, 234, 462], 6544985/10^8, 175576934/10^8⟩
theorem cell6640_ok : cell6640.linearCheck = true ∨ cell6640.check = true :=
  Or.inl (by decide +kernel)

def cell6641 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 19, 39], ![30, 90, 234, 234, 474], 6544985/10^8, 187411617/10^8⟩
theorem cell6641_ok : cell6641.linearCheck = true ∨ cell6641.check = true :=
  Or.inl (by decide +kernel)

def cell6642 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 19, 40], ![30, 90, 234, 234, 486], 6544985/10^8, 199966918/10^8⟩
theorem cell6642_ok : cell6642.linearCheck = true ∨ cell6642.check = true :=
  Or.inl (by decide +kernel)

def cell6643 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 19, 41], ![30, 90, 234, 234, 498], 6544985/10^8, 212920181/10^8⟩
theorem cell6643_ok : cell6643.linearCheck = true ∨ cell6643.check = true :=
  Or.inr (by decide +kernel)

def cell6644 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 20, 40], ![30, 90, 234, 246, 486], 6544985/10^8, 187315922/10^8⟩
theorem cell6644_ok : cell6644.linearCheck = true ∨ cell6644.check = true :=
  Or.inl (by decide +kernel)

def cell6645 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 20, 41], ![30, 90, 234, 246, 498], 6544985/10^8, 200298111/10^8⟩
theorem cell6645_ok : cell6645.linearCheck = true ∨ cell6645.check = true :=
  Or.inl (by decide +kernel)

def cell6646 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 21, 40], ![30, 90, 234, 258, 486], 6544985/10^8, 175323641/10^8⟩
theorem cell6646_ok : cell6646.linearCheck = true ∨ cell6646.check = true :=
  Or.inl (by decide +kernel)

def cell6647 : QuadraticCell :=
  ⟨48, ![2, 7, 19, 21, 41], ![30, 90, 234, 258, 498], 6544985/10^8, 188345691/10^8⟩
theorem cell6647_ok : cell6647.linearCheck = true ∨ cell6647.check = true :=
  Or.inl (by decide +kernel)

def cell6648 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 23, 25], ![30, 102, 102, 282, 306], 6544985/10^8, 216092045/10^8⟩
theorem cell6648_ok : cell6648.linearCheck = true ∨ cell6648.check = true :=
  Or.inr (by decide +kernel)

def cell6649 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 24, 24], ![30, 102, 102, 294, 294], 6544985/10^8, 215320765/10^8⟩
theorem cell6649_ok : cell6649.linearCheck = true ∨ cell6649.check = true :=
  Or.inr (by decide +kernel)

def cell6650 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 24, 25], ![30, 102, 102, 294, 306], 6544985/10^8, 204138590/10^8⟩
theorem cell6650_ok : cell6650.linearCheck = true ∨ cell6650.check = true :=
  Or.inl (by decide +kernel)

def cell6651 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 25, 25], ![30, 102, 102, 306, 306], 6544985/10^8, 193194984/10^8⟩
theorem cell6651_ok : cell6651.linearCheck = true ∨ cell6651.check = true :=
  Or.inl (by decide +kernel)

def cell6652 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 32, 32], ![30, 102, 102, 390, 390], 6544985/10^8, 197328667/10^8⟩
theorem cell6652_ok : cell6652.linearCheck = true ∨ cell6652.check = true :=
  Or.inl (by decide +kernel)

def cell6653 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 32, 33], ![30, 102, 102, 390, 402], 6544985/10^8, 208551185/10^8⟩
theorem cell6653_ok : cell6653.linearCheck = true ∨ cell6653.check = true :=
  Or.inl (by decide +kernel)

def cell6654 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 34, 37], ![30, 102, 102, 414, 450], 6544985/10^8, 283567138/10^8⟩
theorem cell6654_ok : cell6654.linearCheck = true ∨ cell6654.check = true :=
  Or.inl (by decide +kernel)

def cell6655 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 35, 36], ![30, 102, 102, 426, 438], 6544985/10^8, 283402668/10^8⟩
theorem cell6655_ok : cell6655.linearCheck = true ∨ cell6655.check = true :=
  Or.inl (by decide +kernel)

def cell6656 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 35, 37], ![30, 102, 102, 426, 450], 6544985/10^8, 296434098/10^8⟩
theorem cell6656_ok : cell6656.linearCheck = true ∨ cell6656.check = true :=
  Or.inl (by decide +kernel)

def cell6657 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 36, 36], ![30, 102, 102, 438, 438], 6544985/10^8, 296472179/10^8⟩
theorem cell6657_ok : cell6657.linearCheck = true ∨ cell6657.check = true :=
  Or.inl (by decide +kernel)

def cell6658 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 36, 37], ![30, 102, 102, 438, 450], 6544985/10^8, 309501427/10^8⟩
theorem cell6658_ok : cell6658.linearCheck = true ∨ cell6658.check = true :=
  Or.inl (by decide +kernel)

def cell6659 : QuadraticCell :=
  ⟨48, ![2, 8, 8, 37, 37], ![30, 102, 102, 450, 450], 6544985/10^8, 322534835/10^8⟩
theorem cell6659_ok : cell6659.linearCheck = true ∨ cell6659.check = true :=
  Or.inl (by decide +kernel)

def cell6660 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 23, 25], ![30, 102, 114, 282, 306], 6544985/10^8, 216317577/10^8⟩
theorem cell6660_ok : cell6660.linearCheck = true ∨ cell6660.check = true :=
  Or.inr (by decide +kernel)

def cell6661 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 24, 24], ![30, 102, 114, 294, 294], 6544985/10^8, 215640210/10^8⟩
theorem cell6661_ok : cell6661.linearCheck = true ∨ cell6661.check = true :=
  Or.inr (by decide +kernel)

def cell6662 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 24, 25], ![30, 102, 114, 294, 306], 6544985/10^8, 204056683/10^8⟩
theorem cell6662_ok : cell6662.linearCheck = true ∨ cell6662.check = true :=
  Or.inl (by decide +kernel)

def cell6663 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 25, 25], ![30, 102, 114, 306, 306], 6544985/10^8, 192664903/10^8⟩
theorem cell6663_ok : cell6663.linearCheck = true ∨ cell6663.check = true :=
  Or.inl (by decide +kernel)

def cell6664 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 32, 32], ![30, 102, 114, 390, 390], 6544985/10^8, 186348636/10^8⟩
theorem cell6664_ok : cell6664.linearCheck = true ∨ cell6664.check = true :=
  Or.inl (by decide +kernel)

def cell6665 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 32, 33], ![30, 102, 114, 390, 402], 6544985/10^8, 197328667/10^8⟩
theorem cell6665_ok : cell6665.linearCheck = true ∨ cell6665.check = true :=
  Or.inl (by decide +kernel)

def cell6666 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 33, 33], ![30, 102, 114, 402, 402], 6544985/10^8, 208551185/10^8⟩
theorem cell6666_ok : cell6666.linearCheck = true ∨ cell6666.check = true :=
  Or.inl (by decide +kernel)

def cell6667 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 35, 37], ![30, 102, 114, 426, 450], 6544985/10^8, 284646822/10^8⟩
theorem cell6667_ok : cell6667.linearCheck = true ∨ cell6667.check = true :=
  Or.inl (by decide +kernel)

def cell6668 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 36, 36], ![30, 102, 114, 438, 438], 6544985/10^8, 284651706/10^8⟩
theorem cell6668_ok : cell6668.linearCheck = true ∨ cell6668.check = true :=
  Or.inl (by decide +kernel)

def cell6669 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 36, 37], ![30, 102, 114, 438, 450], 6544985/10^8, 297700547/10^8⟩
theorem cell6669_ok : cell6669.linearCheck = true ∨ cell6669.check = true :=
  Or.inl (by decide +kernel)

def cell6670 : QuadraticCell :=
  ⟨48, ![2, 8, 9, 37, 37], ![30, 102, 114, 450, 450], 6544985/10^8, 310752060/10^8⟩
theorem cell6670_ok : cell6670.linearCheck = true ∨ cell6670.check = true :=
  Or.inl (by decide +kernel)

def cell6671 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 17, 29], ![30, 102, 198, 210, 354], 6544985/10^8, 218353398/10^8⟩
theorem cell6671_ok : cell6671.linearCheck = true ∨ cell6671.check = true :=
  Or.inr (by decide +kernel)

def cell6672 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 17, 36], ![30, 102, 198, 210, 438], 6544985/10^8, 218870525/10^8⟩
theorem cell6672_ok : cell6672.linearCheck = true ∨ cell6672.check = true :=
  Or.inr (by decide +kernel)

def cell6673 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 18, 36], ![30, 102, 198, 222, 438], 6544985/10^8, 206022713/10^8⟩
theorem cell6673_ok : cell6673.linearCheck = true ∨ cell6673.check = true :=
  Or.inl (by decide +kernel)

def cell6674 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 18, 37], ![30, 102, 198, 222, 450], 6544985/10^8, 214886916/10^8⟩
theorem cell6674_ok : cell6674.linearCheck = true ∨ cell6674.check = true :=
  Or.inr (by decide +kernel)

def cell6675 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 19, 36], ![30, 102, 198, 234, 438], 6544985/10^8, 192970613/10^8⟩
theorem cell6675_ok : cell6675.linearCheck = true ∨ cell6675.check = true :=
  Or.inl (by decide +kernel)

def cell6676 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 19, 37], ![30, 102, 198, 234, 450], 6544985/10^8, 201808597/10^8⟩
theorem cell6676_ok : cell6676.linearCheck = true ∨ cell6676.check = true :=
  Or.inl (by decide +kernel)

def cell6677 : QuadraticCell :=
  ⟨48, ![2, 8, 16, 19, 38], ![30, 102, 198, 234, 462], 6544985/10^8, 212186924/10^8⟩
theorem cell6677_ok : cell6677.linearCheck = true ∨ cell6677.check = true :=
  Or.inl (by decide +kernel)

def cell6678 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 17, 28], ![30, 102, 210, 210, 342], 6544985/10^8, 217957131/10^8⟩
theorem cell6678_ok : cell6678.linearCheck = true ∨ cell6678.check = true :=
  Or.inr (by decide +kernel)

def cell6679 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 17, 29], ![30, 102, 210, 210, 354], 6544985/10^8, 208712008/10^8⟩
theorem cell6679_ok : cell6679.linearCheck = true ∨ cell6679.check = true :=
  Or.inl (by decide +kernel)

def cell6680 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 17, 36], ![30, 102, 210, 210, 438], 6544985/10^8, 206469658/10^8⟩
theorem cell6680_ok : cell6680.linearCheck = true ∨ cell6680.check = true :=
  Or.inl (by decide +kernel)

def cell6681 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 17, 37], ![30, 102, 210, 210, 450], 6544985/10^8, 215257704/10^8⟩
theorem cell6681_ok : cell6681.linearCheck = true ∨ cell6681.check = true :=
  Or.inr (by decide +kernel)

def cell6682 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 18, 36], ![30, 102, 210, 222, 438], 6544985/10^8, 193675113/10^8⟩
theorem cell6682_ok : cell6682.linearCheck = true ∨ cell6682.check = true :=
  Or.inl (by decide +kernel)

def cell6683 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 18, 37], ![30, 102, 210, 222, 450], 6544985/10^8, 202348014/10^8⟩
theorem cell6683_ok : cell6683.linearCheck = true ∨ cell6683.check = true :=
  Or.inl (by decide +kernel)

def cell6684 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 18, 38], ![30, 102, 210, 222, 462], 6544985/10^8, 212594998/10^8⟩
theorem cell6684_ok : cell6684.linearCheck = true ∨ cell6684.check = true :=
  Or.inr (by decide +kernel)

def cell6685 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 19, 36], ![30, 102, 210, 234, 438], 6544985/10^8, 180645769/10^8⟩
theorem cell6685_ok : cell6685.linearCheck = true ∨ cell6685.check = true :=
  Or.inl (by decide +kernel)

def cell6686 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 19, 37], ![30, 102, 210, 234, 450], 6544985/10^8, 189276484/10^8⟩
theorem cell6686_ok : cell6686.linearCheck = true ∨ cell6686.check = true :=
  Or.inl (by decide +kernel)

def cell6687 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 19, 38], ![30, 102, 210, 234, 462], 6544985/10^8, 199514440/10^8⟩
theorem cell6687_ok : cell6687.linearCheck = true ∨ cell6687.check = true :=
  Or.inl (by decide +kernel)

def cell6688 : QuadraticCell :=
  ⟨48, ![2, 8, 17, 19, 39], ![30, 102, 210, 234, 474], 6544985/10^8, 210964594/10^8⟩
theorem cell6688_ok : cell6688.linearCheck = true ∨ cell6688.check = true :=
  Or.inl (by decide +kernel)

def cell6689 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 18, 38], ![30, 102, 222, 222, 462], 6544985/10^8, 199627953/10^8⟩
theorem cell6689_ok : cell6689.linearCheck = true ∨ cell6689.check = true :=
  Or.inl (by decide +kernel)

def cell6690 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 18, 39], ![30, 102, 222, 222, 474], 6544985/10^8, 211025046/10^8⟩
theorem cell6690_ok : cell6690.linearCheck = true ∨ cell6690.check = true :=
  Or.inl (by decide +kernel)

def cell6691 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 19, 38], ![30, 102, 222, 234, 462], 6544985/10^8, 186547517/10^8⟩
theorem cell6691_ok : cell6691.linearCheck = true ∨ cell6691.check = true :=
  Or.inl (by decide +kernel)

def cell6692 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 19, 39], ![30, 102, 222, 234, 474], 6544985/10^8, 197949154/10^8⟩
theorem cell6692_ok : cell6692.linearCheck = true ∨ cell6692.check = true :=
  Or.inl (by decide +kernel)

def cell6693 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 19, 40], ![30, 102, 222, 234, 486], 6544985/10^8, 210220303/10^8⟩
theorem cell6693_ok : cell6693.linearCheck = true ∨ cell6693.check = true :=
  Or.inl (by decide +kernel)

def cell6694 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 20, 40], ![30, 102, 222, 246, 486], 6544985/10^8, 197367131/10^8⟩
theorem cell6694_ok : cell6694.linearCheck = true ∨ cell6694.check = true :=
  Or.inl (by decide +kernel)

def cell6695 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 20, 41], ![30, 102, 222, 246, 498], 6544985/10^8, 210203358/10^8⟩
theorem cell6695_ok : cell6695.linearCheck = true ∨ cell6695.check = true :=
  Or.inl (by decide +kernel)

def cell6696 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 21, 40], ![30, 102, 222, 258, 486], 6544985/10^8, 185012694/10^8⟩
theorem cell6696_ok : cell6696.linearCheck = true ∨ cell6696.check = true :=
  Or.inl (by decide +kernel)

def cell6697 : QuadraticCell :=
  ⟨48, ![2, 8, 18, 21, 41], ![30, 102, 222, 258, 498], 6544985/10^8, 197901505/10^8⟩
theorem cell6697_ok : cell6697.linearCheck = true ∨ cell6697.check = true :=
  Or.inl (by decide +kernel)

def cell6698 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 19, 38], ![30, 102, 234, 234, 462], 6544985/10^8, 173467110/10^8⟩
theorem cell6698_ok : cell6698.linearCheck = true ∨ cell6698.check = true :=
  Or.inl (by decide +kernel)

def cell6699 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 19, 39], ![30, 102, 234, 234, 474], 6544985/10^8, 184873933/10^8⟩
theorem cell6699_ok : cell6699.linearCheck = true ∨ cell6699.check = true :=
  Or.inl (by decide +kernel)

def cell6700 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 19, 40], ![30, 102, 234, 234, 486], 6544985/10^8, 197157101/10^8⟩
theorem cell6700_ok : cell6700.linearCheck = true ∨ cell6700.check = true :=
  Or.inl (by decide +kernel)

def cell6701 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 19, 41], ![30, 102, 234, 234, 498], 6544985/10^8, 209971907/10^8⟩
theorem cell6701_ok : cell6701.linearCheck = true ∨ cell6701.check = true :=
  Or.inl (by decide +kernel)

def cell6702 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 20, 40], ![30, 102, 234, 246, 486], 6544985/10^8, 184313344/10^8⟩
theorem cell6702_ok : cell6702.linearCheck = true ∨ cell6702.check = true :=
  Or.inl (by decide +kernel)

def cell6703 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 20, 41], ![30, 102, 234, 246, 498], 6544985/10^8, 197161181/10^8⟩
theorem cell6703_ok : cell6703.linearCheck = true ∨ cell6703.check = true :=
  Or.inl (by decide +kernel)

def cell6704 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 21, 40], ![30, 102, 234, 258, 486], 6544985/10^8, 171982170/10^8⟩
theorem cell6704_ok : cell6704.linearCheck = true ∨ cell6704.check = true :=
  Or.inl (by decide +kernel)

def cell6705 : QuadraticCell :=
  ⟨48, ![2, 8, 19, 21, 41], ![30, 102, 234, 258, 498], 6544985/10^8, 184885452/10^8⟩
theorem cell6705_ok : cell6705.linearCheck = true ∨ cell6705.check = true :=
  Or.inl (by decide +kernel)

def cell6706 : QuadraticCell :=
  ⟨48, ![2, 8, 32, 34, 42], ![30, 102, 390, 414, 510], 6544985/10^8, 282972778/10^8⟩
theorem cell6706_ok : cell6706.linearCheck = true ∨ cell6706.check = true :=
  Or.inl (by decide +kernel)

def cell6707 : QuadraticCell :=
  ⟨48, ![2, 8, 32, 34, 43], ![30, 102, 390, 414, 522], 6544985/10^8, 285473441/10^8⟩
theorem cell6707_ok : cell6707.linearCheck = true ∨ cell6707.check = true :=
  Or.inl (by decide +kernel)

def cell6708 : QuadraticCell :=
  ⟨48, ![2, 8, 32, 35, 42], ![30, 102, 390, 426, 510], 6544985/10^8, 295277660/10^8⟩
theorem cell6708_ok : cell6708.linearCheck = true ∨ cell6708.check = true :=
  Or.inl (by decide +kernel)

def cell6709 : QuadraticCell :=
  ⟨48, ![2, 8, 32, 35, 43], ![30, 102, 390, 426, 522], 6544985/10^8, 297962233/10^8⟩
theorem cell6709_ok : cell6709.linearCheck = true ∨ cell6709.check = true :=
  Or.inl (by decide +kernel)

def cell6710 : QuadraticCell :=
  ⟨48, ![2, 8, 33, 33, 42], ![30, 102, 402, 402, 510], 6544985/10^8, 283246243/10^8⟩
theorem cell6710_ok : cell6710.linearCheck = true ∨ cell6710.check = true :=
  Or.inl (by decide +kernel)

def cell6711 : QuadraticCell :=
  ⟨48, ![2, 8, 33, 33, 43], ![30, 102, 402, 402, 522], 6544985/10^8, 285670335/10^8⟩
theorem cell6711_ok : cell6711.linearCheck = true ∨ cell6711.check = true :=
  Or.inl (by decide +kernel)

def cell6712 : QuadraticCell :=
  ⟨48, ![2, 8, 33, 34, 42], ![30, 102, 402, 414, 510], 6544985/10^8, 296000431/10^8⟩
theorem cell6712_ok : cell6712.linearCheck = true ∨ cell6712.check = true :=
  Or.inl (by decide +kernel)

def cell6713 : QuadraticCell :=
  ⟨48, ![2, 8, 33, 34, 43], ![30, 102, 402, 414, 522], 6544985/10^8, 298540311/10^8⟩
theorem cell6713_ok : cell6713.linearCheck = true ∨ cell6713.check = true :=
  Or.inl (by decide +kernel)

def cell6714 : QuadraticCell :=
  ⟨48, ![2, 8, 33, 35, 42], ![30, 102, 402, 426, 510], 6544985/10^8, 308321430/10^8⟩
theorem cell6714_ok : cell6714.linearCheck = true ∨ cell6714.check = true :=
  Or.inl (by decide +kernel)

def cell6715 : QuadraticCell :=
  ⟨48, ![2, 8, 33, 35, 43], ![30, 102, 402, 426, 522], 6544985/10^8, 311035800/10^8⟩
theorem cell6715_ok : cell6715.linearCheck = true ∨ cell6715.check = true :=
  Or.inl (by decide +kernel)

def cell6716 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 23, 25], ![30, 114, 114, 282, 306], 6544985/10^8, 217331594/10^8⟩
theorem cell6716_ok : cell6716.linearCheck = true ∨ cell6716.check = true :=
  Or.inr (by decide +kernel)

def cell6717 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 24, 24], ![30, 114, 114, 294, 294], 6544985/10^8, 216750027/10^8⟩
theorem cell6717_ok : cell6717.linearCheck = true ∨ cell6717.check = true :=
  Or.inr (by decide +kernel)

def cell6718 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 24, 25], ![30, 114, 114, 294, 306], 6544985/10^8, 204811868/10^8⟩
theorem cell6718_ok : cell6718.linearCheck = true ∨ cell6718.check = true :=
  Or.inl (by decide +kernel)

def cell6719 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 25, 25], ![30, 114, 114, 306, 306], 6544985/10^8, 193021847/10^8⟩
theorem cell6719_ok : cell6719.linearCheck = true ∨ cell6719.check = true :=
  Or.inl (by decide +kernel)

def cell6720 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 32, 32], ![30, 114, 114, 390, 390], 6544985/10^8, 175656572/10^8⟩
theorem cell6720_ok : cell6720.linearCheck = true ∨ cell6720.check = true :=
  Or.inl (by decide +kernel)

def cell6721 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 32, 33], ![30, 114, 114, 390, 402], 6544985/10^8, 186348636/10^8⟩
theorem cell6721_ok : cell6721.linearCheck = true ∨ cell6721.check = true :=
  Or.inl (by decide +kernel)

def cell6722 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 33, 33], ![30, 114, 114, 402, 402], 6544985/10^8, 197328667/10^8⟩
theorem cell6722_ok : cell6722.linearCheck = true ∨ cell6722.check = true :=
  Or.inl (by decide +kernel)

def cell6723 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 36, 37], ![30, 114, 114, 438, 450], 6544985/10^8, 286011019/10^8⟩
theorem cell6723_ok : cell6723.linearCheck = true ∨ cell6723.check = true :=
  Or.inl (by decide +kernel)

def cell6724 : QuadraticCell :=
  ⟨48, ![2, 9, 9, 37, 37], ![30, 114, 114, 450, 450], 6544985/10^8, 299077201/10^8⟩
theorem cell6724_ok : cell6724.linearCheck = true ∨ cell6724.check = true :=
  Or.inl (by decide +kernel)

def cell6725 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 17, 29], ![30, 114, 198, 210, 354], 6544985/10^8, 221298345/10^8⟩
theorem cell6725_ok : cell6725.linearCheck = true ∨ cell6725.check = true :=
  Or.inr (by decide +kernel)

def cell6726 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 17, 36], ![30, 114, 198, 210, 438], 6544985/10^8, 216529196/10^8⟩
theorem cell6726_ok : cell6726.linearCheck = true ∨ cell6726.check = true :=
  Or.inr (by decide +kernel)

def cell6727 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 18, 36], ![30, 114, 198, 222, 438], 6544985/10^8, 203855097/10^8⟩
theorem cell6727_ok : cell6727.linearCheck = true ∨ cell6727.check = true :=
  Or.inl (by decide +kernel)

def cell6728 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 18, 37], ![30, 114, 198, 222, 450], 6544985/10^8, 212112164/10^8⟩
theorem cell6728_ok : cell6728.linearCheck = true ∨ cell6728.check = true :=
  Or.inl (by decide +kernel)

def cell6729 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 19, 36], ![30, 114, 198, 234, 438], 6544985/10^8, 190886797/10^8⟩
theorem cell6729_ok : cell6729.linearCheck = true ∨ cell6729.check = true :=
  Or.inl (by decide +kernel)

def cell6730 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 19, 37], ![30, 114, 198, 234, 450], 6544985/10^8, 199074014/10^8⟩
theorem cell6730_ok : cell6730.linearCheck = true ∨ cell6730.check = true :=
  Or.inl (by decide +kernel)

def cell6731 : QuadraticCell :=
  ⟨48, ![2, 9, 16, 19, 38], ![30, 114, 198, 234, 462], 6544985/10^8, 208939115/10^8⟩
theorem cell6731_ok : cell6731.linearCheck = true ∨ cell6731.check = true :=
  Or.inl (by decide +kernel)

def cell6732 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 17, 29], ![30, 114, 210, 210, 354], 6544985/10^8, 212194618/10^8⟩
theorem cell6732_ok : cell6732.linearCheck = true ∨ cell6732.check = true :=
  Or.inl (by decide +kernel)

def cell6733 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 17, 36], ![30, 114, 210, 210, 438], 6544985/10^8, 204405011/10^8⟩
theorem cell6733_ok : cell6733.linearCheck = true ∨ cell6733.check = true :=
  Or.inl (by decide +kernel)

def cell6734 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 17, 37], ![30, 114, 210, 210, 450], 6544985/10^8, 212582241/10^8⟩
theorem cell6734_ok : cell6734.linearCheck = true ∨ cell6734.check = true :=
  Or.inr (by decide +kernel)

def cell6735 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 18, 36], ![30, 114, 210, 222, 438], 6544985/10^8, 191814219/10^8⟩
theorem cell6735_ok : cell6735.linearCheck = true ∨ cell6735.check = true :=
  Or.inl (by decide +kernel)

def cell6736 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 18, 37], ![30, 114, 210, 222, 450], 6544985/10^8, 199827439/10^8⟩
theorem cell6736_ok : cell6736.linearCheck = true ∨ cell6736.check = true :=
  Or.inl (by decide +kernel)

def cell6737 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 18, 38], ![30, 114, 210, 222, 462], 6544985/10^8, 209550542/10^8⟩
theorem cell6737_ok : cell6737.linearCheck = true ∨ cell6737.check = true :=
  Or.inl (by decide +kernel)

def cell6738 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 19, 36], ![30, 114, 210, 234, 438], 6544985/10^8, 178896921/10^8⟩
theorem cell6738_ok : cell6738.linearCheck = true ∨ cell6738.check = true :=
  Or.inl (by decide +kernel)

def cell6739 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 19, 37], ![30, 114, 210, 234, 450], 6544985/10^8, 186816603/10^8⟩
theorem cell6739_ok : cell6739.linearCheck = true ∨ cell6739.check = true :=
  Or.inl (by decide +kernel)

def cell6740 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 19, 38], ![30, 114, 210, 234, 462], 6544985/10^8, 196492691/10^8⟩
theorem cell6740_ok : cell6740.linearCheck = true ∨ cell6740.check = true :=
  Or.inl (by decide +kernel)

def cell6741 : QuadraticCell :=
  ⟨48, ![2, 9, 17, 19, 39], ![30, 114, 210, 234, 474], 6544985/10^8, 207526986/10^8⟩
theorem cell6741_ok : cell6741.linearCheck = true ∨ cell6741.check = true :=
  Or.inl (by decide +kernel)

def cell6742 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 18, 38], ![30, 114, 222, 222, 462], 6544985/10^8, 196715715/10^8⟩
theorem cell6742_ok : cell6742.linearCheck = true ∨ cell6742.check = true :=
  Or.inl (by decide +kernel)

def cell6743 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 18, 39], ![30, 114, 222, 222, 474], 6544985/10^8, 207690508/10^8⟩
theorem cell6743_ok : cell6743.linearCheck = true ∨ cell6743.check = true :=
  Or.inl (by decide +kernel)

def cell6744 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 19, 38], ![30, 114, 222, 234, 462], 6544985/10^8, 183668992/10^8⟩
theorem cell6744_ok : cell6744.linearCheck = true ∨ cell6744.check = true :=
  Or.inl (by decide +kernel)

def cell6745 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 19, 39], ![30, 114, 222, 234, 474], 6544985/10^8, 194618124/10^8⟩
theorem cell6745_ok : cell6745.linearCheck = true ∨ cell6745.check = true :=
  Or.inl (by decide +kernel)

def cell6746 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 19, 40], ![30, 114, 222, 234, 486], 6544985/10^8, 206583157/10^8⟩
theorem cell6746_ok : cell6746.linearCheck = true ∨ cell6746.check = true :=
  Or.inl (by decide +kernel)

def cell6747 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 20, 40], ![30, 114, 222, 246, 486], 6544985/10^8, 193603915/10^8⟩
theorem cell6747_ok : cell6747.linearCheck = true ∨ cell6747.check = true :=
  Or.inl (by decide +kernel)

def cell6748 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 20, 41], ![30, 114, 222, 246, 498], 6544985/10^8, 206259644/10^8⟩
theorem cell6748_ok : cell6748.linearCheck = true ∨ cell6748.check = true :=
  Or.inl (by decide +kernel)

def cell6749 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 21, 40], ![30, 114, 222, 258, 486], 6544985/10^8, 180992786/10^8⟩
theorem cell6749_ok : cell6749.linearCheck = true ∨ cell6749.check = true :=
  Or.inl (by decide +kernel)

def cell6750 : QuadraticCell :=
  ⟨48, ![2, 9, 18, 21, 41], ![30, 114, 222, 258, 498], 6544985/10^8, 193707498/10^8⟩
theorem cell6750_ok : cell6750.linearCheck = true ∨ cell6750.check = true :=
  Or.inl (by decide +kernel)

def cell6751 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 19, 38], ![30, 114, 234, 234, 462], 6544985/10^8, 170627459/10^8⟩
theorem cell6751_ok : cell6751.linearCheck = true ∨ cell6751.check = true :=
  Or.inl (by decide +kernel)

def cell6752 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 19, 39], ![30, 114, 234, 234, 474], 6544985/10^8, 181546928/10^8⟩
theorem cell6752_ok : cell6752.linearCheck = true ∨ cell6752.check = true :=
  Or.inl (by decide +kernel)

def cell6753 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 19, 40], ![30, 114, 234, 234, 486], 6544985/10^8, 193503273/10^8⟩
theorem cell6753_ok : cell6753.linearCheck = true ∨ cell6753.check = true :=
  Or.inl (by decide +kernel)

def cell6754 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 19, 41], ![30, 114, 234, 234, 498], 6544985/10^8, 206130282/10^8⟩
theorem cell6754_ok : cell6754.linearCheck = true ∨ cell6754.check = true :=
  Or.inl (by decide +kernel)

def cell6755 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 20, 40], ![30, 114, 234, 246, 486], 6544985/10^8, 180523322/10^8⟩
theorem cell6755_ok : cell6755.linearCheck = true ∨ cell6755.check = true :=
  Or.inl (by decide +kernel)

def cell6756 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 20, 41], ![30, 114, 234, 246, 498], 6544985/10^8, 193180458/10^8⟩
theorem cell6756_ok : cell6756.linearCheck = true ∨ cell6756.check = true :=
  Or.inl (by decide +kernel)

def cell6757 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 21, 40], ![30, 114, 234, 258, 486], 6544985/10^8, 167914049/10^8⟩
theorem cell6757_ok : cell6757.linearCheck = true ∨ cell6757.check = true :=
  Or.inl (by decide +kernel)

def cell6758 : QuadraticCell :=
  ⟨48, ![2, 9, 19, 21, 41], ![30, 114, 234, 258, 498], 6544985/10^8, 180634406/10^8⟩
theorem cell6758_ok : cell6758.linearCheck = true ∨ cell6758.check = true :=
  Or.inl (by decide +kernel)

def cell6759 : QuadraticCell :=
  ⟨48, ![2, 9, 32, 35, 42], ![30, 114, 390, 426, 510], 6544985/10^8, 282237301/10^8⟩
theorem cell6759_ok : cell6759.linearCheck = true ∨ cell6759.check = true :=
  Or.inl (by decide +kernel)

def cell6760 : QuadraticCell :=
  ⟨48, ![2, 9, 32, 35, 43], ![30, 114, 390, 426, 522], 6544985/10^8, 284889313/10^8⟩
theorem cell6760_ok : cell6760.linearCheck = true ∨ cell6760.check = true :=
  Or.inl (by decide +kernel)

def cell6761 : QuadraticCell :=
  ⟨48, ![2, 9, 33, 34, 42], ![30, 114, 402, 414, 510], 6544985/10^8, 282972778/10^8⟩
theorem cell6761_ok : cell6761.linearCheck = true ∨ cell6761.check = true :=
  Or.inl (by decide +kernel)

def cell6762 : QuadraticCell :=
  ⟨48, ![2, 9, 33, 34, 43], ![30, 114, 402, 414, 522], 6544985/10^8, 285473441/10^8⟩
theorem cell6762_ok : cell6762.linearCheck = true ∨ cell6762.check = true :=
  Or.inl (by decide +kernel)

def cell6763 : QuadraticCell :=
  ⟨48, ![2, 9, 33, 35, 42], ![30, 114, 402, 426, 510], 6544985/10^8, 295277660/10^8⟩
theorem cell6763_ok : cell6763.linearCheck = true ∨ cell6763.check = true :=
  Or.inl (by decide +kernel)

def cell6764 : QuadraticCell :=
  ⟨48, ![2, 9, 33, 35, 43], ![30, 114, 402, 426, 522], 6544985/10^8, 297962233/10^8⟩
theorem cell6764_ok : cell6764.linearCheck = true ∨ cell6764.check = true :=
  Or.inl (by decide +kernel)

def cell6765 : QuadraticCell :=
  ⟨48, ![2, 10, 14, 16, 26], ![30, 126, 174, 198, 318], 6544985/10^8, 277745878/10^8⟩
theorem cell6765_ok : cell6765.linearCheck = true ∨ cell6765.check = true :=
  Or.inl (by decide +kernel)

def cell6766 : QuadraticCell :=
  ⟨48, ![2, 10, 15, 16, 26], ![30, 126, 186, 198, 318], 6544985/10^8, 271629762/10^8⟩
theorem cell6766_ok : cell6766.linearCheck = true ∨ cell6766.check = true :=
  Or.inr (by decide +kernel)

def cell6767 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 16, 24], ![30, 126, 198, 198, 294], 6544985/10^8, 289994885/10^8⟩
theorem cell6767_ok : cell6767.linearCheck = true ∨ cell6767.check = true :=
  Or.inl (by decide +kernel)

def cell6768 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 16, 25], ![30, 126, 198, 198, 306], 6544985/10^8, 277052658/10^8⟩
theorem cell6768_ok : cell6768.linearCheck = true ∨ cell6768.check = true :=
  Or.inr (by decide +kernel)

def cell6769 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 16, 31], ![30, 126, 198, 198, 378], 6544985/10^8, 218599428/10^8⟩
theorem cell6769_ok : cell6769.linearCheck = true ∨ cell6769.check = true :=
  Or.inr (by decide +kernel)

def cell6770 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 17, 24], ![30, 126, 198, 210, 294], 6544985/10^8, 282101849/10^8⟩
theorem cell6770_ok : cell6770.linearCheck = true ∨ cell6770.check = true :=
  Or.inl (by decide +kernel)

def cell6771 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 17, 30], ![30, 126, 198, 210, 366], 6544985/10^8, 215042933/10^8⟩
theorem cell6771_ok : cell6771.linearCheck = true ∨ cell6771.check = true :=
  Or.inr (by decide +kernel)

def cell6772 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 17, 31], ![30, 126, 198, 210, 378], 6544985/10^8, 208739524/10^8⟩
theorem cell6772_ok : cell6772.linearCheck = true ∨ cell6772.check = true :=
  Or.inl (by decide +kernel)

def cell6773 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 18, 24], ![30, 126, 198, 222, 294], 6544985/10^8, 273251788/10^8⟩
theorem cell6773_ok : cell6773.linearCheck = true ∨ cell6773.check = true :=
  Or.inr (by decide +kernel)

def cell6774 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 18, 29], ![30, 126, 198, 222, 354], 6544985/10^8, 213529919/10^8⟩
theorem cell6774_ok : cell6774.linearCheck = true ∨ cell6774.check = true :=
  Or.inr (by decide +kernel)

def cell6775 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 18, 30], ![30, 126, 198, 222, 366], 6544985/10^8, 204871097/10^8⟩
theorem cell6775_ok : cell6775.linearCheck = true ∨ cell6775.check = true :=
  Or.inl (by decide +kernel)

def cell6776 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 18, 31], ![30, 126, 198, 222, 378], 6544985/10^8, 198131839/10^8⟩
theorem cell6776_ok : cell6776.linearCheck = true ∨ cell6776.check = true :=
  Or.inl (by decide +kernel)

def cell6777 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 19, 28], ![30, 126, 198, 234, 342], 6544985/10^8, 213506492/10^8⟩
theorem cell6777_ok : cell6777.linearCheck = true ∨ cell6777.check = true :=
  Or.inr (by decide +kernel)

def cell6778 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 19, 29], ![30, 126, 198, 234, 354], 6544985/10^8, 202992120/10^8⟩
theorem cell6778_ok : cell6778.linearCheck = true ∨ cell6778.check = true :=
  Or.inl (by decide +kernel)

def cell6779 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 19, 30], ![30, 126, 198, 234, 366], 6544985/10^8, 193978370/10^8⟩
theorem cell6779_ok : cell6779.linearCheck = true ∨ cell6779.check = true :=
  Or.inl (by decide +kernel)

def cell6780 : QuadraticCell :=
  ⟨48, ![2, 10, 16, 19, 31], ![30, 126, 198, 234, 378], 6544985/10^8, 186846640/10^8⟩
theorem cell6780_ok : cell6780.linearCheck = true ∨ cell6780.check = true :=
  Or.inl (by decide +kernel)

def cell6781 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 17, 24], ![30, 126, 210, 210, 294], 6544985/10^8, 274605314/10^8⟩
theorem cell6781_ok : cell6781.linearCheck = true ∨ cell6781.check = true :=
  Or.inr (by decide +kernel)

def cell6782 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 17, 29], ![30, 126, 210, 210, 354], 6544985/10^8, 214774866/10^8⟩
theorem cell6782_ok : cell6782.linearCheck = true ∨ cell6782.check = true :=
  Or.inr (by decide +kernel)

def cell6783 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 17, 30], ![30, 126, 210, 210, 366], 6544985/10^8, 206059983/10^8⟩
theorem cell6783_ok : cell6783.linearCheck = true ∨ cell6783.check = true :=
  Or.inl (by decide +kernel)

def cell6784 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 17, 31], ![30, 126, 210, 210, 378], 6544985/10^8, 199250779/10^8⟩
theorem cell6784_ok : cell6784.linearCheck = true ∨ cell6784.check = true :=
  Or.inl (by decide +kernel)

def cell6785 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 18, 28], ![30, 126, 210, 222, 342], 6544985/10^8, 216018552/10^8⟩
theorem cell6785_ok : cell6785.linearCheck = true ∨ cell6785.check = true :=
  Or.inr (by decide +kernel)

def cell6786 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 18, 29], ![30, 126, 210, 222, 354], 6544985/10^8, 205417196/10^8⟩
theorem cell6786_ok : cell6786.linearCheck = true ∨ cell6786.check = true :=
  Or.inl (by decide +kernel)

def cell6787 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 18, 30], ![30, 126, 210, 222, 366], 6544985/10^8, 196287284/10^8⟩
theorem cell6787_ok : cell6787.linearCheck = true ∨ cell6787.check = true :=
  Or.inl (by decide +kernel)

def cell6788 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 18, 31], ![30, 126, 210, 222, 378], 6544985/10^8, 189008433/10^8⟩
theorem cell6788_ok : cell6788.linearCheck = true ∨ cell6788.check = true :=
  Or.inl (by decide +kernel)

def cell6789 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 19, 27], ![30, 126, 210, 234, 330], 6544985/10^8, 218122483/10^8⟩
theorem cell6789_ok : cell6789.linearCheck = true ∨ cell6789.check = true :=
  Or.inr (by decide +kernel)

def cell6790 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 19, 28], ![30, 126, 210, 234, 342], 6544985/10^8, 206195940/10^8⟩
theorem cell6790_ok : cell6790.linearCheck = true ∨ cell6790.check = true :=
  Or.inl (by decide +kernel)

def cell6791 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 19, 29], ![30, 126, 210, 234, 354], 6544985/10^8, 195288362/10^8⟩
theorem cell6791_ok : cell6791.linearCheck = true ∨ cell6791.check = true :=
  Or.inl (by decide +kernel)

def cell6792 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 19, 30], ![30, 126, 210, 234, 366], 6544985/10^8, 185781282/10^8⟩
theorem cell6792_ok : cell6792.linearCheck = true ∨ cell6792.check = true :=
  Or.inl (by decide +kernel)

def cell6793 : QuadraticCell :=
  ⟨48, ![2, 10, 17, 19, 31], ![30, 126, 210, 234, 378], 6544985/10^8, 178073508/10^8⟩
theorem cell6793_ok : cell6793.linearCheck = true ∨ cell6793.check = true :=
  Or.inl (by decide +kernel)

def cell6794 : QuadraticCell :=
  ⟨48, ![2, 10, 18, 18, 27], ![30, 126, 222, 222, 330], 6544985/10^8, 219391372/10^8⟩
theorem cell6794_ok : cell6794.linearCheck = true ∨ cell6794.check = true :=
  Or.inr (by decide +kernel)

def cell6795 : QuadraticCell :=
  ⟨48, ![2, 10, 18, 18, 28], ![30, 126, 222, 222, 342], 6544985/10^8, 207435617/10^8⟩
theorem cell6795_ok : cell6795.linearCheck = true ∨ cell6795.check = true :=
  Or.inl (by decide +kernel)

def cell6796 : QuadraticCell :=
  ⟨48, ![2, 10, 18, 18, 29], ![30, 126, 222, 222, 354], 6544985/10^8, 196485143/10^8⟩
theorem cell6796_ok : cell6796.linearCheck = true ∨ cell6796.check = true :=
  Or.inl (by decide +kernel)

def cell6797 : QuadraticCell :=
  ⟨48, ![2, 10, 18, 19, 27], ![30, 126, 222, 234, 330], 6544985/10^8, 210222849/10^8⟩
theorem cell6797_ok : cell6797.linearCheck = true ∨ cell6797.check = true :=
  Or.inl (by decide +kernel)

def cell6798 : QuadraticCell :=
  ⟨48, ![2, 10, 18, 19, 28], ![30, 126, 222, 234, 342], 6544985/10^8, 198044348/10^8⟩
theorem cell6798_ok : cell6798.linearCheck = true ∨ cell6798.check = true :=
  Or.inl (by decide +kernel)

def cell6799 : QuadraticCell :=
  ⟨48, ![2, 10, 18, 19, 29], ![30, 126, 222, 234, 354], 6544985/10^8, 186780645/10^8⟩
theorem cell6799_ok : cell6799.linearCheck = true ∨ cell6799.check = true :=
  Or.inl (by decide +kernel)

def cell6800 : QuadraticCell :=
  ⟨48, ![2, 10, 19, 19, 26], ![30, 126, 234, 234, 318], 6544985/10^8, 214360349/10^8⟩
theorem cell6800_ok : cell6800.linearCheck = true ∨ cell6800.check = true :=
  Or.inr (by decide +kernel)

def cell6801 : QuadraticCell :=
  ⟨48, ![2, 10, 19, 19, 27], ![30, 126, 234, 234, 330], 6544985/10^8, 201486784/10^8⟩
theorem cell6801_ok : cell6801.linearCheck = true ∨ cell6801.check = true :=
  Or.inl (by decide +kernel)

def cell6802 : QuadraticCell :=
  ⟨48, ![2, 10, 19, 19, 28], ![30, 126, 234, 234, 342], 6544985/10^8, 189092035/10^8⟩
theorem cell6802_ok : cell6802.linearCheck = true ∨ cell6802.check = true :=
  Or.inl (by decide +kernel)

def cell6803 : QuadraticCell :=
  ⟨48, ![2, 10, 19, 19, 29], ![30, 126, 234, 234, 354], 6544985/10^8, 177510036/10^8⟩
theorem cell6803_ok : cell6803.linearCheck = true ∨ cell6803.check = true :=
  Or.inl (by decide +kernel)

def cell6804 : QuadraticCell :=
  ⟨48, ![2, 10, 30, 32, 42], ![30, 126, 366, 390, 510], 6544985/10^8, 205518234/10^8⟩
theorem cell6804_ok : cell6804.linearCheck = true ∨ cell6804.check = true :=
  Or.inl (by decide +kernel)

def cell6805 : QuadraticCell :=
  ⟨48, ![2, 10, 30, 32, 43], ![30, 126, 366, 390, 522], 6544985/10^8, 207787197/10^8⟩
theorem cell6805_ok : cell6805.linearCheck = true ∨ cell6805.check = true :=
  Or.inl (by decide +kernel)

def cell6806 : QuadraticCell :=
  ⟨48, ![2, 10, 32, 35, 44], ![30, 126, 390, 426, 534], 6544985/10^8, 273455341/10^8⟩
theorem cell6806_ok : cell6806.linearCheck = true ∨ cell6806.check = true :=
  Or.inr (by decide +kernel)

def cell6807 : QuadraticCell :=
  ⟨48, ![2, 10, 32, 35, 45], ![30, 126, 390, 426, 546], 6544985/10^8, 273828318/10^8⟩
theorem cell6807_ok : cell6807.linearCheck = true ∨ cell6807.check = true :=
  Or.inr (by decide +kernel)

def cell6808 : QuadraticCell :=
  ⟨48, ![2, 10, 33, 34, 44], ![30, 126, 402, 414, 534], 6544985/10^8, 273906369/10^8⟩
theorem cell6808_ok : cell6808.linearCheck = true ∨ cell6808.check = true :=
  Or.inr (by decide +kernel)

def cell6809 : QuadraticCell :=
  ⟨48, ![2, 10, 33, 34, 45], ![30, 126, 402, 414, 546], 6544985/10^8, 274117227/10^8⟩
theorem cell6809_ok : cell6809.linearCheck = true ∨ cell6809.check = true :=
  Or.inr (by decide +kernel)

def cell6810 : QuadraticCell :=
  ⟨48, ![2, 10, 33, 35, 42], ![30, 126, 402, 426, 510], 6544985/10^8, 282490841/10^8⟩
theorem cell6810_ok : cell6810.linearCheck = true ∨ cell6810.check = true :=
  Or.inl (by decide +kernel)

def cell6811 : QuadraticCell :=
  ⟨48, ![2, 10, 33, 35, 43], ![30, 126, 402, 426, 522], 6544985/10^8, 285066158/10^8⟩
theorem cell6811_ok : cell6811.linearCheck = true ∨ cell6811.check = true :=
  Or.inl (by decide +kernel)

def cell6812 : QuadraticCell :=
  ⟨48, ![2, 10, 33, 35, 44], ![30, 126, 402, 426, 534], 6544985/10^8, 286535833/10^8⟩
theorem cell6812_ok : cell6812.linearCheck = true ∨ cell6812.check = true :=
  Or.inl (by decide +kernel)

def cell6813 : QuadraticCell :=
  ⟨48, ![2, 10, 33, 35, 45], ![30, 126, 402, 426, 546], 6544985/10^8, 286891806/10^8⟩
theorem cell6813_ok : cell6813.linearCheck = true ∨ cell6813.check = true :=
  Or.inl (by decide +kernel)

def cell6814 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 34, 42], ![30, 126, 414, 414, 510], 6544985/10^8, 282972778/10^8⟩
theorem cell6814_ok : cell6814.linearCheck = true ∨ cell6814.check = true :=
  Or.inl (by decide +kernel)

def cell6815 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 34, 43], ![30, 126, 414, 414, 522], 6544985/10^8, 285473441/10^8⟩
theorem cell6815_ok : cell6815.linearCheck = true ∨ cell6815.check = true :=
  Or.inl (by decide +kernel)

def cell6816 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 34, 44], ![30, 126, 414, 414, 534], 6544985/10^8, 286867160/10^8⟩
theorem cell6816_ok : cell6816.linearCheck = true ∨ cell6816.check = true :=
  Or.inl (by decide +kernel)

def cell6817 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 34, 45], ![30, 126, 414, 414, 546], 6544985/10^8, 287146286/10^8⟩
theorem cell6817_ok : cell6817.linearCheck = true ∨ cell6817.check = true :=
  Or.inl (by decide +kernel)

def cell6818 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 35, 42], ![30, 126, 414, 426, 510], 6544985/10^8, 295277660/10^8⟩
theorem cell6818_ok : cell6818.linearCheck = true ∨ cell6818.check = true :=
  Or.inl (by decide +kernel)

def cell6819 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 35, 43], ![30, 126, 414, 426, 522], 6544985/10^8, 297962233/10^8⟩
theorem cell6819_ok : cell6819.linearCheck = true ∨ cell6819.check = true :=
  Or.inl (by decide +kernel)

def cell6820 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 35, 44], ![30, 126, 414, 426, 534], 6544985/10^8, 299516494/10^8⟩
theorem cell6820_ok : cell6820.linearCheck = true ∨ cell6820.check = true :=
  Or.inl (by decide +kernel)

def cell6821 : QuadraticCell :=
  ⟨48, ![2, 10, 34, 35, 45], ![30, 126, 414, 426, 546], 6544985/10^8, 299931529/10^8⟩
theorem cell6821_ok : cell6821.linearCheck = true ∨ cell6821.check = true :=
  Or.inl (by decide +kernel)

def cell6822 : QuadraticCell :=
  ⟨48, ![2, 10, 35, 35, 42], ![30, 126, 426, 426, 510], 6544985/10^8, 307646559/10^8⟩
theorem cell6822_ok : cell6822.linearCheck = true ∨ cell6822.check = true :=
  Or.inl (by decide +kernel)

def cell6823 : QuadraticCell :=
  ⟨48, ![2, 10, 35, 35, 43], ![30, 126, 426, 426, 522], 6544985/10^8, 310499765/10^8⟩
theorem cell6823_ok : cell6823.linearCheck = true ∨ cell6823.check = true :=
  Or.inl (by decide +kernel)

def cell6824 : QuadraticCell :=
  ⟨48, ![2, 10, 35, 35, 44], ![30, 126, 426, 426, 534], 6544985/10^8, 312201375/10^8⟩
theorem cell6824_ok : cell6824.linearCheck = true ∨ cell6824.check = true :=
  Or.inl (by decide +kernel)

def cell6825 : QuadraticCell :=
  ⟨48, ![2, 10, 35, 35, 45], ![30, 126, 426, 426, 546], 6544985/10^8, 312741202/10^8⟩
theorem cell6825_ok : cell6825.linearCheck = true ∨ cell6825.check = true :=
  Or.inl (by decide +kernel)

def cell6826 : QuadraticCell :=
  ⟨48, ![2, 11, 14, 16, 26], ![30, 138, 174, 198, 318], 6544985/10^8, 278264339/10^8⟩
theorem cell6826_ok : cell6826.linearCheck = true ∨ cell6826.check = true :=
  Or.inl (by decide +kernel)

def cell6827 : QuadraticCell :=
  ⟨48, ![2, 11, 14, 17, 26], ![30, 138, 174, 210, 318], 6544985/10^8, 269795616/10^8⟩
theorem cell6827_ok : cell6827.linearCheck = true ∨ cell6827.check = true :=
  Or.inr (by decide +kernel)

def cell6828 : QuadraticCell :=
  ⟨48, ![2, 11, 15, 16, 26], ![30, 138, 186, 198, 318], 6544985/10^8, 272703788/10^8⟩
theorem cell6828_ok : cell6828.linearCheck = true ∨ cell6828.check = true :=
  Or.inr (by decide +kernel)

def cell6829 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 16, 24], ![30, 138, 198, 198, 294], 6544985/10^8, 291843584/10^8⟩
theorem cell6829_ok : cell6829.linearCheck = true ∨ cell6829.check = true :=
  Or.inl (by decide +kernel)

def cell6830 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 16, 25], ![30, 138, 198, 198, 306], 6544985/10^8, 278828352/10^8⟩
theorem cell6830_ok : cell6830.linearCheck = true ∨ cell6830.check = true :=
  Or.inl (by decide +kernel)

def cell6831 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 16, 31], ![30, 138, 198, 198, 378], 6544985/10^8, 217836130/10^8⟩
theorem cell6831_ok : cell6831.linearCheck = true ∨ cell6831.check = true :=
  Or.inr (by decide +kernel)

def cell6832 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 17, 24], ![30, 138, 198, 210, 294], 6544985/10^8, 284427624/10^8⟩
theorem cell6832_ok : cell6832.linearCheck = true ∨ cell6832.check = true :=
  Or.inl (by decide +kernel)

def cell6833 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 17, 25], ![30, 138, 198, 210, 306], 6544985/10^8, 271371974/10^8⟩
theorem cell6833_ok : cell6833.linearCheck = true ∨ cell6833.check = true :=
  Or.inr (by decide +kernel)

def cell6834 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 17, 30], ![30, 138, 198, 210, 366], 6544985/10^8, 215519529/10^8⟩
theorem cell6834_ok : cell6834.linearCheck = true ∨ cell6834.check = true :=
  Or.inr (by decide +kernel)

def cell6835 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 17, 31], ![30, 138, 198, 210, 378], 6544985/10^8, 208521064/10^8⟩
theorem cell6835_ok : cell6835.linearCheck = true ∨ cell6835.check = true :=
  Or.inl (by decide +kernel)

def cell6836 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 18, 24], ![30, 138, 198, 222, 294], 6544985/10^8, 276029856/10^8⟩
theorem cell6836_ok : cell6836.linearCheck = true ∨ cell6836.check = true :=
  Or.inr (by decide +kernel)

def cell6837 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 18, 29], ![30, 138, 198, 222, 354], 6544985/10^8, 215127966/10^8⟩
theorem cell6837_ok : cell6837.linearCheck = true ∨ cell6837.check = true :=
  Or.inr (by decide +kernel)

def cell6838 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 18, 30], ![30, 138, 198, 222, 366], 6544985/10^8, 205877857/10^8⟩
theorem cell6838_ok : cell6838.linearCheck = true ∨ cell6838.check = true :=
  Or.inl (by decide +kernel)

def cell6839 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 18, 31], ![30, 138, 198, 222, 378], 6544985/10^8, 198427298/10^8⟩
theorem cell6839_ok : cell6839.linearCheck = true ∨ cell6839.check = true :=
  Or.inl (by decide +kernel)

def cell6840 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 19, 28], ![30, 138, 198, 234, 342], 6544985/10^8, 216062760/10^8⟩
theorem cell6840_ok : cell6840.linearCheck = true ∨ cell6840.check = true :=
  Or.inr (by decide +kernel)

def cell6841 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 19, 29], ![30, 138, 198, 234, 354], 6544985/10^8, 205090027/10^8⟩
theorem cell6841_ok : cell6841.linearCheck = true ∨ cell6841.check = true :=
  Or.inl (by decide +kernel)

def cell6842 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 19, 30], ![30, 138, 198, 234, 366], 6544985/10^8, 195479504/10^8⟩
theorem cell6842_ok : cell6842.linearCheck = true ∨ cell6842.check = true :=
  Or.inl (by decide +kernel)

def cell6843 : QuadraticCell :=
  ⟨48, ![2, 11, 16, 19, 31], ![30, 138, 198, 234, 378], 6544985/10^8, 187616462/10^8⟩
theorem cell6843_ok : cell6843.linearCheck = true ∨ cell6843.check = true :=
  Or.inl (by decide +kernel)

def cell6844 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 17, 24], ![30, 138, 210, 210, 294], 6544985/10^8, 277430485/10^8⟩
theorem cell6844_ok : cell6844.linearCheck = true ∨ cell6844.check = true :=
  Or.inr (by decide +kernel)

def cell6845 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 17, 29], ![30, 138, 210, 210, 354], 6544985/10^8, 216441477/10^8⟩
theorem cell6845_ok : cell6845.linearCheck = true ∨ cell6845.check = true :=
  Or.inr (by decide +kernel)

def cell6846 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 17, 30], ![30, 138, 210, 210, 366], 6544985/10^8, 207142214/10^8⟩
theorem cell6846_ok : cell6846.linearCheck = true ∨ cell6846.check = true :=
  Or.inl (by decide +kernel)

def cell6847 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 17, 31], ![30, 138, 210, 210, 378], 6544985/10^8, 199628892/10^8⟩
theorem cell6847_ok : cell6847.linearCheck = true ∨ cell6847.check = true :=
  Or.inl (by decide +kernel)

def cell6848 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 18, 28], ![30, 138, 210, 222, 342], 6544985/10^8, 218707527/10^8⟩
theorem cell6848_ok : cell6848.linearCheck = true ∨ cell6848.check = true :=
  Or.inr (by decide +kernel)

def cell6849 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 18, 29], ![30, 138, 210, 222, 354], 6544985/10^8, 207661301/10^8⟩
theorem cell6849_ok : cell6849.linearCheck = true ∨ cell6849.check = true :=
  Or.inl (by decide +kernel)

def cell6850 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 18, 30], ![30, 138, 210, 222, 366], 6544985/10^8, 197949993/10^8⟩
theorem cell6850_ok : cell6850.linearCheck = true ∨ cell6850.check = true :=
  Or.inl (by decide +kernel)

def cell6851 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 18, 31], ![30, 138, 210, 222, 378], 6544985/10^8, 189956128/10^8⟩
theorem cell6851_ok : cell6851.linearCheck = true ∨ cell6851.check = true :=
  Or.inl (by decide +kernel)

def cell6852 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 19, 28], ![30, 138, 210, 234, 342], 6544985/10^8, 209420237/10^8⟩
theorem cell6852_ok : cell6852.linearCheck = true ∨ cell6852.check = true :=
  Or.inl (by decide +kernel)

def cell6853 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 19, 29], ![30, 138, 210, 234, 354], 6544985/10^8, 198079880/10^8⟩
theorem cell6853_ok : cell6853.linearCheck = true ∨ cell6853.check = true :=
  Or.inl (by decide +kernel)

def cell6854 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 19, 30], ![30, 138, 210, 234, 366], 6544985/10^8, 187992790/10^8⟩
theorem cell6854_ok : cell6854.linearCheck = true ∨ cell6854.check = true :=
  Or.inl (by decide +kernel)

def cell6855 : QuadraticCell :=
  ⟨48, ![2, 11, 17, 19, 31], ![30, 138, 210, 234, 378], 6544985/10^8, 179556175/10^8⟩
theorem cell6855_ok : cell6855.linearCheck = true ∨ cell6855.check = true :=
  Or.inl (by decide +kernel)

def cell6856 : QuadraticCell :=
  ⟨48, ![2, 11, 18, 18, 28], ![30, 138, 222, 222, 342], 6544985/10^8, 210729267/10^8⟩
theorem cell6856_ok : cell6856.linearCheck = true ∨ cell6856.check = true :=
  Or.inl (by decide +kernel)

def cell6857 : QuadraticCell :=
  ⟨48, ![2, 11, 18, 18, 29], ![30, 138, 222, 222, 354], 6544985/10^8, 199353265/10^8⟩
theorem cell6857_ok : cell6857.linearCheck = true ∨ cell6857.check = true :=
  Or.inl (by decide +kernel)

def cell6858 : QuadraticCell :=
  ⟨48, ![2, 11, 18, 19, 27], ![30, 138, 222, 234, 330], 6544985/10^8, 214360350/10^8⟩
theorem cell6858_ok : cell6858.linearCheck = true ∨ cell6858.check = true :=
  Or.inr (by decide +kernel)

def cell6859 : QuadraticCell :=
  ⟨48, ![2, 11, 18, 19, 28], ![30, 138, 222, 234, 342], 6544985/10^8, 201915713/10^8⟩
theorem cell6859_ok : cell6859.linearCheck = true ∨ cell6859.check = true :=
  Or.inl (by decide +kernel)

def cell6860 : QuadraticCell :=
  ⟨48, ![2, 11, 18, 19, 29], ![30, 138, 222, 234, 354], 6544985/10^8, 190245697/10^8⟩
theorem cell6860_ok : cell6860.linearCheck = true ∨ cell6860.check = true :=
  Or.inl (by decide +kernel)

def cell6861 : QuadraticCell :=
  ⟨48, ![2, 11, 19, 19, 27], ![30, 138, 234, 234, 330], 6544985/10^8, 206215276/10^8⟩
theorem cell6861_ok : cell6861.linearCheck = true ∨ cell6861.check = true :=
  Or.inl (by decide +kernel)

def cell6862 : QuadraticCell :=
  ⟨48, ![2, 11, 19, 19, 28], ![30, 138, 234, 234, 342], 6544985/10^8, 193585361/10^8⟩
theorem cell6862_ok : cell6862.linearCheck = true ∨ cell6862.check = true :=
  Or.inl (by decide +kernel)

def cell6863 : QuadraticCell :=
  ⟨48, ![2, 11, 19, 19, 29], ![30, 138, 234, 234, 354], 6544985/10^8, 181624149/10^8⟩
theorem cell6863_ok : cell6863.linearCheck = true ∨ cell6863.check = true :=
  Or.inl (by decide +kernel)

def cell6864 : QuadraticCell :=
  ⟨48, ![2, 11, 30, 32, 42], ![30, 138, 366, 390, 510], 6544985/10^8, 193434247/10^8⟩
theorem cell6864_ok : cell6864.linearCheck = true ∨ cell6864.check = true :=
  Or.inl (by decide +kernel)

def cell6865 : QuadraticCell :=
  ⟨48, ![2, 11, 30, 32, 43], ![30, 138, 366, 390, 522], 6544985/10^8, 195405936/10^8⟩
theorem cell6865_ok : cell6865.linearCheck = true ∨ cell6865.check = true :=
  Or.inl (by decide +kernel)

def cell6866 : QuadraticCell :=
  ⟨48, ![2, 11, 30, 33, 42], ![30, 138, 366, 402, 510], 6544985/10^8, 206388312/10^8⟩
theorem cell6866_ok : cell6866.linearCheck = true ∨ cell6866.check = true :=
  Or.inl (by decide +kernel)

def cell6867 : QuadraticCell :=
  ⟨48, ![2, 11, 30, 33, 43], ![30, 138, 366, 402, 522], 6544985/10^8, 208449938/10^8⟩
theorem cell6867_ok : cell6867.linearCheck = true ∨ cell6867.check = true :=
  Or.inl (by decide +kernel)

def cell6868 : QuadraticCell :=
  ⟨48, ![2, 11, 31, 32, 42], ![30, 138, 378, 390, 510], 6544985/10^8, 206429708/10^8⟩
theorem cell6868_ok : cell6868.linearCheck = true ∨ cell6868.check = true :=
  Or.inl (by decide +kernel)

def cell6869 : QuadraticCell :=
  ⟨48, ![2, 11, 31, 32, 43], ![30, 138, 378, 390, 522], 6544985/10^8, 208278410/10^8⟩
theorem cell6869_ok : cell6869.linearCheck = true ∨ cell6869.check = true :=
  Or.inl (by decide +kernel)

def cell6870 : QuadraticCell :=
  ⟨48, ![2, 11, 32, 32, 40], ![30, 138, 390, 390, 486], 6544985/10^8, 213049413/10^8⟩
theorem cell6870_ok : cell6870.linearCheck = true ∨ cell6870.check = true :=
  Or.inr (by decide +kernel)

def cell6871 : QuadraticCell :=
  ⟨48, ![2, 11, 32, 32, 41], ![30, 138, 390, 390, 498], 6544985/10^8, 216737446/10^8⟩
theorem cell6871_ok : cell6871.linearCheck = true ∨ cell6871.check = true :=
  Or.inr (by decide +kernel)

def cell6872 : QuadraticCell :=
  ⟨48, ![2, 11, 33, 35, 44], ![30, 138, 402, 426, 534], 6544985/10^8, 273906369/10^8⟩
theorem cell6872_ok : cell6872.linearCheck = true ∨ cell6872.check = true :=
  Or.inr (by decide +kernel)

def cell6873 : QuadraticCell :=
  ⟨48, ![2, 11, 33, 35, 45], ![30, 138, 402, 426, 546], 6544985/10^8, 274117227/10^8⟩
theorem cell6873_ok : cell6873.linearCheck = true ∨ cell6873.check = true :=
  Or.inr (by decide +kernel)

def cell6874 : QuadraticCell :=
  ⟨48, ![2, 11, 34, 34, 44], ![30, 138, 414, 414, 534], 6544985/10^8, 274258292/10^8⟩
theorem cell6874_ok : cell6874.linearCheck = true ∨ cell6874.check = true :=
  Or.inr (by decide +kernel)

def cell6875 : QuadraticCell :=
  ⟨48, ![2, 11, 34, 34, 45], ![30, 138, 414, 414, 546], 6544985/10^8, 274388891/10^8⟩
theorem cell6875_ok : cell6875.linearCheck = true ∨ cell6875.check = true :=
  Or.inr (by decide +kernel)

def cell6876 : QuadraticCell :=
  ⟨48, ![2, 11, 34, 35, 42], ![30, 138, 414, 426, 510], 6544985/10^8, 282972778/10^8⟩
theorem cell6876_ok : cell6876.linearCheck = true ∨ cell6876.check = true :=
  Or.inl (by decide +kernel)

def cell6877 : QuadraticCell :=
  ⟨48, ![2, 11, 34, 35, 43], ![30, 138, 414, 426, 522], 6544985/10^8, 285473441/10^8⟩
theorem cell6877_ok : cell6877.linearCheck = true ∨ cell6877.check = true :=
  Or.inl (by decide +kernel)

def cell6878 : QuadraticCell :=
  ⟨48, ![2, 11, 34, 35, 44], ![30, 138, 414, 426, 534], 6544985/10^8, 286867160/10^8⟩
theorem cell6878_ok : cell6878.linearCheck = true ∨ cell6878.check = true :=
  Or.inl (by decide +kernel)

def cell6879 : QuadraticCell :=
  ⟨48, ![2, 11, 34, 35, 45], ![30, 138, 414, 426, 546], 6544985/10^8, 287146286/10^8⟩
theorem cell6879_ok : cell6879.linearCheck = true ∨ cell6879.check = true :=
  Or.inl (by decide +kernel)

def cell6880 : QuadraticCell :=
  ⟨48, ![2, 11, 35, 35, 42], ![30, 138, 426, 426, 510], 6544985/10^8, 295277660/10^8⟩
theorem cell6880_ok : cell6880.linearCheck = true ∨ cell6880.check = true :=
  Or.inl (by decide +kernel)

def cell6881 : QuadraticCell :=
  ⟨48, ![2, 11, 35, 35, 43], ![30, 138, 426, 426, 522], 6544985/10^8, 297962233/10^8⟩
theorem cell6881_ok : cell6881.linearCheck = true ∨ cell6881.check = true :=
  Or.inl (by decide +kernel)

def cell6882 : QuadraticCell :=
  ⟨48, ![2, 11, 35, 35, 44], ![30, 138, 426, 426, 534], 6544985/10^8, 299516494/10^8⟩
theorem cell6882_ok : cell6882.linearCheck = true ∨ cell6882.check = true :=
  Or.inl (by decide +kernel)

def cell6883 : QuadraticCell :=
  ⟨48, ![2, 11, 35, 35, 45], ![30, 138, 426, 426, 546], 6544985/10^8, 299931529/10^8⟩
theorem cell6883_ok : cell6883.linearCheck = true ∨ cell6883.check = true :=
  Or.inl (by decide +kernel)

def cell6884 : QuadraticCell :=
  ⟨48, ![2, 12, 12, 34, 45], ![30, 150, 150, 414, 546], 6544985/10^8, 276125435/10^8⟩
theorem cell6884_ok : cell6884.linearCheck = true ∨ cell6884.check = true :=
  Or.inr (by decide +kernel)

def cell6885 : QuadraticCell :=
  ⟨48, ![2, 12, 12, 35, 44], ![30, 150, 150, 426, 534], 6544985/10^8, 278906746/10^8⟩
theorem cell6885_ok : cell6885.linearCheck = true ∨ cell6885.check = true :=
  Or.inl (by decide +kernel)

def cell6886 : QuadraticCell :=
  ⟨48, ![2, 12, 12, 35, 45], ![30, 150, 150, 426, 546], 6544985/10^8, 287628974/10^8⟩
theorem cell6886_ok : cell6886.linearCheck = true ∨ cell6886.check = true :=
  Or.inl (by decide +kernel)

def cell6887 : QuadraticCell :=
  ⟨48, ![2, 12, 12, 36, 44], ![30, 150, 150, 438, 534], 6544985/10^8, 291352899/10^8⟩
theorem cell6887_ok : cell6887.linearCheck = true ∨ cell6887.check = true :=
  Or.inl (by decide +kernel)

def cell6888 : QuadraticCell :=
  ⟨48, ![2, 12, 12, 37, 44], ![30, 150, 150, 450, 534], 6544985/10^8, 304242578/10^8⟩
theorem cell6888_ok : cell6888.linearCheck = true ∨ cell6888.check = true :=
  Or.inl (by decide +kernel)

def cell6889 : QuadraticCell :=
  ⟨48, ![2, 12, 13, 35, 45], ![30, 150, 162, 426, 546], 6544985/10^8, 274888655/10^8⟩
theorem cell6889_ok : cell6889.linearCheck = true ∨ cell6889.check = true :=
  Or.inr (by decide +kernel)

def cell6890 : QuadraticCell :=
  ⟨48, ![2, 12, 13, 36, 44], ![30, 150, 162, 438, 534], 6544985/10^8, 278481027/10^8⟩
theorem cell6890_ok : cell6890.linearCheck = true ∨ cell6890.check = true :=
  Or.inl (by decide +kernel)

def cell6891 : QuadraticCell :=
  ⟨48, ![2, 12, 13, 37, 44], ![30, 150, 162, 450, 534], 6544985/10^8, 291352899/10^8⟩
theorem cell6891_ok : cell6891.linearCheck = true ∨ cell6891.check = true :=
  Or.inl (by decide +kernel)

def cell6892 : QuadraticCell :=
  ⟨48, ![2, 12, 14, 16, 24], ![30, 150, 174, 198, 294], 6544985/10^8, 303230232/10^8⟩
theorem cell6892_ok : cell6892.linearCheck = true ∨ cell6892.check = true :=
  Or.inl (by decide +kernel)

def cell6893 : QuadraticCell :=
  ⟨48, ![2, 12, 14, 16, 25], ![30, 150, 174, 198, 306], 6544985/10^8, 290270483/10^8⟩
theorem cell6893_ok : cell6893.linearCheck = true ∨ cell6893.check = true :=
  Or.inl (by decide +kernel)

def cell6894 : QuadraticCell :=
  ⟨48, ![2, 12, 14, 17, 24], ![30, 150, 174, 210, 294], 6544985/10^8, 295426193/10^8⟩
theorem cell6894_ok : cell6894.linearCheck = true ∨ cell6894.check = true :=
  Or.inl (by decide +kernel)

def cell6895 : QuadraticCell :=
  ⟨48, ![2, 12, 14, 17, 25], ![30, 150, 174, 210, 306], 6544985/10^8, 282411258/10^8⟩
theorem cell6895_ok : cell6895.linearCheck = true ∨ cell6895.check = true :=
  Or.inl (by decide +kernel)

def cell6896 : QuadraticCell :=
  ⟨48, ![2, 12, 14, 37, 44], ![30, 150, 174, 450, 534], 6544985/10^8, 278285500/10^8⟩
theorem cell6896_ok : cell6896.linearCheck = true ∨ cell6896.check = true :=
  Or.inl (by decide +kernel)

def cell6897 : QuadraticCell :=
  ⟨48, ![2, 12, 15, 16, 24], ![30, 150, 186, 198, 294], 6544985/10^8, 298442302/10^8⟩
theorem cell6897_ok : cell6897.linearCheck = true ∨ cell6897.check = true :=
  Or.inl (by decide +kernel)

def cell6898 : QuadraticCell :=
  ⟨48, ![2, 12, 15, 16, 25], ![30, 150, 186, 198, 306], 6544985/10^8, 285420316/10^8⟩
theorem cell6898_ok : cell6898.linearCheck = true ∨ cell6898.check = true :=
  Or.inl (by decide +kernel)

def cell6899 : QuadraticCell :=
  ⟨48, ![2, 12, 15, 17, 24], ![30, 150, 186, 210, 294], 6544985/10^8, 291078022/10^8⟩
theorem cell6899_ok : cell6899.linearCheck = true ∨ cell6899.check = true :=
  Or.inl (by decide +kernel)

def cell6900 : QuadraticCell :=
  ⟨48, ![2, 12, 15, 17, 25], ![30, 150, 186, 210, 306], 6544985/10^8, 278018825/10^8⟩
theorem cell6900_ok : cell6900.linearCheck = true ∨ cell6900.check = true :=
  Or.inl (by decide +kernel)

def cell6901 : QuadraticCell :=
  ⟨48, ![2, 12, 18, 18, 28], ![30, 150, 222, 222, 342], 6544985/10^8, 213125441/10^8⟩
theorem cell6901_ok : cell6901.linearCheck = true ∨ cell6901.check = true :=
  Or.inr (by decide +kernel)

def cell6902 : QuadraticCell :=
  ⟨48, ![2, 12, 18, 18, 29], ![30, 150, 222, 222, 354], 6544985/10^8, 201367904/10^8⟩
theorem cell6902_ok : cell6902.linearCheck = true ∨ cell6902.check = true :=
  Or.inl (by decide +kernel)

def cell6903 : QuadraticCell :=
  ⟨48, ![2, 12, 18, 19, 27], ![30, 150, 222, 234, 330], 6544985/10^8, 217590013/10^8⟩
theorem cell6903_ok : cell6903.linearCheck = true ∨ cell6903.check = true :=
  Or.inr (by decide +kernel)

def cell6904 : QuadraticCell :=
  ⟨48, ![2, 12, 18, 19, 28], ![30, 150, 222, 234, 342], 6544985/10^8, 204924148/10^8⟩
theorem cell6904_ok : cell6904.linearCheck = true ∨ cell6904.check = true :=
  Or.inl (by decide +kernel)

def cell6905 : QuadraticCell :=
  ⟨48, ![2, 12, 18, 19, 29], ![30, 150, 222, 234, 354], 6544985/10^8, 192896488/10^8⟩
theorem cell6905_ok : cell6905.linearCheck = true ∨ cell6905.check = true :=
  Or.inl (by decide +kernel)

def cell6906 : QuadraticCell :=
  ⟨48, ![2, 12, 19, 19, 27], ![30, 150, 234, 234, 330], 6544985/10^8, 210066931/10^8⟩
theorem cell6906_ok : cell6906.linearCheck = true ∨ cell6906.check = true :=
  Or.inl (by decide +kernel)

def cell6907 : QuadraticCell :=
  ⟨48, ![2, 12, 19, 19, 28], ![30, 150, 234, 234, 342], 6544985/10^8, 197250006/10^8⟩
theorem cell6907_ok : cell6907.linearCheck = true ∨ cell6907.check = true :=
  Or.inl (by decide +kernel)

def cell6908 : QuadraticCell :=
  ⟨48, ![2, 12, 19, 19, 29], ![30, 150, 234, 234, 354], 6544985/10^8, 184962922/10^8⟩
theorem cell6908_ok : cell6908.linearCheck = true ∨ cell6908.check = true :=
  Or.inl (by decide +kernel)

def cell6909 : QuadraticCell :=
  ⟨48, ![2, 12, 32, 32, 40], ![30, 150, 390, 390, 486], 6544985/10^8, 202872776/10^8⟩
theorem cell6909_ok : cell6909.linearCheck = true ∨ cell6909.check = true :=
  Or.inl (by decide +kernel)

def cell6910 : QuadraticCell :=
  ⟨48, ![2, 12, 32, 32, 41], ![30, 150, 390, 390, 498], 6544985/10^8, 206084792/10^8⟩
theorem cell6910_ok : cell6910.linearCheck = true ∨ cell6910.check = true :=
  Or.inl (by decide +kernel)

def cell6911 : QuadraticCell :=
  ⟨48, ![2, 12, 32, 32, 42], ![30, 150, 390, 390, 510], 6544985/10^8, 208416670/10^8⟩
theorem cell6911_ok : cell6911.linearCheck = true ∨ cell6911.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell6528, cell6529, cell6530, cell6531, cell6532, cell6533, cell6534, cell6535, cell6536, cell6537, cell6538, cell6539]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6528_ok
  · exact cell6529_ok
  · exact cell6530_ok
  · exact cell6531_ok
  · exact cell6532_ok
  · exact cell6533_ok
  · exact cell6534_ok
  · exact cell6535_ok
  · exact cell6536_ok
  · exact cell6537_ok
  · exact cell6538_ok
  · exact cell6539_ok

def part1 : List QuadraticCell := [cell6540, cell6541, cell6542, cell6543, cell6544, cell6545, cell6546, cell6547, cell6548, cell6549, cell6550, cell6551]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6540_ok
  · exact cell6541_ok
  · exact cell6542_ok
  · exact cell6543_ok
  · exact cell6544_ok
  · exact cell6545_ok
  · exact cell6546_ok
  · exact cell6547_ok
  · exact cell6548_ok
  · exact cell6549_ok
  · exact cell6550_ok
  · exact cell6551_ok

def part2 : List QuadraticCell := [cell6552, cell6553, cell6554, cell6555, cell6556, cell6557, cell6558, cell6559, cell6560, cell6561, cell6562, cell6563]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6552_ok
  · exact cell6553_ok
  · exact cell6554_ok
  · exact cell6555_ok
  · exact cell6556_ok
  · exact cell6557_ok
  · exact cell6558_ok
  · exact cell6559_ok
  · exact cell6560_ok
  · exact cell6561_ok
  · exact cell6562_ok
  · exact cell6563_ok

def part3 : List QuadraticCell := [cell6564, cell6565, cell6566, cell6567, cell6568, cell6569, cell6570, cell6571, cell6572, cell6573, cell6574, cell6575]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6564_ok
  · exact cell6565_ok
  · exact cell6566_ok
  · exact cell6567_ok
  · exact cell6568_ok
  · exact cell6569_ok
  · exact cell6570_ok
  · exact cell6571_ok
  · exact cell6572_ok
  · exact cell6573_ok
  · exact cell6574_ok
  · exact cell6575_ok

def part4 : List QuadraticCell := [cell6576, cell6577, cell6578, cell6579, cell6580, cell6581, cell6582, cell6583, cell6584, cell6585, cell6586, cell6587]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6576_ok
  · exact cell6577_ok
  · exact cell6578_ok
  · exact cell6579_ok
  · exact cell6580_ok
  · exact cell6581_ok
  · exact cell6582_ok
  · exact cell6583_ok
  · exact cell6584_ok
  · exact cell6585_ok
  · exact cell6586_ok
  · exact cell6587_ok

def part5 : List QuadraticCell := [cell6588, cell6589, cell6590, cell6591, cell6592, cell6593, cell6594, cell6595, cell6596, cell6597, cell6598, cell6599]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6588_ok
  · exact cell6589_ok
  · exact cell6590_ok
  · exact cell6591_ok
  · exact cell6592_ok
  · exact cell6593_ok
  · exact cell6594_ok
  · exact cell6595_ok
  · exact cell6596_ok
  · exact cell6597_ok
  · exact cell6598_ok
  · exact cell6599_ok

def part6 : List QuadraticCell := [cell6600, cell6601, cell6602, cell6603, cell6604, cell6605, cell6606, cell6607, cell6608, cell6609, cell6610, cell6611]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6600_ok
  · exact cell6601_ok
  · exact cell6602_ok
  · exact cell6603_ok
  · exact cell6604_ok
  · exact cell6605_ok
  · exact cell6606_ok
  · exact cell6607_ok
  · exact cell6608_ok
  · exact cell6609_ok
  · exact cell6610_ok
  · exact cell6611_ok

def part7 : List QuadraticCell := [cell6612, cell6613, cell6614, cell6615, cell6616, cell6617, cell6618, cell6619, cell6620, cell6621, cell6622, cell6623]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6612_ok
  · exact cell6613_ok
  · exact cell6614_ok
  · exact cell6615_ok
  · exact cell6616_ok
  · exact cell6617_ok
  · exact cell6618_ok
  · exact cell6619_ok
  · exact cell6620_ok
  · exact cell6621_ok
  · exact cell6622_ok
  · exact cell6623_ok

def part8 : List QuadraticCell := [cell6624, cell6625, cell6626, cell6627, cell6628, cell6629, cell6630, cell6631, cell6632, cell6633, cell6634, cell6635]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6624_ok
  · exact cell6625_ok
  · exact cell6626_ok
  · exact cell6627_ok
  · exact cell6628_ok
  · exact cell6629_ok
  · exact cell6630_ok
  · exact cell6631_ok
  · exact cell6632_ok
  · exact cell6633_ok
  · exact cell6634_ok
  · exact cell6635_ok

def part9 : List QuadraticCell := [cell6636, cell6637, cell6638, cell6639, cell6640, cell6641, cell6642, cell6643, cell6644, cell6645, cell6646, cell6647]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6636_ok
  · exact cell6637_ok
  · exact cell6638_ok
  · exact cell6639_ok
  · exact cell6640_ok
  · exact cell6641_ok
  · exact cell6642_ok
  · exact cell6643_ok
  · exact cell6644_ok
  · exact cell6645_ok
  · exact cell6646_ok
  · exact cell6647_ok

def part10 : List QuadraticCell := [cell6648, cell6649, cell6650, cell6651, cell6652, cell6653, cell6654, cell6655, cell6656, cell6657, cell6658, cell6659]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6648_ok
  · exact cell6649_ok
  · exact cell6650_ok
  · exact cell6651_ok
  · exact cell6652_ok
  · exact cell6653_ok
  · exact cell6654_ok
  · exact cell6655_ok
  · exact cell6656_ok
  · exact cell6657_ok
  · exact cell6658_ok
  · exact cell6659_ok

def part11 : List QuadraticCell := [cell6660, cell6661, cell6662, cell6663, cell6664, cell6665, cell6666, cell6667, cell6668, cell6669, cell6670, cell6671]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6660_ok
  · exact cell6661_ok
  · exact cell6662_ok
  · exact cell6663_ok
  · exact cell6664_ok
  · exact cell6665_ok
  · exact cell6666_ok
  · exact cell6667_ok
  · exact cell6668_ok
  · exact cell6669_ok
  · exact cell6670_ok
  · exact cell6671_ok

def part12 : List QuadraticCell := [cell6672, cell6673, cell6674, cell6675, cell6676, cell6677, cell6678, cell6679, cell6680, cell6681, cell6682, cell6683]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6672_ok
  · exact cell6673_ok
  · exact cell6674_ok
  · exact cell6675_ok
  · exact cell6676_ok
  · exact cell6677_ok
  · exact cell6678_ok
  · exact cell6679_ok
  · exact cell6680_ok
  · exact cell6681_ok
  · exact cell6682_ok
  · exact cell6683_ok

def part13 : List QuadraticCell := [cell6684, cell6685, cell6686, cell6687, cell6688, cell6689, cell6690, cell6691, cell6692, cell6693, cell6694, cell6695]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6684_ok
  · exact cell6685_ok
  · exact cell6686_ok
  · exact cell6687_ok
  · exact cell6688_ok
  · exact cell6689_ok
  · exact cell6690_ok
  · exact cell6691_ok
  · exact cell6692_ok
  · exact cell6693_ok
  · exact cell6694_ok
  · exact cell6695_ok

def part14 : List QuadraticCell := [cell6696, cell6697, cell6698, cell6699, cell6700, cell6701, cell6702, cell6703, cell6704, cell6705, cell6706, cell6707]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6696_ok
  · exact cell6697_ok
  · exact cell6698_ok
  · exact cell6699_ok
  · exact cell6700_ok
  · exact cell6701_ok
  · exact cell6702_ok
  · exact cell6703_ok
  · exact cell6704_ok
  · exact cell6705_ok
  · exact cell6706_ok
  · exact cell6707_ok

def part15 : List QuadraticCell := [cell6708, cell6709, cell6710, cell6711, cell6712, cell6713, cell6714, cell6715, cell6716, cell6717, cell6718, cell6719]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6708_ok
  · exact cell6709_ok
  · exact cell6710_ok
  · exact cell6711_ok
  · exact cell6712_ok
  · exact cell6713_ok
  · exact cell6714_ok
  · exact cell6715_ok
  · exact cell6716_ok
  · exact cell6717_ok
  · exact cell6718_ok
  · exact cell6719_ok

def part16 : List QuadraticCell := [cell6720, cell6721, cell6722, cell6723, cell6724, cell6725, cell6726, cell6727, cell6728, cell6729, cell6730, cell6731]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6720_ok
  · exact cell6721_ok
  · exact cell6722_ok
  · exact cell6723_ok
  · exact cell6724_ok
  · exact cell6725_ok
  · exact cell6726_ok
  · exact cell6727_ok
  · exact cell6728_ok
  · exact cell6729_ok
  · exact cell6730_ok
  · exact cell6731_ok

def part17 : List QuadraticCell := [cell6732, cell6733, cell6734, cell6735, cell6736, cell6737, cell6738, cell6739, cell6740, cell6741, cell6742, cell6743]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6732_ok
  · exact cell6733_ok
  · exact cell6734_ok
  · exact cell6735_ok
  · exact cell6736_ok
  · exact cell6737_ok
  · exact cell6738_ok
  · exact cell6739_ok
  · exact cell6740_ok
  · exact cell6741_ok
  · exact cell6742_ok
  · exact cell6743_ok

def part18 : List QuadraticCell := [cell6744, cell6745, cell6746, cell6747, cell6748, cell6749, cell6750, cell6751, cell6752, cell6753, cell6754, cell6755]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6744_ok
  · exact cell6745_ok
  · exact cell6746_ok
  · exact cell6747_ok
  · exact cell6748_ok
  · exact cell6749_ok
  · exact cell6750_ok
  · exact cell6751_ok
  · exact cell6752_ok
  · exact cell6753_ok
  · exact cell6754_ok
  · exact cell6755_ok

def part19 : List QuadraticCell := [cell6756, cell6757, cell6758, cell6759, cell6760, cell6761, cell6762, cell6763, cell6764, cell6765, cell6766, cell6767]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6756_ok
  · exact cell6757_ok
  · exact cell6758_ok
  · exact cell6759_ok
  · exact cell6760_ok
  · exact cell6761_ok
  · exact cell6762_ok
  · exact cell6763_ok
  · exact cell6764_ok
  · exact cell6765_ok
  · exact cell6766_ok
  · exact cell6767_ok

def part20 : List QuadraticCell := [cell6768, cell6769, cell6770, cell6771, cell6772, cell6773, cell6774, cell6775, cell6776, cell6777, cell6778, cell6779]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6768_ok
  · exact cell6769_ok
  · exact cell6770_ok
  · exact cell6771_ok
  · exact cell6772_ok
  · exact cell6773_ok
  · exact cell6774_ok
  · exact cell6775_ok
  · exact cell6776_ok
  · exact cell6777_ok
  · exact cell6778_ok
  · exact cell6779_ok

def part21 : List QuadraticCell := [cell6780, cell6781, cell6782, cell6783, cell6784, cell6785, cell6786, cell6787, cell6788, cell6789, cell6790, cell6791]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6780_ok
  · exact cell6781_ok
  · exact cell6782_ok
  · exact cell6783_ok
  · exact cell6784_ok
  · exact cell6785_ok
  · exact cell6786_ok
  · exact cell6787_ok
  · exact cell6788_ok
  · exact cell6789_ok
  · exact cell6790_ok
  · exact cell6791_ok

def part22 : List QuadraticCell := [cell6792, cell6793, cell6794, cell6795, cell6796, cell6797, cell6798, cell6799, cell6800, cell6801, cell6802, cell6803]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6792_ok
  · exact cell6793_ok
  · exact cell6794_ok
  · exact cell6795_ok
  · exact cell6796_ok
  · exact cell6797_ok
  · exact cell6798_ok
  · exact cell6799_ok
  · exact cell6800_ok
  · exact cell6801_ok
  · exact cell6802_ok
  · exact cell6803_ok

def part23 : List QuadraticCell := [cell6804, cell6805, cell6806, cell6807, cell6808, cell6809, cell6810, cell6811, cell6812, cell6813, cell6814, cell6815]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6804_ok
  · exact cell6805_ok
  · exact cell6806_ok
  · exact cell6807_ok
  · exact cell6808_ok
  · exact cell6809_ok
  · exact cell6810_ok
  · exact cell6811_ok
  · exact cell6812_ok
  · exact cell6813_ok
  · exact cell6814_ok
  · exact cell6815_ok

def part24 : List QuadraticCell := [cell6816, cell6817, cell6818, cell6819, cell6820, cell6821, cell6822, cell6823, cell6824, cell6825, cell6826, cell6827]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6816_ok
  · exact cell6817_ok
  · exact cell6818_ok
  · exact cell6819_ok
  · exact cell6820_ok
  · exact cell6821_ok
  · exact cell6822_ok
  · exact cell6823_ok
  · exact cell6824_ok
  · exact cell6825_ok
  · exact cell6826_ok
  · exact cell6827_ok

def part25 : List QuadraticCell := [cell6828, cell6829, cell6830, cell6831, cell6832, cell6833, cell6834, cell6835, cell6836, cell6837, cell6838, cell6839]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6828_ok
  · exact cell6829_ok
  · exact cell6830_ok
  · exact cell6831_ok
  · exact cell6832_ok
  · exact cell6833_ok
  · exact cell6834_ok
  · exact cell6835_ok
  · exact cell6836_ok
  · exact cell6837_ok
  · exact cell6838_ok
  · exact cell6839_ok

def part26 : List QuadraticCell := [cell6840, cell6841, cell6842, cell6843, cell6844, cell6845, cell6846, cell6847, cell6848, cell6849, cell6850, cell6851]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6840_ok
  · exact cell6841_ok
  · exact cell6842_ok
  · exact cell6843_ok
  · exact cell6844_ok
  · exact cell6845_ok
  · exact cell6846_ok
  · exact cell6847_ok
  · exact cell6848_ok
  · exact cell6849_ok
  · exact cell6850_ok
  · exact cell6851_ok

def part27 : List QuadraticCell := [cell6852, cell6853, cell6854, cell6855, cell6856, cell6857, cell6858, cell6859, cell6860, cell6861, cell6862, cell6863]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6852_ok
  · exact cell6853_ok
  · exact cell6854_ok
  · exact cell6855_ok
  · exact cell6856_ok
  · exact cell6857_ok
  · exact cell6858_ok
  · exact cell6859_ok
  · exact cell6860_ok
  · exact cell6861_ok
  · exact cell6862_ok
  · exact cell6863_ok

def part28 : List QuadraticCell := [cell6864, cell6865, cell6866, cell6867, cell6868, cell6869, cell6870, cell6871, cell6872, cell6873, cell6874, cell6875]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6864_ok
  · exact cell6865_ok
  · exact cell6866_ok
  · exact cell6867_ok
  · exact cell6868_ok
  · exact cell6869_ok
  · exact cell6870_ok
  · exact cell6871_ok
  · exact cell6872_ok
  · exact cell6873_ok
  · exact cell6874_ok
  · exact cell6875_ok

def part29 : List QuadraticCell := [cell6876, cell6877, cell6878, cell6879, cell6880, cell6881, cell6882, cell6883, cell6884, cell6885, cell6886, cell6887]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6876_ok
  · exact cell6877_ok
  · exact cell6878_ok
  · exact cell6879_ok
  · exact cell6880_ok
  · exact cell6881_ok
  · exact cell6882_ok
  · exact cell6883_ok
  · exact cell6884_ok
  · exact cell6885_ok
  · exact cell6886_ok
  · exact cell6887_ok

def part30 : List QuadraticCell := [cell6888, cell6889, cell6890, cell6891, cell6892, cell6893, cell6894, cell6895, cell6896, cell6897, cell6898, cell6899]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6888_ok
  · exact cell6889_ok
  · exact cell6890_ok
  · exact cell6891_ok
  · exact cell6892_ok
  · exact cell6893_ok
  · exact cell6894_ok
  · exact cell6895_ok
  · exact cell6896_ok
  · exact cell6897_ok
  · exact cell6898_ok
  · exact cell6899_ok

def part31 : List QuadraticCell := [cell6900, cell6901, cell6902, cell6903, cell6904, cell6905, cell6906, cell6907, cell6908, cell6909, cell6910, cell6911]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell6900_ok
  · exact cell6901_ok
  · exact cell6902_ok
  · exact cell6903_ok
  · exact cell6904_ok
  · exact cell6905_ok
  · exact cell6906_ok
  · exact cell6907_ok
  · exact cell6908_ok
  · exact cell6909_ok
  · exact cell6910_ok
  · exact cell6911_ok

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
end Profiles48_6528_6912
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_6528_6912.all_physical
